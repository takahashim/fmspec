//! 式ブロックの構文木とIRのJSONの対応（仕様）。
//!
//! Ruby側の変換器（`lib/fmspec/invariant_ast.rb`）は、Prismの構文木から不変条件のIRを作る。
//! ここでは、Prismの構文木を機械的に写したJSON（射影）と、変換器が出したIRの式のJSONの対応 [`ast_rel`] を、
//! 構文ごとに、IRのどの式になるかを直接書いて定める（`git の履歴の docs/plans/invariant_ast.md` の「受理する構文と型」）。
//! 対応を確かめる検査は [`crate::ir::ast_check`] にある。
//!
//! IRのJSONと名前を解決したモデルの対応は [`crate::ir::ir::ir_rel`] が定める。2つを重ねると、
//! 構文木から、検査するモデルの式までの対応になる。
//!
//! 射影の形（`lib/fmspec/invariant_ast.rb` の `Projection`）：
//!
//! - `{"block": {"parameters": [名前, ...], "body": [文, ...]}}`：ブロック
//! - `{"integer": 整数}`、`{"true": {}}`、`{"false": {}}`
//! - `{"local": 名前}`：ローカル変数の参照（ブロックの引数を含む）
//! - `{"write": {"name": 名前, "depth": 深さ, "value": 式}}`：ブロックの本体の途中の代入。照らす前に、後の文の
//!   参照に右辺を代入する（`ast_expand.rs` の localized）
//! - `{"parentheses": [文, ...]}`：括弧
//! - `{"and": [左, 右]}`、`{"or": [左, 右]}`：`&&` と `||`
//! - `{"if": [条件, 真の枝, 偽の枝]}`：`if`/`elsif`/`else` と条件演算子 `c ? a : b`。枝は式1つで、`elsif` は
//!   偽の枝の `if` である
//! - `{"call": {"receiver", "name", "arguments": [...], "block", "safe_navigation"}}`：メソッド呼び出し。
//!   演算子（`a + b`、`!a`、`a == b`）も、受け手と引数を持つ呼び出しである。`receiver` と `block` は無ければ `null`。
//!
//! - `{"symbol": 名前}`：シンボルリテラル、`{"array": [...]}`：配列リテラル
//! - `{"nil": {}}`：nil
//! - `{"hash": [[キー, 値], ...]}`：Hash リテラル（キーと値の組だけを持つもの）、`{"constant": 名前}`：定数の参照
//!
//! 対応を定める構文は、整数と真偽値のリテラル、Enum のラベル、Tuple の値、Record の値、`Set[...]`、`nil`、状態変数と定数の参照、括弧、
//! `&&`、`||`、`!`、整数の演算、比較、`if` と条件演算子、`implies`、`some`、`some?`、`none?`、`empty?`、`include?`、`[]`、
//! プロセスのインスタンスの状態の参照、インスタンスをたどる書き方（`all?`、`any?`、`count`）、
//! 量化（`forall`、`exists`）、定数の参照 `const(:名前)`、再帰的な定義の呼び出し（[`fn_call_rel`]）である。
//! 複合型のメソッドと `min`、`max` も含む。
//! ブロックの引数でも操作の外側の名前でもないローカル変数と、Ruby の定数は、宣言の記録に添えた構築時の値
//! （`"values": [{"name", "value"}]`、値はリテラルの節点か、要素がリテラルの Set `{"set": [...]}`）に対応する
//! （[`built_rel`]）。
//! プロセスのステップの式ブロックでは、記録の `"process"` のインスタンスの番号を、IRの操作の名前と照らして確かめ
//! （[`proc_scope`]）、`process` のブロックの引数をその番号に、`s.ローカル変数` をそのインスタンスの状態変数に対応させる。
//! それ以外の構文には対応を定めない（[`ast_rel`] は偽）。
//! 検査は、それらを「対応を確かめられない」と報告し、対応したとは言わない。
//!
//! プロセスのインスタンスは、IRでは `プロセス[番号].名前` という名前の別々の状態変数である。
//! インスタンスをたどる書き方は、インスタンスの数だけ本体を並べたIRに対応する。インスタンスの数は宣言の記録から受け取り、
//! 検査は、その数がIRの状態変数と合うこと（[`procs_ok`]）も確かめる。
//!
//! 型の環境は持たない。型によってIRの式が変わる構文（ラベルの列挙型、`[]` が Map、List、Record、Tuple の
//! どれの取り出しか）は、候補のどれかに対応すればよいと定める。型の合わない選び方をしたIRは、
//! 中核の型付け（[`crate::value::infer::ir_type_of`]）が拒否するので、誤った変換は黙った誤りにならない。

#[cfg(verus_keep_ghost)]
use crate::ir::ir::{lemma_arr_dec, lemma_get_dec, lemma_one_dec};
#[cfg(verus_keep_ghost)]
use crate::ir::ir_json::Json;
#[cfg(verus_keep_ghost)]
use crate::ir::ir_json::{absent, arr, at, get, index_of, nat_of, one, opt_arr, str_of};
use vstd::prelude::*;

verus! {

/// ブロックの引数（束縛変数）。
///
/// - `quant` なら、量化の束縛変数で、IRの局所変数 `ir` を指す
/// - そうでなく `number` なら、インスタンスの番号 `id` を指す
/// - どちらでもなければ、プロセス `process` の `id` 番目のインスタンスを指す
pub struct Bound {
    pub name: Seq<char>,
    pub process: Seq<char>,
    pub id: nat,
    pub number: bool,
    pub quant: bool,
    pub ir: Seq<char>,
}

/// 式を読む文脈。ブロックの引数の名前（状態を指す）、IRの状態変数と定数の名前の列、
/// プロセスの名前とインスタンスの数（同じ位置が対応する）、ブロックの引数（束縛変数）。
///
/// 操作の中の式ブロック（guard）では、さらに外側の名前を持つ。`params` は操作のブロックの公開引数の名前
/// （位置の順）、`locals` は内部選択を代入した局所変数の名前、`choices` はIRの操作の内部選択の名前である。
/// 不変条件と終端条件では、どれも空である。
pub struct AstCtx {
    pub param: Seq<char>,
    pub states: Seq<Seq<char>>,
    pub consts: Seq<Seq<char>>,
    pub procs: Seq<Seq<char>>,
    pub counts: Seq<nat>,
    pub binds: Seq<Bound>,
    pub params: Seq<Seq<char>>,
    pub locals: Seq<Seq<char>>,
    pub choices: Seq<Seq<char>>,
    /// 遷移契約のブロックの引数の名前。遷移後の状態と、（あれば）出力。遷移契約でなければ空。
    pub post: Seq<Seq<char>>,
    /// 構築時の値の名前と、記録の `"values"` の要素 `{"name", "value"}`（同じ位置が対応する）。
    pub vnames: Seq<Seq<char>>,
    pub vals: Seq<crate::ir::ir_json::Json>,
    /// 移行の段階の列。記録の `"phases"` の要素 `{"name": 移行, "variants": [段階, ...]}`（[`phases_ok`] で
    /// IRの列挙型と照らしたもの）。
    pub phases: Seq<crate::ir::ir_json::Json>,
    /// プロセスのステップの式ブロックでは、プロセスの名前、インスタンスの番号、プロセスのブロックの引数の名前
    /// （インスタンスの番号を指す。なければ空）、プロセスのローカル変数の名前。ステップでなければ、空と0。
    pub pname: Seq<char>,
    pub pid: nat,
    pub pparam: Seq<char>,
    pub plocals: Seq<Seq<char>>,
}

pub open spec fn bound_names(bs: Seq<Bound>) -> Seq<Seq<char>> {
    bs.map_values(|b: Bound| b.name)
}

/// 名前 `w` の、インスタンスをたどるブロックの引数。
pub open spec fn lookup(cx: AstCtx, w: Seq<char>) -> Option<Bound> {
    match index_of(bound_names(cx.binds), w) {
        Some(i) => Some(cx.binds[i]),
        None => None,
    }
}

/// 名前 `w` を新しく束縛できる（状態を指す引数とも、外側の引数とも、操作の外側の名前とも重ならない）。
pub open spec fn fresh(cx: AstCtx, w: Seq<char>) -> bool {
    &&& w != cx.param
    &&& index_of(bound_names(cx.binds), w) is None
    &&& index_of(cx.params, w) is None
    &&& index_of(cx.locals, w) is None
    &&& index_of(cx.post, w) is None
}

/// IRの局所変数の名前 `n` が、外側の量化の束縛変数のIRの名前と重ならない（内側の量化が外側の変数を隠さない）。
pub open spec fn ir_fresh(cx: AstCtx, n: Seq<char>) -> bool {
    forall|i: int| 0 <= i < cx.binds.len() && #[trigger] cx.binds[i].quant ==> cx.binds[i].ir != n
}

pub open spec fn with_bound(cx: AstCtx, b: Bound) -> AstCtx {
    AstCtx {
        param: cx.param,
        states: cx.states,
        consts: cx.consts,
        procs: cx.procs,
        counts: cx.counts,
        binds: cx.binds.push(b),
        params: cx.params,
        locals: cx.locals,
        choices: cx.choices,
        post: cx.post,
        vnames: cx.vnames,
        vals: cx.vals,
        phases: cx.phases,
        pname: cx.pname,
        pid: cx.pid,
        pparam: cx.pparam,
        plocals: cx.plocals,
    }
}

/// プロセス `pn` のインスタンスの数。
pub open spec fn proc_count(cx: AstCtx, pn: Seq<char>) -> Option<nat> {
    match index_of(cx.procs, pn) {
        Some(i) => if i < cx.counts.len() {
            Some(cx.counts[i])
        } else {
            None
        },
        None => None,
    }
}

/// 10進の1桁。
pub open spec fn digit(d: nat) -> char {
    if d == 0 {
        '0'
    } else if d == 1 {
        '1'
    } else if d == 2 {
        '2'
    } else if d == 3 {
        '3'
    } else if d == 4 {
        '4'
    } else if d == 5 {
        '5'
    } else if d == 6 {
        '6'
    } else if d == 7 {
        '7'
    } else if d == 8 {
        '8'
    } else {
        '9'
    }
}

/// 0以上の整数の10進の表記。
pub open spec fn dec(k: nat) -> Seq<char>
    decreases k,
{
    if k < 10 {
        seq![digit(k)]
    } else {
        dec(k / 10).push(digit(k % 10))
    }
}

/// プロセス `pn` の `id` 番目のインスタンスの状態変数 `x` の名前 `pn[id].x`（`lib/fmspec/builder.rb` の `process`）。
pub open spec fn inst_name(pn: Seq<char>, id: nat, x: Seq<char>) -> Seq<char> {
    pn + seq!['['] + dec(id) + seq![']', '.'] + x
}

/// 宣言の記録のプロセスの名前 `procs` とインスタンスの数 `counts` が、IRの状態変数 `states` と合う。
/// 各プロセスで、`pn[0].pc` から `pn[n-1].pc` までがあり、`pn[n].pc` がない（`n` は1以上）。
pub open spec fn procs_ok(procs: Seq<Seq<char>>, counts: Seq<nat>, states: Seq<Seq<char>>) -> bool {
    &&& procs.len() == counts.len()
    &&& forall|i: int| 0 <= i < procs.len() ==> #[trigger] counts[i] >= 1 && index_of(states, inst_name(procs[i], counts[i], "pc"@)) is None
    &&& forall|i: int, j: nat| 0 <= i < procs.len() && j < counts[i] ==> index_of(states, #[trigger] inst_name(procs[i], j, "pc"@)) is Some
}

/// 2項の演算子のメソッド名と、IRのキー（`docs/dsl.md` の「式」の「書ける式」の表）。
pub open spec fn binary_key(name: Seq<char>) -> Option<Seq<char>> {
    if name == "+"@ {
        Some("add"@)
    } else if name == "-"@ {
        Some("sub"@)
    } else if name == "*"@ {
        Some("mul"@)
    } else if name == "/"@ {
        Some("div"@)
    } else if name == "%"@ {
        Some("mod"@)
    } else if name == "<"@ {
        Some("lt"@)
    } else if name == "<="@ {
        Some("le"@)
    } else if name == ">"@ {
        Some("gt"@)
    } else if name == ">="@ {
        Some("ge"@)
    } else if name == "=="@ {
        Some("eq"@)
    } else if name == "!="@ {
        Some("ne"@)
    } else {
        None
    }
}

/// IRの式 `e` が、キー `k` とオペランドの配列 `xs` からなる。
pub open spec fn ir_op(e: Json, k: Seq<char>) -> Option<Seq<Json>> {
    match one(e) {
        Some((key, b)) => if key == k {
            arr(b)
        } else {
            None
        },
        None => None,
    }
}

/// 1項の演算子と述語のメソッド名と、IRのキー。
pub open spec fn unary_key(name: Seq<char>) -> Option<Seq<char>> {
    if name == "!"@ {
        Some("not"@)
    } else if name == "some?"@ {
        Some("is_some"@)
    } else if name == "none?"@ {
        Some("is_none"@)
    } else if name == "empty?"@ {
        Some("is_empty"@)
    } else if name == "size"@ {
        Some("size"@)
    } else if name == "first"@ {
        Some("first"@)
    } else if name == "last"@ {
        Some("last"@)
    } else if name == "pop"@ {
        Some("pop"@)
    } else if name == "shift"@ {
        Some("shift"@)
    } else if name == "unwrap"@ {
        Some("unwrap"@)
    } else if name == "keys"@ {
        Some("keys"@)
    } else {
        None
    }
}

/// 引数を取る複合型のメソッド名と、IRのキーと、引数の数（`delete` と `include?`、`[]` を除く）。
pub open spec fn method_key(name: Seq<char>) -> Option<(Seq<char>, nat)> {
    if name == "add"@ {
        Some(("insert"@, 1))
    } else if name == "push"@ {
        Some(("push"@, 1))
    } else if name == "key?"@ {
        Some(("has_key"@, 1))
    } else if name == "union"@ {
        Some(("union"@, 1))
    } else if name == "intersection"@ {
        Some(("intersection"@, 1))
    } else if name == "difference"@ {
        Some(("difference"@, 1))
    } else if name == "subset?"@ {
        Some(("subset"@, 1))
    } else if name == "put"@ {
        Some(("put"@, 2))
    } else {
        None
    }
}

/// 2つの引数を取る関数 `min` と `max` の名前と、比較のIRのキー。
pub open spec fn minmax_key(name: Seq<char>) -> Option<Seq<char>> {
    if name == "min"@ {
        Some("le"@)
    } else if name == "max"@ {
        Some("ge"@)
    } else {
        None
    }
}

/// 受け手のない呼び出しで書く関数の名前と、IRのキーと、引数の数。
pub open spec fn function_key(name: Seq<char>) -> Option<(Seq<char>, nat)> {
    if name == "implies"@ {
        Some(("implies"@, 2))
    } else if name == "some"@ {
        Some(("some"@, 1))
    } else {
        None
    }
}

/// 受け手のない呼び出しで書く、n項の論理演算の名前と、IRのキー。引数は3個以上（2個は `&&` と `||` で書く）。
pub open spec fn nary_key(name: Seq<char>) -> Option<Seq<char>> {
    if name == "all"@ {
        Some("all"@)
    } else if name == "any"@ {
        Some("any"@)
    } else {
        None
    }
}

/// 構文木の式が、シンボルリテラルなら、その名前。
pub open spec fn symbol_of(a: Json) -> Option<Seq<char>> {
    match one(a) {
        Some((k, x)) => if k == "symbol"@ {
            str_of(x)
        } else {
            None
        },
        None => None,
    }
}

/// 構文木の式が、整数リテラルなら、その値。
pub open spec fn integer_of(a: Json) -> Option<i64> {
    match one(a) {
        Some((k, Json::Int(n))) => if k == "integer"@ {
            Some(n)
        } else {
            None
        },
        _ => None,
    }
}

/// IRの式が Enum のラベル `{"enum": {"type": 名前, "variant": ラベル}}` なら、そのラベル。
pub open spec fn enum_variant(e: Json) -> Option<Seq<char>> {
    match one(e) {
        Some((key, o)) => if key == "enum"@ && (get(o, "type"@) matches Some(t) && str_of(t) is Some) {
            match get(o, "variant"@) {
                Some(v) => str_of(v),
                None => None,
            }
        } else {
            None
        },
        None => None,
    }
}

/// `{"field": {"of", "name"}}` の名前が、構文木の引数のシンボル `a` と同じ。
pub open spec fn field_ok(o: Json, a: Json) -> bool {
    symbol_of(a) matches Some(l) && (get(o, "name"@) matches Some(nm) && str_of(nm) == Some(l))
}

/// `{"nth": {"of", "index"}}` の番号が、構文木の引数の整数 `a` と同じ。
pub open spec fn nth_ok(o: Json, a: Json) -> bool {
    integer_of(a) matches Some(n) && get(o, "index"@) == Some(Json::Int(n))
}

/// IRの式が状態変数の参照 `{"var": i}` なら、その添字。
pub open spec fn var_of(e: Json) -> Option<nat> {
    match one(e) {
        Some((k, x)) => if k == "var"@ {
            nat_of(x)
        } else {
            None
        },
        None => None,
    }
}

/// 移行 `m` の段階の列（文脈の段階の列 [`AstCtx::phases`] から読む）。
pub open spec fn phase_list(cx: AstCtx, m: Seq<char>) -> Option<Seq<Seq<char>>> {
    match index_of(cx.phases.map_values(|p: Json| name_of(p)), m) {
        Some(i) => if i < cx.phases.len() {
            match get(cx.phases[i], "variants"@) {
                Some(v) => str_list(v),
                None => None,
            }
        } else {
            None
        },
        None => None,
    }
}

/// 受け手 `r` が `s.移行`（文脈の段階の列に名前がある移行で、プロセスのローカル変数でない）なら、移行の名前。
pub open spec fn migration_of(r: Json, cx: AstCtx) -> Option<Seq<char>> {
    match one(r) {
        Some((k, x)) => if k == "call"@ && plain_call(x) && on_state(x, cx) && call_args(x).len() == 0
            && index_of(cx.plocals, call_name(x)) is None && index_of(cx.phases.map_values(|p: Json| name_of(p)), call_name(x))
            is Some {
            Some(call_name(x))
        } else {
            None
        },
        None => None,
    }
}

/// 接頭辞 `q` の付いた名前 `q.n`。
pub open spec fn qualified_name(q: Seq<char>, n: Seq<char>) -> Seq<char> {
    q + "."@ + n
}

/// 受け手 `r` が `s.接頭辞`（状態変数、定数、プロセス、プロセスのローカル変数のどの名前でもない）なら、接頭辞。
pub open spec fn qualifier_of(r: Json, cx: AstCtx) -> Option<Seq<char>> {
    match one(r) {
        Some((k, x)) => if k == "call"@ && plain_call(x) && on_state(x, cx) && call_args(x).len() == 0 && index_of(
            cx.states,
            call_name(x),
        ) is None && index_of(cx.consts, call_name(x)) is None && index_of(cx.procs, call_name(x)) is None && index_of(
            cx.plocals,
            call_name(x),
        ) is None {
            Some(call_name(x))
        } else {
            None
        },
        None => None,
    }
}

/// IRの式 `y` は、段階の状態変数（添字 `i`）が段階 `l` に等しいこと `{"eq": [{"var": i}, ラベル l]}` である。
pub open spec fn phase_eq(y: Json, i: nat, l: Seq<char>) -> bool {
    ir_op(y, "eq"@) matches Some(zs) && zs.len() == 2 && var_of(zs[0]) == Some(i) && enum_variant(zs[1]) == Some(l)
}

/// 移行 `m` の段階の参照 `s.m.name(引数)` は、IRの式 `e` を表す（`Migration::Ref`）。段階の状態変数は `m.phase`、
/// 段階の列は `vs` である。
///
/// - `phase`（引数なし）：`{"var": m.phase の添字}`
/// - `during(:a, ...)`（1個以上の段階の名前のシンボル）：書いた順に `{"any": [段階 == a, ...]}`
/// - `reached(:p)`（段階の名前のシンボル）：`vs` の `p` から後の段階 `v` について、順に `{"any": [段階 == v, ...]}`
pub open spec fn phase_rel(m: Seq<char>, name: Seq<char>, args: Seq<Json>, e: Json, cx: AstCtx) -> bool {
    phase_list(cx, m) matches Some(vs) && (index_of(cx.states, phase_name(m)) matches Some(i) && if name == "phase"@ {
        args.len() == 0 && var_of(e) == Some(i as nat)
    } else if name == "during"@ {
        args.len() >= 1 && (ir_op(e, "any"@) matches Some(ys) && ys.len() == args.len() && forall|k: int|
            0 <= k < args.len() ==> (symbol_of(#[trigger] args[k]) matches Some(l) && index_of(vs, l) is Some && phase_eq(
                ys[k],
                i as nat,
                l,
            )))
    } else if name == "reached"@ {
        args.len() == 1 && (symbol_of(args[0]) matches Some(p) && (index_of(vs, p) matches Some(j) && (ir_op(e, "any"@)
            matches Some(ys) && ys.len() + j == vs.len() && forall|k: int|
            0 <= k < ys.len() ==> phase_eq(#[trigger] ys[k], i as nat, vs[j + k]))))
    } else {
        false
    })
}

/// 受け手 `r` が `s.プロセス` なら、プロセスの名前とインスタンスの数。
pub open spec fn process_of(r: Json, cx: AstCtx) -> Option<(Seq<char>, nat)> {
    match one(r) {
        Some((k, x)) => if k == "call"@ && plain_call(x) && on_state(x, cx) && call_args(x).len() == 0 {
            match proc_count(cx, call_name(x)) {
                Some(n) => Some((call_name(x), n)),
                None => None,
            }
        } else {
            None
        },
        None => None,
    }
}

/// インスタンスの番号の位置の構文木 `a` が表す整数。
///
/// - 整数リテラル
/// - プロセスのステップで、プロセスのブロックの引数の名前：インスタンスの番号（[`outer_rel`] と同じ）
/// - 整数の構築時の値の名前：記録の値（[`built_rel`] と同じく、状態を指す引数の名前は除く）
/// - Rubyの定数 `{"constant": 名前}`：記録の値。定数の名前は大文字で始まり、引数やローカル変数の名前と重ならないので、
///   それらの名前は除かない
/// - 定義の展開が、定義の本体の構築時の値から作る `{"built": 値}`（ast_expand.rs の instantiated）：その値
///
/// ブロックの引数、操作の公開引数、内部選択を代入した局所変数の名前は、記号的な値なので番号にしない。
pub open spec fn instance_number(a: Json, cx: AstCtx) -> Option<int> {
    match integer_of(a) {
        Some(n) => Some(n as int),
        None => match one(a) {
            Some((k, x)) => if k == "local"@ {
                match str_of(x) {
                    Some(w) => if lookup(cx, w) is Some || index_of(cx.params, w) is Some || index_of(cx.locals, w) is Some
                        || w == cx.param {
                        None
                    } else if cx.pparam.len() > 0 && w == cx.pparam {
                        Some(cx.pid as int)
                    } else {
                        match index_of(cx.vnames, w) {
                            Some(i) => if i < cx.vals.len() {
                                match get(cx.vals[i], "value"@) {
                                    Some(v) => match integer_of(v) {
                                        Some(n) => Some(n as int),
                                        None => None,
                                    },
                                    None => None,
                                }
                            } else {
                                None
                            },
                            None => None,
                        }
                    },
                    None => None,
                }
            } else if k == "built"@ {
                match integer_of(x) {
                    Some(n) => Some(n as int),
                    None => None,
                }
            } else if k == "constant"@ {
                // Ruby の定数は、整数の構築時の値（ローカル変数や引数と名前が重ならない）
                match str_of(x) {
                    Some(w) => match index_of(cx.vnames, w) {
                        Some(i) => if i < cx.vals.len() {
                            match get(cx.vals[i], "value"@) {
                                Some(v) => match integer_of(v) {
                                    Some(n) => Some(n as int),
                                    None => None,
                                },
                                None => None,
                            }
                        } else {
                            None
                        },
                        None => None,
                    },
                    None => None,
                }
            } else {
                None
            },
            None => None,
        },
    }
}

/// 受け手 `r` が指すインスタンス（プロセスの名前と番号）。`s.プロセス[番号]`（番号は [`instance_number`]）か、
/// インスタンスをたどるブロックの引数。
pub open spec fn instance_of(r: Json, cx: AstCtx) -> Option<(Seq<char>, nat)> {
    match one(r) {
        Some((k, x)) => if k == "local"@ {
            match str_of(x) {
                Some(w) => match lookup(cx, w) {
                    Some(bd) => if bd.number || bd.quant {
                        None
                    } else {
                        Some((bd.process, bd.id))
                    },
                    None => None,
                },
                None => None,
            }
        } else if k == "call"@ && plain_call(x) && call_name(x) == "[]"@ && call_args(x).len() == 1 && get(x, "receiver"@) is Some {
            match (instance_number(call_args(x)[0], cx), process_of(at(x, "receiver"@), cx)) {
                (Some(n), Some((pn, count))) => if 0 <= n < count {
                    Some((pn, n as nat))
                } else {
                    None
                },
                _ => None,
            }
        } else {
            None
        },
        None => None,
    }
}

/// インスタンス（プロセス `pn` の `id` 番目）の `name` は、IRの式 `e` を表す。
///
/// - `done`：`{"eq": [{"var": pn[id].pc の添字}, ラベル done]}`、`crashed` も同じ形（ラベルは crashed）
/// - それ以外の名前（`pc`、`crashes`、ローカル変数）：`{"var": pn[id].name の添字}`
pub open spec fn member_rel(pn: Seq<char>, id: nat, name: Seq<char>, e: Json, cx: AstCtx) -> bool {
    if name == "done"@ || name == "crashed"@ {
        ir_op(e, "eq"@) matches Some(ys) && ys.len() == 2 && (index_of(cx.states, inst_name(pn, id, "pc"@)) matches Some(i)
            && var_of(ys[0]) == Some(i as nat)) && enum_variant(ys[1]) == Some(name)
    } else {
        index_of(cx.states, inst_name(pn, id, name)) matches Some(i) && var_of(e) == Some(i as nat)
    }
}

/// `count` の展開 `ite(本体, 1, 0)` の和（左から足す）の、`n` 個の項。
pub open spec fn count_terms(e: Json, n: nat) -> Option<Seq<Json>>
    decreases n,
{
    if n == 0 {
        None
    } else if n == 1 {
        Some(seq![e])
    } else {
        match ir_op(e, "add"@) {
            Some(ys) => if ys.len() == 2 {
                match count_terms(ys[0], (n - 1) as nat) {
                    Some(ts) => Some(ts.push(ys[1])),
                    None => None,
                }
            } else {
                None
            },
            None => None,
        }
    }
}

/// インスタンスをたどる書き方 `name` の、インスタンスの数 `n` だけ並んだ項。
pub open spec fn iter_terms(name: Seq<char>, e: Json, n: nat) -> Option<Seq<Json>> {
    if name == "all?"@ {
        ir_op(e, "all"@)
    } else if name == "any?"@ {
        ir_op(e, "any"@)
    } else if name == "count"@ {
        count_terms(e, n)
    } else {
        None
    }
}

/// 項から、本体に対応する式を取り出す。`count` の項は `{"ite": [本体, {"int": 1}, {"int": 0}]}`。
pub open spec fn term_body(name: Seq<char>, t: Json) -> Option<Json> {
    if name == "count"@ {
        match ir_op(t, "ite"@) {
            Some(ys) => if ys.len() == 3 && one(ys[1]) == Some(("int"@, Json::Int(1))) && one(ys[2]) == Some(
                ("int"@, Json::Int(0)),
            ) {
                Some(ys[0])
            } else {
                None
            },
            None => None,
        }
    } else {
        Some(t)
    }
}

/// インスタンスをたどるブロック `{"block": {"parameters": [w] か [w, i], "body": [本体]}}` の、引数の名前と本体。
pub open spec fn iter_block(blk: Json) -> Option<(Seq<char>, Option<Seq<char>>, Json)> {
    match one(blk) {
        Some((k, bb)) => if k == "block"@ && get(bb, "parameters"@) is Some && get(bb, "body"@) is Some {
            match (arr(at(bb, "parameters"@)), arr(at(bb, "body"@))) {
                (Some(ps), Some(xs)) => if xs.len() == 1 && ps.len() == 1 {
                    match str_of(ps[0]) {
                        Some(w) => Some((w, None, xs[0])),
                        None => None,
                    }
                } else if xs.len() == 1 && ps.len() == 2 {
                    match (str_of(ps[0]), str_of(ps[1])) {
                        (Some(w), Some(i)) => Some((w, Some(i), xs[0])),
                        _ => None,
                    }
                } else {
                    None
                },
                _ => None,
            }
        } else {
            None
        },
        None => None,
    }
}

/// 本体を読む文脈。`w` はプロセス `pn` の `id` 番目のインスタンス、`num`（あれば）はその番号を指す。
pub open spec fn iter_cx(cx: AstCtx, w: Seq<char>, num: Option<Seq<char>>, pn: Seq<char>, id: nat) -> AstCtx {
    let c = with_bound(cx, Bound { name: w, process: pn, id, number: false, quant: false, ir: Seq::empty() });
    match num {
        Some(i) => with_bound(c, Bound { name: i, process: pn, id, number: true, quant: false, ir: Seq::empty() }),
        None => c,
    }
}

/// 量化の本体を読む文脈。`x` はIRの局所変数 `n` を指す（`process` と `id` は使わない）。
pub open spec fn quant_cx(cx: AstCtx, x: Seq<char>, n: Seq<char>) -> AstCtx {
    with_bound(cx, Bound { name: x, process: x, id: 0, number: false, quant: true, ir: n })
}

/// 構文木の式 `a` は、文脈 `cx` のもとで、IRの式 `e` を表す。
pub open spec fn ast_rel(a: Json, e: Json, cx: AstCtx) -> bool
    decreases a, 5nat,
    via ast_rel_dec
{
    match one(a) {
        Some((k, b)) => node_rel(k, b, e, cx),
        None => false,
    }
}

/// 構文木の節点（種類 `k`、中身 `b`）は、IRの式 `e` を表す。
pub open spec fn node_rel(k: Seq<char>, b: Json, e: Json, cx: AstCtx) -> bool
    decreases b, 4nat,
    via node_rel_dec
{
    if lit_kind(k) {
        lit_rel(k, b, e)
    } else if k == "array"@ {
        // Tuple の値 [a, b, ...] は {"tuple": [a, b, ...]}、List の値は {"list": {..., "items": [a, b, ...]}}（[`list_value_rel`]）
        (ir_op(e, "tuple"@) matches Some(ys) && args_rel(b, ys, cx)) || list_value_rel(b, e, cx)
    } else if k == "if"@ {
        // if と条件演算子は {"ite": [条件, 真の枝, 偽の枝]}
        ir_op(e, "ite"@) matches Some(ys) && ys.len() == 3 && args_rel(b, ys, cx)
    } else if k == "constant"@ {
        // Ruby の定数は、構築時の値（[`built_rel`]）
        str_of(b) matches Some(w) && built_rel(w, e, cx)
    } else if k == "nil"@ {
        // nil は値のない Option {"none": 型}。型は制約しない（相手の型と合わなければ、中核の型付けが拒否する）
        one(e) matches Some((key, _)) && key == "none"@
    } else if k == "hash"@ {
        // Record の値 { a: x, ... } は {"record": [{"name": "a", "expr": x}, ...]}（[`record_rel`]）、
        // Map の値 { k => v, ... } は {"map": {..., "items": [[k, v], ...]}}（[`map_rel`]）
        record_rel(b, e, cx) || map_rel(b, e, cx)
    } else if k == "parentheses"@ {
        // (式) は、その式
        arr(b) matches Some(xs) && xs.len() == 1 && ast_rel(xs[0], e, cx)
    } else if k == "and"@ {
        // a && b は {"all": [a, b]}
        pair_rel(b, ir_op(e, "all"@), cx)
    } else if k == "or"@ {
        // a || b は {"any": [a, b]}
        pair_rel(b, ir_op(e, "any"@), cx)
    } else if k == "call"@ {
        call_rel(b, e, cx)
    } else if k == "built"@ {
        // 定義の展開が、定義の本体の構築時の値の参照から作る節点 {"built": 値}（ast_expand.rs の instantiated）。
        // 構文木の射影には現れない。値は、宣言の構築時の値と同じ規則（[`built_value_rel`]）でIRの式を表す
        one(b) matches Some((k2, b2)) && built_value_rel(k2, b2, e)
    } else if k == "local"@ {
        // 量化の束縛変数は {"local": IRの名前}、インスタンスの番号を指す引数 i は {"int": 番号}。
        // ブロックの引数でなければ、操作の外側の名前（[`outer_rel`]）
        str_of(b) matches Some(w) && match lookup(cx, w) {
            Some(bd) => one(e) matches Some((key, x)) && if bd.quant {
                key == "local"@ && str_of(x) == Some(bd.ir)
            } else {
                bd.number && key == "int"@ && (x matches Json::Int(n) && n as int == bd.id as int)
            },
            None => post_rel(w, e, cx),
        }
    } else {
        false
    }
}

/// IRの Record のフィールドの名前。
pub open spec fn field_name(f: Json) -> Option<Seq<char>> {
    match get(f, "name"@) {
        Some(n) => str_of(n),
        None => None,
    }
}

/// Hash の組 `p`（`[キー, 値]`）のキーが、シンボルリテラルなら、その名前。
pub open spec fn pair_key(p: Json) -> Option<Seq<char>> {
    match arr(p) {
        Some(kv) => if kv.len() == 2 {
            symbol_of(kv[0])
        } else {
            None
        },
        None => None,
    }
}

/// Hash の組の列 `ps` の `n` 番目から先で、キーが `l` の最初の組の位置。
pub open spec fn key_index(ps: Seq<Json>, l: Seq<char>, n: nat) -> Option<nat>
    decreases ps.len() - n,
{
    if n >= ps.len() {
        None
    } else if pair_key(ps[n as int]) == Some(l) {
        Some(n)
    } else {
        key_index(ps, l, n + 1)
    }
}

/// Hash の値 `b`（`[キー, 値]` の組の配列）は、IRの Record の値 `{"record": [{"name", "expr"}, ...]}` を表す。
///
/// IRのフィールドは型の順に並び、Hash の組の順とは限らない。フィールドの名前は互いに異なり、フィールドと組は同じ数で、
/// どのフィールドについても、キーがその名前の最初の組の値が、フィールドの `expr` を表す。名前が異なるので、フィールドから
/// 組への対応は単射になり、数が同じなので、どの組もちょうど1つのフィールドに対応する。
pub open spec fn record_rel(b: Json, e: Json, cx: AstCtx) -> bool
    decreases b, 3nat,
    via record_rel_dec
{
    arr(b) matches Some(ps) && (one(e) matches Some((k, f)) && k == "record"@ && (arr(f) matches Some(fs) && fs.len()
        == ps.len() && (forall|i: int, j: int|
        0 <= i < j < fs.len() ==> #[trigger] field_name(fs[i]) != #[trigger] field_name(fs[j])) && forall|i: int|
        0 <= i < fs.len() ==> (#[trigger] field_name(fs[i]) matches Some(l) && (key_index(ps, l, 0) matches Some(j)
            && j < ps.len() && assoc_rel(ps[j as int], fs[i], cx)))))
}

/// 配列リテラルの要素の配列 `b` は、IRの List の値 `{"list": {"of": 型, "max": 上限, "items": [a, ...]}}` を表す。
/// 要素は記述順に対応する。要素の数が上限を超えないことは、中核の型付けが確かめる。
pub open spec fn list_value_rel(b: Json, e: Json, cx: AstCtx) -> bool
    decreases b, 3nat,
{
    one(e) matches Some((k, o)) && k == "list"@ && get(o, "of"@) is Some && get(o, "max"@) is Some && (get(o, "items"@)
        matches Some(it) && (arr(it) matches Some(ys) && args_rel(b, ys, cx)))
}

/// Hash の値 `b`（`[キー, 値]` の組の配列）は、IRの Map の値 `{"map": {"key": 型, "value": 型, "items": [[k, v], ...]}}`
/// を表す。IRの Map の値は組を記述順に put するので、組は記述順に、キーはキーに、値は値に対応する。
pub open spec fn map_rel(b: Json, e: Json, cx: AstCtx) -> bool
    decreases b, 3nat,
    via map_rel_dec
{
    arr(b) matches Some(ps) && (one(e) matches Some((k, o)) && k == "map"@ && get(o, "key"@) is Some && get(o, "value"@)
        is Some && (get(o, "items"@) matches Some(it) && (arr(it) matches Some(ys) && ys.len() == ps.len() && forall|i: int|
        0 <= i < ps.len() ==> entry_rel(#[trigger] ps[i], ys[i], cx))))
}

/// Hash の組 `p`（`[キー, 値]`）は、IRの Map の組 `y`（`[キー, 値]`）を表す。
pub open spec fn entry_rel(p: Json, y: Json, cx: AstCtx) -> bool
    decreases p, 2nat,
    via entry_rel_dec
{
    arr(p) matches Some(kv) && kv.len() == 2 && (arr(y) matches Some(ky) && ky.len() == 2 && ast_rel(kv[0], ky[0], cx)
        && ast_rel(kv[1], ky[1], cx))
}

/// Hash の組 `p`（`[キー, 値]`）の値は、IRの Record のフィールド `f`（`{"name", "expr"}`）の `expr` を表す。
pub open spec fn assoc_rel(p: Json, f: Json, cx: AstCtx) -> bool
    decreases p, 2nat,
    via assoc_rel_dec
{
    arr(p) matches Some(kv) && kv.len() == 2 && get(f, "expr"@) is Some && ast_rel(kv[1], at(f, "expr"@), cx)
}

/// `Set[a, ...]`（受け手が定数 `Set` の `[]`）は、IRの `{"set": {"of": 型, "items": [a, ...]}}` を表す。
/// 要素の型は制約しない（相手の型と合わなければ、中核の型付けが拒否する）。
pub open spec fn set_ctor(b: Json) -> bool {
    get(b, "receiver"@) matches Some(r) && (one(r) matches Some((k, x)) && k == "constant"@ && str_of(x) == Some("Set"@))
}

/// リテラルの節点の種類（整数、true、false、シンボル）。
pub open spec fn lit_kind(k: Seq<char>) -> bool {
    k == "integer"@ || k == "true"@ || k == "false"@ || k == "symbol"@
}

/// リテラルの節点（種類 `k`、中身 `b`）は、IRの式 `e` を表す。構築時の値も、この規則で読む。
pub open spec fn lit_rel(k: Seq<char>, b: Json, e: Json) -> bool {
    if k == "integer"@ {
        // 整数リテラル n は {"int": n}
        b matches Json::Int(n) && (one(e) matches Some((key, x)) && key == "int"@ && x == Json::Int(n))
    } else if k == "true"@ {
        // true は {"bool": true}
        one(e) == Some(("bool"@, Json::Bool(true)))
    } else if k == "false"@ {
        one(e) == Some(("bool"@, Json::Bool(false)))
    } else if k == "symbol"@ {
        // Enum のラベル :l は {"enum": {"type": 型, "variant": l}}。型は制約しない（相手の型と合わなければ、
        // 中核の型付けが拒否する）
        str_of(b) matches Some(l) && enum_variant(e) == Some(l)
    } else {
        false
    }
}

/// IRの式が空のオブジェクトを値に持つ `{key: {}}` か。
pub open spec fn empty_ref(e: Json, key: Seq<char>) -> bool {
    one(e) matches Some((k, x)) && k == key && (x matches Json::Obj(ms) && ms@.len() == 0)
}

/// ブロックの引数でない名前 `w` は、IRの式 `e` を表す。遷移契約の出力を指す引数なら `{"output": {}}`
/// （遷移後の状態を指す引数は、それだけでは式にならない）。そうでなければ操作の外側の名前（[`outer_rel`]）。
pub open spec fn post_rel(w: Seq<char>, e: Json, cx: AstCtx) -> bool {
    match index_of(cx.post, w) {
        Some(j) => j == 1 && empty_ref(e, "output"@),
        None => outer_rel(w, e, cx),
    }
}

/// IRの式が `{key: i}`（i は0以上の整数）なら、その i。
pub open spec fn index_ref(e: Json, key: Seq<char>) -> Option<nat> {
    match one(e) {
        Some((k, x)) => if k == key {
            nat_of(x)
        } else {
            None
        },
        None => None,
    }
}

/// 操作の外側の名前 `w` は、IRの式 `e` を表す。
///
/// - 操作のブロックの `i` 番目の公開引数の名前：`{"param": i}`
/// - 内部選択を代入した局所変数（名前は内部選択と同じ）：`{"choice": j}`（j はIRの操作の内部選択の位置）
/// - プロセスのステップで、プロセスのブロックの引数の名前：`{"int": インスタンスの番号}`
/// - どれでもなければ、構築時の値（[`built_rel`]）
pub open spec fn outer_rel(w: Seq<char>, e: Json, cx: AstCtx) -> bool {
    match index_of(cx.params, w) {
        Some(i) => index_ref(e, "param"@) == Some(i as nat),
        None => match index_of(cx.locals, w) {
            Some(_) => index_of(cx.choices, w) matches Some(j) && index_ref(e, "choice"@) == Some(j as nat),
            // プロセスのブロックの引数は、インスタンスの番号 {"int": 番号}
            None => if cx.pparam.len() > 0 && w == cx.pparam {
                one(e) matches Some((key, x)) && key == "int"@ && (x matches Json::Int(n) && n as int == cx.pid as int)
            } else {
                built_rel(w, e, cx)
            },
        },
    }
}

/// 構築時の値の名前 `w` は、IRの式 `e` を表す。記録の値が `e` に対応する（[`built_value_rel`]）。
/// 状態を指す引数の名前は、構築時の値にしない。名前は、Ruby のローカル変数か定数の名前である。
pub open spec fn built_rel(w: Seq<char>, e: Json, cx: AstCtx) -> bool {
    w != cx.param && match index_of(cx.vnames, w) {
        Some(i) => i < cx.vals.len() && get(cx.vals[i], "value"@) is Some && (one(at(cx.vals[i], "value"@)) matches Some(
            (k, b),
        ) && built_value_rel(k, b, e)),
        None => false,
    }
}

/// 構築時の値の、Record のフィールドの値（種類 `k`、中身 `b`）は、IRの式 `e` を表す。リテラルは [`lit_rel`] で、
/// `{"nil": {}}`（値のない Option）は `{"none": 型}` である。
pub open spec fn built_scalar_rel(k: Seq<char>, b: Json, e: Json) -> bool {
    if lit_kind(k) {
        lit_rel(k, b, e)
    } else {
        k == "nil"@ && (one(e) matches Some((key, _)) && key == "none"@)
    }
}

/// 構築時の値の Hash の組 `p`（`[キー, 値]`）の値は、IRの Record のフィールド `f` の `expr` を表す
/// （[`built_scalar_rel`]）。
pub open spec fn built_field_rel(p: Json, f: Json) -> bool {
    arr(p) matches Some(kv) && kv.len() == 2 && get(f, "expr"@) is Some && (one(kv[1]) matches Some((k, b))
        && built_scalar_rel(k, b, at(f, "expr"@)))
}

/// 構築時の値（種類 `k`、中身 `b`）は、IRの式 `e` を表す。
///
/// - リテラル（整数、true、false、シンボル）は、構文木のリテラルと同じ規則（[`lit_rel`]）
/// - `{"nil": {}}`（値のない Option）は、構文木の nil と同じく `{"none": 型}`。型は制約しない
/// - `{"set": [リテラル, ...]}`（要素がリテラルの Set）は、IRの `{"set": {"of": 型, "items": [...]}}` で、
///   要素は記録の順にリテラルの規則で対応する。要素の型は制約しない（中核の型付けに任せる）
/// - `{"hash": [[キー, 値], ...]}`（キーがシンボルで、値がリテラルか nil の Hash）は、IRの Record の値で、
///   構文木の Hash と同じく、フィールドの名前で組と対応する（[`record_rel`]）。値は [`built_scalar_rel`] で対応する
pub open spec fn built_value_rel(k: Seq<char>, b: Json, e: Json) -> bool {
    if lit_kind(k) || k == "nil"@ {
        built_scalar_rel(k, b, e)
    } else if k == "hash"@ {
        arr(b) matches Some(ps) && (one(e) matches Some((key, f)) && key == "record"@ && (arr(f) matches Some(fs)
            && fs.len() == ps.len() && (forall|i: int, j: int|
            0 <= i < j < fs.len() ==> #[trigger] field_name(fs[i]) != #[trigger] field_name(fs[j])) && forall|i: int|
            0 <= i < fs.len() ==> (#[trigger] field_name(fs[i]) matches Some(l) && (key_index(ps, l, 0) matches Some(j)
                && j < ps.len() && built_field_rel(ps[j as int], fs[i])))))
    } else if k == "set"@ {
        arr(b) matches Some(vs) && (one(e) matches Some((key, o)) && key == "set"@ && get(o, "of"@) is Some && (get(
            o,
            "items"@,
        ) matches Some(it) && (arr(it) matches Some(ys) && ys.len() == vs.len() && forall|i: int|
            0 <= i < vs.len() ==> (one(#[trigger] vs[i]) matches Some((k2, b2)) && lit_kind(k2) && lit_rel(k2, b2, ys[i])))))
    } else {
        false
    }
}

/// 構文木の2つの式の配列 `b` が、IRのオペランドの配列 `es` を表す。
pub open spec fn pair_rel(b: Json, es: Option<Seq<Json>>, cx: AstCtx) -> bool
    decreases b, 0nat,
    via pair_rel_dec
{
    arr(b) matches Some(xs) && xs.len() == 2 && (es matches Some(ys) && ys.len() == 2 && ast_rel(xs[0], ys[0], cx)
        && ast_rel(xs[1], ys[1], cx))
}

/// ブロックを持たず、安全参照（`&.`）でない呼び出し。
pub open spec fn plain_call(b: Json) -> bool {
    &&& absent(b, "block"@)
    &&& get(b, "safe_navigation"@) == Some(Json::Bool(false))
    &&& get(b, "name"@) is Some
    &&& str_of(at(b, "name"@)) is Some
    &&& get(b, "arguments"@) is Some
    &&& arr(at(b, "arguments"@)) is Some
}

pub open spec fn call_name(b: Json) -> Seq<char> {
    str_of(at(b, "name"@))->Some_0
}

pub open spec fn call_args(b: Json) -> Seq<Json> {
    arr(at(b, "arguments"@))->Some_0
}

/// 受け手がブロックの引数（状態）である。
pub open spec fn on_state(b: Json, cx: AstCtx) -> bool {
    get(b, "receiver"@) matches Some(r) && (one(r) matches Some((k, x)) && k == "local"@ && str_of(x) == Some(cx.param))
}

/// 受け手が遷移契約の遷移後の状態を指す引数である。
pub open spec fn on_next(b: Json, cx: AstCtx) -> bool {
    cx.post.len() >= 1 && (get(b, "receiver"@) matches Some(r) && (one(r) matches Some((k, x)) && k == "local"@
        && str_of(x) == Some(cx.post[0])))
}

/// 呼び出し（中身 `b`）は、IRの式 `e` を表す。
///
/// - `s.名前`：名前が状態変数で、`{"var": 添字}`（最初に見つかった添字）。定数は `const(:名前)` で書き、`s.名前` では表さない
/// - 遷移契約の `t.名前`：名前が状態変数で、`{"next": 添字}`
/// - 受け手のない `f(a, ...)`：[`function_key`] のキーで `{キー: [a, ...]}`
/// - 受け手のない `all(a, b, c, ...)` と `any(...)`（引数は3個以上）：`{"all": [a, b, c, ...]}` と `{"any": [...]}`
/// - 受け手がインスタンス（[`instance_of`]）の `r.name`：[`member_rel`]
/// - それ以外の受け手のある呼び出し：[`method_rel`]
/// - ブロックを持つ呼び出し：受け手がなければ [`quant_rel`]、あれば [`iter_rel`]
pub open spec fn call_rel(b: Json, e: Json, cx: AstCtx) -> bool
    decreases b, 3nat,
    via call_rel_dec
{
    if absent(b, "block"@) {
        plain_call(b) && {
            let name = call_name(b);
            let args = call_args(b);
            if on_state(b, cx) {
                // プロセスのステップでは、ローカル変数 `s.名前` はインスタンスの状態変数 `プロセス[番号].名前`
                args.len() == 0 && if index_of(cx.plocals, name) is Some {
                    index_of(cx.states, inst_name(cx.pname, cx.pid, name)) matches Some(i) && var_of(e) == Some(i as nat)
                } else {
                    match index_of(cx.states, name) {
                    Some(i) => var_of(e) == Some(i as nat),
                    None => false,
                    }
                }
            } else if on_next(b, cx) {
                args.len() == 0 && if index_of(cx.plocals, name) is Some {
                    index_of(cx.states, inst_name(cx.pname, cx.pid, name)) matches Some(i) && index_ref(e, "next"@) == Some(
                        i as nat,
                    )
                } else {
                    match index_of(cx.states, name) {
                    Some(i) => index_ref(e, "next"@) == Some(i as nat),
                    None => false,
                    }
                }
            } else if set_ctor(b) {
                name == "[]"@ && (one(e) matches Some((k, o)) && k == "set"@ && get(o, "of"@) is Some && (get(o, "items"@)
                    matches Some(it) && (arr(it) matches Some(ys) && args_rel(at(b, "arguments"@), ys, cx))))
            } else if get(b, "receiver"@) == Some(Json::Null) {
                match minmax_key(name) {
                    // min(a, b) は {"ite": [{"le": [a, b]}, a, b]}、max は "ge"（`Functions#min`）。
                    // 比較のオペランドも枝も、引数 a、b を表す
                    Some(cmp) => args.len() == 2 && (ir_op(e, "ite"@) matches Some(ys) && ys.len() == 3 && (ir_op(
                        ys[0],
                        cmp,
                    ) matches Some(zs) && args_rel(at(b, "arguments"@), zs, cx) && args_rel(
                        at(b, "arguments"@),
                        ys.skip(1),
                        cx,
                    ))),
                    None => match nary_key(name) {
                        Some(key) => args.len() >= 3 && (ir_op(e, key) matches Some(ys) && args_rel(
                            at(b, "arguments"@),
                            ys,
                            cx,
                        )),
                        None => match function_key(name) {
                            Some((key, n)) => args.len() == n && (ir_op(e, key) matches Some(ys) && args_rel(
                                at(b, "arguments"@),
                                ys,
                                cx,
                            )),
                            // const(:名前) は、定数 {"const": 名前}
                            None => if name == "const"@ {
                                args.len() == 1 && (symbol_of(args[0]) matches Some(c) && index_of(cx.consts, c) is Some
                                    && (one(e) matches Some((k, x)) && k == "const"@ && str_of(x) == Some(c)))
                            } else {
                                fn_call_rel(b, name, e, cx)
                            },
                        },
                    },
                }
            } else {
                match get(b, "receiver"@) {
                    Some(r) => match migration_of(r, cx) {
                        Some(m) => phase_rel(m, name, args, e, cx),
                        None => match qualifier_of(r, cx) {
                            // `s.接頭辞.名前` は、状態変数 `接頭辞.名前`（合成したモデルの、各モデルの状態変数）
                            Some(q) => args.len() == 0 && (index_of(cx.states, qualified_name(q, name)) matches Some(i)
                                && var_of(e) == Some(i as nat)),
                            None => match instance_of(r, cx) {
                                Some((pn, id)) => args.len() == 0 && member_rel(pn, id, name, e, cx),
                                None => method_rel(b, name, args, e, cx),
                            },
                        },
                    },
                    None => method_rel(b, name, args, e, cx),
                }
            }
        }
    } else if get(b, "receiver"@) == Some(Json::Null) {
        quant_rel(b, e, cx)
    } else {
        iter_rel(b, e, cx)
    }
}

/// 受け手のない `f(a, ...)` は、再帰的な定義の呼び出し `{"call": {"fn": "f", "args": [a, ...]}}` を表す。
/// 名前が式の関数（`ite` など）でない呼び出しに限る。呼ばれる関数がソースの再帰的な定義に対応することは、
/// 宣言の記録の側で確かめる（`function` の記録と [`func_decl_rel`]、IRのどの関数にも記録があること）。
pub open spec fn fn_call_rel(b: Json, name: Seq<char>, e: Json, cx: AstCtx) -> bool
    decreases b, 2nat,
    via fn_call_rel_dec
{
    one(e) matches Some((k, o)) && k == "call"@ && (get(o, "fn"@) matches Some(fj) && str_of(fj) == Some(name)) && get(
        o,
        "args"@,
    ) is Some && (arr(at(o, "args"@)) matches Some(ys) && get(b, "arguments"@) is Some && args_rel(
        at(b, "arguments"@),
        ys,
        cx,
    ))
}

/// 量化 `forall(範囲) { |x| 本体 }`（`exists` も同じ）は、IRの式
/// `{"forall": {"name": n, "type" か "in": 範囲, "body": 本体}}` を表す。本体は、`x` がIRの局所変数 `n` を指す文脈で読む。
///
/// - 範囲が型の書き方（[`is_type`]）なら `"type"` にその型（[`type_rel`]）、それ以外の式なら `"in"` にその式
/// - `x` は状態を指す引数とも外側の引数とも重ならない（[`fresh`]）。`n` は外側の量化のIRの名前と重ならない（[`ir_fresh`]）
pub open spec fn quant_rel(b: Json, e: Json, cx: AstCtx) -> bool
    decreases b, 2nat,
    via quant_rel_dec
{
    &&& get(b, "safe_navigation"@) == Some(Json::Bool(false))
    &&& get(b, "name"@) is Some
    &&& str_of(at(b, "name"@)) is Some
    &&& (call_name(b) == "forall"@ || call_name(b) == "exists"@)
    &&& get(b, "arguments"@) is Some
    &&& get(b, "block"@) is Some
    &&& arr(at(b, "arguments"@)) matches Some(args) && args.len() == 1 && (iter_block(at(b, "block"@)) matches Some(
        (x, num, body),
    ) && num is None && fresh(cx, x) && (one(e) matches Some((k, o)) && k == call_name(b) && (get(o, "name"@) matches Some(
        nj,
    ) && str_of(nj) matches Some(n) && ir_fresh(cx, n) && get(o, "body"@) is Some && if is_type(args[0]) {
        absent(o, "in"@) && (get(o, "type"@) matches Some(t) && type_rel(args[0], t, cx))
    } else {
        absent(o, "type"@) && get(o, "in"@) is Some && ast_rel(args[0], at(o, "in"@), cx)
    } && ast_rel(body, at(o, "body"@), quant_cx(cx, x, n)))))
}

/// 受け手のない、ブロックを持たない呼び出し `{"call": c}` の `c`。型の書き方（`int(...)`、`bool`、`option(...)`）に使う。
pub open spec fn type_call(a: Json) -> Option<Json> {
    match one(a) {
        Some((k, c)) => if k == "call"@ && absent(c, "receiver"@) && plain_call(c) {
            Some(c)
        } else {
            None
        },
        None => None,
    }
}

/// 構文木の式が、量化の範囲の型の書き方である。Enum の名前のシンボル、または `int`、`bool`、`option` の呼び出し。
pub open spec fn is_type(a: Json) -> bool {
    symbol_of(a) is Some || (type_call(a) matches Some(c) && (call_name(c) == "int"@ || call_name(c) == "bool"@
        || call_name(c) == "option"@))
}

/// 範囲 `a..b`（`a...b`）の構文木の、両端と、終わりを含まないか。
pub open spec fn range_of(a: Json) -> Option<(Json, Json, bool)> {
    match one(a) {
        Some((k, x)) => if k == "range"@ || k == "exclusive_range"@ {
            match arr(x) {
                Some(xs) => if xs.len() == 2 {
                    Some((xs[0], xs[1], k == "exclusive_range"@))
                } else {
                    None
                },
                None => None,
            }
        } else {
            None
        },
        None => None,
    }
}

/// 範囲の終わり `h` から求める、範囲の最後の値。終わりを含まない範囲（`...`）なら1を引く。
pub open spec fn range_last(h: int, exclusive: bool) -> int {
    if exclusive {
        h - 1
    } else {
        h
    }
}

/// IRの型 `t` が、整数の型 `{"int": {"min": l, "max": h}}` である。
pub open spec fn int_type_is(t: Json, l: int, h: int) -> bool {
    match one(t) {
        Some((k, o)) => k == "int"@ && (o matches Json::Obj(ms) && ms@.len() == 2) && (get(o, "min"@) matches Some(
            Json::Int(m),
        ) && m as int == l) && (get(o, "max"@) matches Some(Json::Int(m)) && m as int == h),
        None => false,
    }
}

/// 入れ子のない型の書き方 `a` が、IRの型 `t` を表す。
///
/// - `:名前`：`{"enum": 名前}`
/// - `bool`：`{"bool": {}}`
/// - `int(下限..上限)`：`{"int": {"min": 下限, "max": 上限}}`。両端は、インスタンスの番号と同じく、整数リテラル、
///   プロセスのブロックの引数、整数の構築時の値のどれか（[`instance_number`]）。`int(下限...終わり)` は、終わりから
///   1を引いた範囲（[`range_last`]）。範囲は空でない。IRの整数は64ビット整数なので、書いた両端と1を引いた終わりが
///   64ビット整数に収まることは、[`int_type_is`] から従う（docs/plans/notation_revision.md の6）
pub open spec fn base_type_rel(a: Json, t: Json, cx: AstCtx) -> bool {
    match symbol_of(a) {
        Some(l) => one(t) matches Some((tk, tv)) && tk == "enum"@ && str_of(tv) == Some(l),
        None => match type_call(a) {
            Some(c) => if call_name(c) == "bool"@ {
                call_args(c).len() == 0 && (one(t) matches Some((tk, tv)) && tk == "bool"@ && (tv matches Json::Obj(ms)
                    && ms@.len() == 0))
            } else if call_name(c) == "int"@ {
                call_args(c).len() == 1 && match range_of(call_args(c)[0]) {
                    Some((lo, hi, exclusive)) => match (instance_number(lo, cx), instance_number(hi, cx)) {
                        (Some(l), Some(h)) => l <= range_last(h, exclusive) && int_type_is(t, l, range_last(h, exclusive)),
                        _ => false,
                    },
                    None => false,
                }
            } else {
                false
            },
            None => false,
        },
    }
}

/// 型の書き方 `a` が、IRの型 `t` を表す。入れ子のない型（[`base_type_rel`]）か、その `option(...)` の
/// `{"option": 中の型}`。
pub open spec fn type_rel(a: Json, t: Json, cx: AstCtx) -> bool {
    base_type_rel(a, t, cx) || (type_call(a) matches Some(c) && call_name(c) == "option"@ && call_args(c).len() == 1 && (one(
        t,
    ) matches Some((tk, tv)) && tk == "option"@ && base_type_rel(call_args(c)[0], tv, cx)))
}

/// インスタンスをたどる書き方 `s.プロセス.all? { |w, i| 本体 }`（`any?`、`count` も同じ）は、IRの式 `e` を表す。
/// 本体を、`w` が `k` 番目のインスタンスを、`i` が番号 `k` を指す文脈で読んだ式を、インスタンスの数だけ並べる。
///
/// - `all?`：`{"all": [本体0, 本体1, ...]}`、`any?`：`{"any": [...]}`
/// - `count`：`ite(本体k, 1, 0)` を左から足した `add`（インスタンスが1つなら `ite` だけ）
///
/// ブロックの引数の名前は、状態を指す引数とも外側の引数とも重ならない（[`fresh`]）。
pub open spec fn iter_rel(b: Json, e: Json, cx: AstCtx) -> bool
    decreases b, 2nat,
    via iter_rel_dec
{
    &&& get(b, "safe_navigation"@) == Some(Json::Bool(false))
    &&& get(b, "name"@) is Some
    &&& str_of(at(b, "name"@)) is Some
    &&& get(b, "arguments"@) is Some
    &&& arr(at(b, "arguments"@)) matches Some(args) && args.len() == 0
    &&& get(b, "receiver"@) is Some
    &&& get(b, "block"@) is Some
    &&& process_of(at(b, "receiver"@), cx) matches Some((pn, n)) && (iter_block(at(b, "block"@)) matches Some((w, num, body))
        && fresh(cx, w) && (num matches Some(i) ==> fresh(cx, i) && i != w) && (iter_terms(call_name(b), e, n) matches Some(
        ts,
    ) && ts.len() == n && forall|j: int|
        0 <= j < n ==> (#[trigger] term_body(call_name(b), ts[j]) matches Some(c) && ast_rel(
            body,
            c,
            iter_cx(cx, w, num, pn, j as nat),
        ))))
}

/// 受け手 `r` と引数を持つ呼び出しは、IRの式 `e` を表す。
///
/// - `r 演算子 a`：[`binary_key`] のキーで `{キー: [r, a]}`
/// - `r.include?(a)`：`{"contains": [r, a]}`
/// - `!r`、`r.some?`、`r.none?`、`r.empty?`：[`unary_key`] のキーで `{キー: [r]}`
/// - `-r`：`{"sub": [{"int": 0}, r]}`
/// - `r[a]`：Map の `{"get": [r, a]}`、List の `{"at": [r, a]}`、Record の `{"field": {"of": r, "name": a}}`（`a` は
///   シンボル）、Tuple の `{"nth": {"of": r, "index": a}}`（`a` は整数）のどれか。受け手の型と合わない選び方は、
///   中核の型付けが拒否する
pub open spec fn method_rel(b: Json, name: Seq<char>, args: Seq<Json>, e: Json, cx: AstCtx) -> bool
    decreases b, 2nat,
{
    match binary_key(name) {
        Some(key) => args.len() == 1 && bin_rel(b, ir_op(e, key), cx),
        None => if name == "include?"@ {
            args.len() == 1 && bin_rel(b, ir_op(e, "contains"@), cx)
        } else if name == "delete"@ {
            // Set なら remove、Map なら delete。型は制約しない（`[]` と同じ）
            args.len() == 1 && (bin_rel(b, ir_op(e, "remove"@), cx) || bin_rel(b, ir_op(e, "delete"@), cx))
        } else if method_key(name) is Some {
            let (key, n) = method_key(name)->Some_0;
            args.len() == n && nary_rel(b, ir_op(e, key), n, cx)
        } else if name == "[]"@ {
            args.len() == 1 && (bin_rel(b, ir_op(e, "get"@), cx) || bin_rel(b, ir_op(e, "at"@), cx) || (one(e) matches Some(
                (k, o),
            ) && get(o, "of"@) is Some && receiver_rel(b, at(o, "of"@), cx) && ((k == "field"@ && field_ok(o, args[0])) || (k
                == "nth"@ && nth_ok(o, args[0])))))
        } else if name == "-@"@ {
            // 単項のマイナスは、0 からの引き算
            args.len() == 0 && (ir_op(e, "sub"@) matches Some(ys) && ys.len() == 2 && one(ys[0]) == Some(
                ("int"@, Json::Int(0)),
            ) && receiver_rel(b, ys[1], cx))
        } else {
            unary_key(name) matches Some(key) && args.len() == 0 && (ir_op(e, key) matches Some(ys) && ys.len() == 1
                && receiver_rel(b, ys[0], cx))
        },
    }
}

/// 受け手と1つの引数が、IRのオペランドの配列 `es`（2つ）を表す。
pub open spec fn bin_rel(b: Json, es: Option<Seq<Json>>, cx: AstCtx) -> bool
    decreases b, 1nat,
    via bin_rel_dec
{
    es matches Some(ys) && ys.len() == 2 && receiver_rel(b, ys[0], cx) && get(b, "arguments"@) is Some && args_rel(
        at(b, "arguments"@),
        ys.skip(1),
        cx,
    )
}

/// 受け手と `n` 個の引数が、IRのオペランドの配列 `es`（`n + 1` 個）を表す。
pub open spec fn nary_rel(b: Json, es: Option<Seq<Json>>, n: nat, cx: AstCtx) -> bool
    decreases b, 1nat,
    via nary_rel_dec
{
    es matches Some(ys) && ys.len() == n + 1 && receiver_rel(b, ys[0], cx) && get(b, "arguments"@) is Some
        && args_rel(at(b, "arguments"@), ys.skip(1), cx)
}

/// 呼び出しの受け手が、IRの式 `e` を表す。
pub open spec fn receiver_rel(b: Json, e: Json, cx: AstCtx) -> bool
    decreases b, 0nat,
    via receiver_rel_dec
{
    get(b, "receiver"@) is Some && ast_rel(at(b, "receiver"@), e, cx)
}

/// 式の配列 `j` の各要素が、IRの式の列 `es` を表す。
pub open spec fn args_rel(j: Json, es: Seq<Json>, cx: AstCtx) -> bool
    decreases j, 0nat,
    via args_rel_dec
{
    arr(j) matches Some(xs) && xs.len() == es.len() && forall|i: int| 0 <= i < xs.len() ==> ast_rel(#[trigger] xs[i], es[i], cx)
}

#[via_fn]
proof fn fn_call_rel_dec(b: Json, name: Seq<char>, e: Json, cx: AstCtx) {
    lemma_get_dec(b);
}

#[via_fn]
proof fn ast_rel_dec(a: Json, e: Json, cx: AstCtx) {
    lemma_one_dec(a);
}

#[via_fn]
proof fn node_rel_dec(k: Seq<char>, b: Json, e: Json, cx: AstCtx) {
    lemma_arr_dec(b);
}

#[via_fn]
proof fn record_rel_dec(b: Json, e: Json, cx: AstCtx) {
    lemma_arr_dec(b);
}

#[via_fn]
proof fn assoc_rel_dec(p: Json, f: Json, cx: AstCtx) {
    lemma_arr_dec(p);
}

#[via_fn]
proof fn map_rel_dec(b: Json, e: Json, cx: AstCtx) {
    lemma_arr_dec(b);
}

#[via_fn]
proof fn entry_rel_dec(p: Json, y: Json, cx: AstCtx) {
    lemma_arr_dec(p);
}

#[via_fn]
proof fn pair_rel_dec(b: Json, es: Option<Seq<Json>>, cx: AstCtx) {
    lemma_arr_dec(b);
}

#[via_fn]
proof fn call_rel_dec(b: Json, e: Json, cx: AstCtx) {
    lemma_get_dec(b);
}

#[via_fn]
proof fn iter_rel_dec(b: Json, e: Json, cx: AstCtx) {
    lemma_iter_body_dec(b);
}

#[via_fn]
proof fn quant_rel_dec(b: Json, e: Json, cx: AstCtx) {
    lemma_iter_body_dec(b);
    lemma_get_dec(b);
    if get(b, "arguments"@) is Some {
        lemma_arr_dec(at(b, "arguments"@));
    }
}

pub proof fn lemma_iter_body_dec(b: Json)
    ensures
        get(b, "block"@) is Some ==> (iter_block(at(b, "block"@)) matches Some((_, _, body)) ==> decreases_to!(b => body)),
{
    lemma_get_dec(b);
    if get(b, "block"@) is Some {
        let blk = at(b, "block"@);
        lemma_one_dec(blk);
        if let Some((_, bb)) = one(blk) {
            lemma_get_dec(bb);
            if get(bb, "body"@) is Some {
                lemma_arr_dec(at(bb, "body"@));
            }
        }
    }
}

#[via_fn]
proof fn bin_rel_dec(b: Json, es: Option<Seq<Json>>, cx: AstCtx) {
    lemma_get_dec(b);
}

#[via_fn]
proof fn nary_rel_dec(b: Json, es: Option<Seq<Json>>, n: nat, cx: AstCtx) {
    lemma_get_dec(b);
}

#[via_fn]
proof fn receiver_rel_dec(b: Json, e: Json, cx: AstCtx) {
    lemma_get_dec(b);
}

#[via_fn]
proof fn args_rel_dec(j: Json, es: Seq<Json>, cx: AstCtx) {
    lemma_arr_dec(j);
}

// ---- 宣言 ----

/// オブジェクトの `name` の文字列。なければ空の列。
pub open spec fn name_of(j: Json) -> Seq<char> {
    match get(j, "name"@) {
        Some(Json::Str(s)) => s@,
        _ => Seq::empty(),
    }
}

/// IRのJSON `ir` の、定義の列 `k`（`states`、`constants`、`invariants`）の名前の列。
pub open spec fn names_in(ir: Json, k: Seq<char>) -> Seq<Seq<char>> {
    match opt_arr(ir, k) {
        Some(xs) => xs.map_values(|x: Json| name_of(x)),
        None => Seq::empty(),
    }
}

/// 宣言の記録の、移行の段階の列 `"phases": [{"name": 移行, "variants": [段階, ...]}, ...]`。なければ空。
pub open spec fn phases_of(d: Json) -> Seq<Json> {
    match opt_arr(d, "phases"@) {
        Some(xs) => xs,
        None => Seq::empty(),
    }
}

/// 移行 `m` の段階の状態変数の名前 `m.phase`。
pub open spec fn phase_name(m: Seq<char>) -> Seq<char> {
    m + ".phase"@
}

/// IRの列挙型 `name` の値の列。
pub open spec fn enum_variants(ir: Json, name: Seq<char>) -> Option<Seq<Seq<char>>> {
    match (index_of(names_in(ir, "enums"@), name), opt_arr(ir, "enums"@)) {
        (Some(i), Some(es)) => if i < es.len() {
            match get(es[i], "variants"@) {
                Some(v) => str_list(v),
                None => None,
            }
        } else {
            None
        },
        _ => None,
    }
}

/// IRの状態変数 `name` の型が列挙型なら、その名前。
pub open spec fn state_enum(ir: Json, name: Seq<char>) -> Option<Seq<char>> {
    match (index_of(names_in(ir, "states"@), name), opt_arr(ir, "states"@)) {
        (Some(i), Some(xs)) => if i < xs.len() {
            match get(xs[i], "type"@) {
                Some(t) => match one(t) {
                    Some((k, x)) => if k == "enum"@ {
                        str_of(x)
                    } else {
                        None
                    },
                    None => None,
                },
                None => None,
            }
        } else {
            None
        },
        _ => None,
    }
}

/// 記録の段階の列 `p` は、IRの状態変数 `移行.phase` の型の列挙型の値の列（宣言した段階の順）と一致する。
pub open spec fn phase_ok(p: Json, ir: Json) -> bool {
    get(p, "variants"@) matches Some(v) && (str_list(v) matches Some(vs) && (state_enum(ir, phase_name(name_of(p)))
        matches Some(t) && enum_variants(ir, t) == Some(vs)))
}

/// 記録のどの段階の列も、IRと一致する（[`phase_ok`]）。
pub open spec fn phases_ok(d: Json, ir: Json) -> bool {
    forall|i: int| 0 <= i < phases_of(d).len() ==> phase_ok(#[trigger] phases_of(d)[i], ir)
}

/// 宣言の記録の、構築時の値の列 `"values": [{"name", "value"}, ...]`。なければ空。
pub open spec fn values_of(d: Json) -> Seq<Json> {
    match opt_arr(d, "values"@) {
        Some(xs) => xs,
        None => Seq::empty(),
    }
}

/// ブロック `{"block": {"parameters": [p], "body": [式]}}` は、IRの式 `e` を表す。引数 `p` が状態を指す。
pub open spec fn block_rel(
    a: Json,
    e: Json,
    states: Seq<Seq<char>>,
    consts: Seq<Seq<char>>,
    procs: Seq<Seq<char>>,
    counts: Seq<nat>,
    vnames: Seq<Seq<char>>,
    vals: Seq<Json>,
    phases: Seq<Json>,
) -> bool {
    one(a) matches Some((k, b)) && k == "block"@ && get(b, "parameters"@) is Some && get(b, "body"@) is Some && (arr(
        at(b, "parameters"@),
    ) matches Some(ps) && ps.len() == 1 && (str_of(ps[0]) matches Some(p) && arr(at(b, "body"@)) matches Some(xs)
        && xs.len() == 1 && ast_rel(
        xs[0],
        e,
        AstCtx {
            param: p,
            states,
            consts,
            procs,
            counts,
            binds: Seq::empty(),
            params: Seq::empty(),
            locals: Seq::empty(),
            choices: Seq::empty(),
            post: Seq::empty(),
            vnames,
            vals,
            phases,
            pname: Seq::empty(),
            pid: 0,
            pparam: Seq::empty(),
            plocals: Seq::empty(),
        },
    )))
}

/// 宣言の記録の列 `{"declarations": [...], "instances": [...]}` の、プロセスの記録 `{"name", "count"}`。
pub open spec fn instances(records: Json) -> Seq<Json> {
    match opt_arr(records, "instances"@) {
        Some(xs) => xs,
        None => Seq::empty(),
    }
}

/// プロセスの記録のインスタンスの数。読めなければ0。
pub open spec fn count_of(j: Json) -> nat {
    match get(j, "count"@) {
        Some(x) => match nat_of(x) {
            Some(n) => n,
            None => 0,
        },
        None => 0,
    }
}

pub open spec fn proc_names(records: Json) -> Seq<Seq<char>> {
    instances(records).map_values(|x: Json| name_of(x))
}

pub open spec fn proc_counts(records: Json) -> Seq<nat> {
    instances(records).map_values(|x: Json| count_of(x))
}

/// 式 `e` から、2要素の `all` の1つ目を `n` 回たどった式。
/// 有界応答性の展開は、初期条件 `c` を `{"all": [c, モニタの初期条件]}` で包む（`lib/fmspec/response.rb`）。
pub open spec fn conj_left(e: Json, n: nat) -> Option<Json>
    decreases n,
{
    if n == 0 {
        Some(e)
    } else {
        match ir_op(e, "all"@) {
            Some(ys) => if ys.len() == 2 {
                conj_left(ys[0], (n - 1) as nat)
            } else {
                None
            },
            None => None,
        }
    }
}

/// 初期条件の記録の `"wrapped"`（初期条件を包んだ有界応答性のモニタの数）。なければ0。
pub open spec fn wrapped_of(d: Json) -> Option<nat> {
    match get(d, "wrapped"@) {
        Some(w) => nat_of(w),
        None => Some(0),
    }
}

/// 有界応答性のモニタの初期条件 `{"eq": [{"var": k}, {"ite": [応答, 値, {"ite": [トリガー, 値, 値]}]}]}` の、
/// 応答とトリガーの式（`lib/fmspec/response.rb`）。`k` は状態変数 `名前.elapsed` の番号。
pub open spec fn monitor_parts(c: Json, name: Seq<char>, states: Seq<Seq<char>>) -> Option<(Json, Json)> {
    match (ir_op(c, "eq"@), index_of(states, name + ".elapsed"@)) {
        (Some(ys), Some(k)) => if ys.len() == 2 && index_ref(ys[0], "var"@) == Some(k as nat) {
            match ir_op(ys[1], "ite"@) {
                Some(xs) => if xs.len() == 3 {
                    match ir_op(xs[2], "ite"@) {
                        Some(zs) => if zs.len() == 3 {
                            Some((xs[0], zs[0]))
                        } else {
                            None
                        },
                        None => None,
                    }
                } else {
                    None
                },
                None => None,
            }
        } else {
            None
        },
        _ => None,
    }
}

/// 有界応答性の記録 `{"kind": "trigger" か "response", "name", "depth": n, "leaf": 真偽値}` の、モニタの初期条件。
/// 展開は、モニタの初期条件 `c` を、それまでの初期条件 `p` と `{"all": [p, c]}` にまとめる（`p` がなければ `c` だけ）。
/// IRの初期条件から2要素の `all` の1つ目を `n` 回たどった式が、`leaf` なら `c` で、でなければ `{"all": [p, c]}` である。
pub open spec fn monitor_init(d: Json, ir: Json) -> Option<Json> {
    if absent(ir, "initial_constraint"@) {
        None
    } else {
        match (get(d, "depth"@), get(d, "leaf"@)) {
            (Some(nj), Some(Json::Bool(leaf))) => match nat_of(nj) {
                Some(n) => match conj_left(at(ir, "initial_constraint"@), n) {
                    Some(x) => if leaf {
                        Some(x)
                    } else {
                        match ir_op(x, "all"@) {
                            Some(ys) => if ys.len() == 2 {
                                Some(ys[1])
                            } else {
                                None
                            },
                            None => None,
                        }
                    },
                    None => None,
                },
                None => None,
            },
            _ => None,
        }
    }
}

/// 有界応答性の記録が指す、トリガー（`trigger` なら）か応答の式。
pub open spec fn monitor_target(d: Json, ir: Json, trigger: bool) -> Option<Json> {
    match monitor_init(d, ir) {
        Some(c) => match monitor_parts(c, name_of(d), names_in(ir, "states"@)) {
            Some((r, t)) => if trigger {
                Some(t)
            } else {
                Some(r)
            },
            None => None,
        },
        None => None,
    }
}

/// 宣言の記録が指すIRの式。
///
/// - `{"kind": "invariant", "name"}`：IRの同じ名前の不変条件（最初に見つかったもの）の式
/// - `{"kind": "terminal"}`：IRの終端条件の式
/// - `{"kind": "initial", "wrapped": n}`：IRの初期条件から、2要素の `all` の1つ目を `n` 回たどった式（[`conj_left`]）
/// - `{"kind": "holds", "name"}`：IRの同じ名前の不変条件の式 `{"implies": [段階の条件, 式]}` の、2つ目の式
///   （移行の `holds`。段階の条件は、展開が作る）
/// - `{"kind": "reachable", "name"}`：IRの同じ名前の不変条件の式 `{"not": [式]}` の、中の式
///   （到達できることの検査 `reachable`。不変条件にしたときの否定は、展開が作る）
/// - `{"kind": "trigger"}` と `{"kind": "response"}`：有界応答性のモニタの初期条件の、トリガーと応答の式（[`monitor_target`]）
pub open spec fn decl_target(d: Json, ir: Json) -> Option<Json> {
    match get(d, "kind"@) {
        Some(x) => if str_of(x) == Some("invariant"@) {
            match (index_of(names_in(ir, "invariants"@), name_of(d)), opt_arr(ir, "invariants"@)) {
                (Some(i), Some(is)) => get(is[i], "expr"@),
                _ => None,
            }
        } else if str_of(x) == Some("holds"@) {
            match (index_of(names_in(ir, "invariants"@), name_of(d)), opt_arr(ir, "invariants"@)) {
                (Some(i), Some(is)) => match get(is[i], "expr"@) {
                    Some(e) => match ir_op(e, "implies"@) {
                        Some(ys) => if ys.len() == 2 {
                            Some(ys[1])
                        } else {
                            None
                        },
                        None => None,
                    },
                    None => None,
                },
                _ => None,
            }
        } else if str_of(x) == Some("reachable"@) {
            match (index_of(names_in(ir, "invariants"@), name_of(d)), opt_arr(ir, "invariants"@)) {
                (Some(i), Some(is)) => match get(is[i], "expr"@) {
                    Some(e) => match ir_op(e, "not"@) {
                        Some(ys) => if ys.len() == 1 {
                            Some(ys[0])
                        } else {
                            None
                        },
                        None => None,
                    },
                    None => None,
                },
                _ => None,
            }
        } else if str_of(x) == Some("terminal"@) && !absent(ir, "terminal"@) {
            Some(at(ir, "terminal"@))
        } else if str_of(x) == Some("initial"@) && !absent(ir, "initial_constraint"@) {
            match wrapped_of(d) {
                Some(n) => conj_left(at(ir, "initial_constraint"@), n),
                None => None,
            }
        } else if str_of(x) == Some("trigger"@) {
            monitor_target(d, ir, true)
        } else if str_of(x) == Some("response"@) {
            monitor_target(d, ir, false)
        } else {
            None
        },
        None => None,
    }
}

/// 文字列の配列なら、その文字列の列。
pub open spec fn str_list(j: Json) -> Option<Seq<Seq<char>>> {
    match arr(j) {
        Some(xs) => if forall|i: int| 0 <= i < xs.len() ==> #[trigger] str_of(xs[i]) is Some {
            Some(xs.map_values(|x: Json| str_of(x)->Some_0))
        } else {
            None
        },
        None => None,
    }
}

/// IRの、名前 `name` の操作（最初に見つかったもの）。
pub open spec fn action_of(ir: Json, name: Seq<char>) -> Option<Json> {
    match (index_of(names_in(ir, "actions"@), name), opt_arr(ir, "actions"@)) {
        (Some(i), Some(xs)) => Some(xs[i]),
        _ => None,
    }
}

/// 引数を取らないブロック `{"block": {"parameters": [], "body": [式]}}` は、IRの式 `e` を表す。
pub open spec fn gblock_rel(a: Json, e: Json, cx: AstCtx) -> bool {
    one(a) matches Some((k, b)) && k == "block"@ && get(b, "parameters"@) is Some && get(b, "body"@) is Some && arr(
        at(b, "parameters"@),
    ) == Some(Seq::<Json>::empty()) && (arr(at(b, "body"@)) matches Some(xs) && xs.len() == 1 && ast_rel(xs[0], e, cx))
}

/// 記録の `"process": {"name", "instance", "parameter", "locals"}`（プロセスのステップの式ブロック）の、
/// プロセスの名前、インスタンスの番号、プロセスのブロックの引数の名前、ローカル変数の名前。なければ空と0。
/// IRの操作の名前が `プロセス[番号].` で始まらなければ（記録の番号がIRの操作のインスタンスでなければ）`None`。
pub open spec fn proc_scope(d: Json, act: Json) -> Option<(Seq<char>, nat, Seq<char>, Seq<Seq<char>>)> {
    if absent(d, "process"@) {
        Some((Seq::empty(), 0, Seq::empty(), Seq::empty()))
    } else {
        let pj = at(d, "process"@);
        match (get(pj, "name"@), get(pj, "instance"@), get(pj, "parameter"@), get(pj, "locals"@)) {
            (Some(nj), Some(ij), Some(qj), Some(lj)) => match (str_of(nj), nat_of(ij), str_of(qj), str_list(lj)) {
                (Some(pn), Some(pid), Some(pp), Some(pl)) => {
                    let pre = inst_name(pn, pid, Seq::empty());
                    if pn.len() > 0 && name_of(act).len() >= pre.len() && name_of(act).take(pre.len() as int) == pre {
                        Some((pn, pid, pp, pl))
                    } else {
                        None
                    }
                },
                _ => None,
            },
            _ => None,
        }
    }
}

/// 操作の guard のうち、式ブロックが対応する部分。プロセスのステップの guard は `{"all": [pc の条件, guard]}` なので、
/// その2つ目（pc の条件は、展開が作る）。
pub open spec fn user_guard(d: Json, act: Json) -> Option<Json> {
    if absent(d, "process"@) && absent(d, "prefix"@) {
        Some(at(act, "guard"@))
    } else {
        match (guard_prefix(d), ir_op(at(act, "guard"@), "all"@)) {
            (Some(k), Some(ys)) => if ys.len() == k + 1 {
                Some(ys[k as int])
            } else {
                None
            },
            _ => None,
        }
    }
}

/// 展開が guard を作る操作の式ブロックの記録で、guard の `all` のうち、展開が作る前の要素の数。
/// プロセスのステップは pc の条件の1つで、記録に書かない。クラッシュの遷移（`on_crash`）と移行の段階へ進む操作
/// （`advance`）の記録は `"prefix": 数` を持ち、クラッシュの位置の条件（と回数の上限）か、段階の条件の数を書く。
pub open spec fn guard_prefix(d: Json) -> Option<nat> {
    match get(d, "prefix"@) {
        Some(c) => nat_of(c),
        None => Some(1),
    }
}

/// 操作の式の記録（guard、更新式、出力）の文脈。記録の `"scope": {"parameters", "choices"}` の
/// `parameters` は操作のブロックの引数の名前（状態と公開引数）、`choices` は内部選択を代入した局所変数の名前。
pub open spec fn action_cx(d: Json, act: Json, states: Seq<Seq<char>>, consts: Seq<Seq<char>>, procs: Seq<Seq<char>>, counts: Seq<nat>) -> Option<AstCtx> {
    match get(d, "scope"@) {
        Some(sc) => match (get(sc, "parameters"@), get(sc, "choices"@)) {
            (Some(pj), Some(cj)) => match (str_list(pj), str_list(cj)) {
                (Some(ps), Some(ls)) => if ps.len() >= 1 && proc_scope(d, act) is Some {
                    let (pn, pid, pp, pl) = proc_scope(d, act)->Some_0;
                    Some(
                        AstCtx {
                            param: ps[0],
                            states,
                            consts,
                            procs,
                            counts,
                            binds: Seq::empty(),
                            params: ps.drop_first(),
                            locals: ls,
                            choices: names_in(act, "choices"@),
                            post: Seq::empty(),
                            vnames: names_in(d, "values"@),
                            vals: values_of(d),
                            phases: phases_of(d),
                            pname: pn,
                            pid,
                            pparam: pp,
                            plocals: pl,
                        },
                    )
                } else {
                    None
                },
                _ => None,
            },
            _ => None,
        },
        None => None,
    }
}

/// 操作の guard の記録 `{"kind": "guard", "name", "blocks", "scope"}` のブロックの列は、IRの操作 `act` の guard に対応する。
/// ブロックが1つなら guard そのもの、2つ以上なら guard は `{"all": [...]}` で、各ブロックが同じ位置の式に対応する。
pub open spec fn guard_act_rel(
    d: Json,
    act: Json,
    states: Seq<Seq<char>>,
    consts: Seq<Seq<char>>,
    procs: Seq<Seq<char>>,
    counts: Seq<nat>,
) -> bool {
    get(act, "guard"@) is Some && get(d, "blocks"@) is Some && (action_cx(d, act, states, consts, procs, counts) matches Some(
        cx,
    ) && user_guard(d, act) matches Some(g) && arr(at(d, "blocks"@)) matches Some(bs) && bs.len() >= 1 && if bs.len() == 1 {
        gblock_rel(bs[0], g, cx)
    } else {
        ir_op(g, "all"@) matches Some(ys) && ys.len() == bs.len() && forall|i: int|
            0 <= i < bs.len() ==> gblock_rel(#[trigger] bs[i], ys[i], cx)
    })
}

/// 受理と拒否の枝 `a`（書かれていなければ `None`）は、IRの式 `e` を表す。
/// 書かれていない枝は、`keep`（更新先の状態変数の番号）があれば、その状態変数をそのまま残す `{"var": keep}`。
pub open spec fn arm_rel(a: Option<Json>, e: Json, cx: AstCtx, keep: Option<nat>) -> bool {
    match a {
        Some(x) => gblock_rel(x, e, cx),
        None => keep matches Some(t) && index_ref(e, "var"@) == Some(t),
    }
}

/// 更新式と出力の記録の値 `v` は、IRの式 `e` を表す。
///
/// - `{"block": ...}`：引数を取らないブロックが `e` を表す
/// - `{"branch": {"condition", "accept", "reject"}}`：`e` は `{"ite": [c, a, r]}` で、受理条件のブロックが `c` を、
///   受理と拒否の枝が `a` と `r` を表す（[`arm_rel`]）
pub open spec fn value_rel(v: Json, e: Json, cx: AstCtx, keep: Option<nat>) -> bool {
    match one(v) {
        Some((k, b)) => if k == "block"@ {
            gblock_rel(v, e, cx)
        } else if k == "branch"@ {
            get(b, "condition"@) is Some && (ir_op(e, "ite"@) matches Some(ys) && ys.len() == 3 && gblock_rel(
                at(b, "condition"@),
                ys[0],
                cx,
            ) && arm_rel(get(b, "accept"@), ys[1], cx, keep) && arm_rel(get(b, "reject"@), ys[2], cx, keep))
        } else {
            false
        },
        None => false,
    }
}

/// 更新式の記録 `{"kind": "update", "name", "target", "scope", "value"}` は、IRの操作 `act` の、状態変数 `target` への
/// 更新に対応する。IRの更新は、更新先の状態変数の番号 `target` と式 `expr` の組で、同じ番号への更新は1つしかない
/// （IRの検査が確かめる）ので、番号の合う更新があることを言えば足りる。
pub open spec fn update_rel(
    d: Json,
    act: Json,
    states: Seq<Seq<char>>,
    consts: Seq<Seq<char>>,
    procs: Seq<Seq<char>>,
    counts: Seq<nat>,
) -> bool {
    get(d, "value"@) is Some && (action_cx(d, act, states, consts, procs, counts) matches Some(cx) && get(
        d,
        "target"@,
    ) matches Some(tj) && str_of(tj) matches Some(t) && index_of(states, t) matches Some(i) && opt_arr(
        act,
        "updates"@,
    ) matches Some(us) && exists|k: int|
        0 <= k < us.len() && get(#[trigger] us[k], "target"@) is Some && nat_of(at(us[k], "target"@)) == Some(
            i as nat,
        ) && get(us[k], "expr"@) is Some && value_rel(at(d, "value"@), at(us[k], "expr"@), cx, Some(i as nat)))
}

/// 出力の記録 `{"kind": "output", "name", "scope", "value"}` は、IRの操作 `act` の出力の式に対応する。
pub open spec fn output_rel(
    d: Json,
    act: Json,
    states: Seq<Seq<char>>,
    consts: Seq<Seq<char>>,
    procs: Seq<Seq<char>>,
    counts: Seq<nat>,
) -> bool {
    get(d, "value"@) is Some && (action_cx(d, act, states, consts, procs, counts) matches Some(cx) && get(
        act,
        "output"@,
    ) matches Some(o) && get(o, "expr"@) matches Some(e) && value_rel(at(d, "value"@), e, cx, None))
}

/// goto の列 `gs`（各要素は `{"target": 行き先, "block": 条件}`）は、プログラムカウンタの更新の式 `e` の、
/// 書いた順の条件の連なりを表す。`e` は `{"ite": [c, l, r]}` で、先頭の条件のブロックが `c` を表し、`l` は行き先の
/// ラベルで、`r` は残りの列を表す。列の後の式（次のステップか、条件のない goto の行き先）は、展開が作る部分で、
/// 確かめない。
pub open spec fn goto_chain(gs: Seq<Json>, e: Json, cx: AstCtx) -> bool
    decreases gs.len(),
{
    if gs.len() == 0 {
        true
    } else {
        match (ir_op(e, "ite"@), get(gs[0], "block"@), get(gs[0], "target"@)) {
            (Some(ys), Some(b), Some(tj)) => ys.len() == 3 && (str_of(tj) matches Some(t) && gblock_rel(b, ys[0], cx)
                && enum_variant(ys[1]) == Some(t)) && goto_chain(gs.drop_first(), ys[2], cx),
            _ => false,
        }
    }
}

/// goto の記録 `{"kind": "goto", "name", "scope", "process", "gotos"}` は、IRの操作 `act` の、プロセスの
/// インスタンスのプログラムカウンタ（状態変数 `プロセス[番号].pc`）の更新に対応する（[`goto_chain`]）。
pub open spec fn goto_rel(
    d: Json,
    act: Json,
    states: Seq<Seq<char>>,
    consts: Seq<Seq<char>>,
    procs: Seq<Seq<char>>,
    counts: Seq<nat>,
) -> bool {
    get(d, "gotos"@) is Some && match (action_cx(d, act, states, consts, procs, counts), arr(at(d, "gotos"@))) {
        (Some(cx), Some(gs)) => cx.pname.len() > 0 && match (
            index_of(states, inst_name(cx.pname, cx.pid, "pc"@)),
            opt_arr(act, "updates"@),
        ) {
            (Some(i), Some(us)) => exists|k: int|
                0 <= k < us.len() && get(#[trigger] us[k], "target"@) is Some && nat_of(at(us[k], "target"@)) == Some(
                    i as nat,
                ) && get(us[k], "expr"@) is Some && goto_chain(gs, at(us[k], "expr"@), cx),
            _ => false,
        },
        _ => false,
    }
}

/// 操作の式の記録は、IRの操作 `act` に対応する。
/// 動的ドメインのブロックの文脈。1つ目の引数は状態を指し、残りの引数は、前の公開引数の参照 `{"param": 番号}` を表す。
pub open spec fn domain_cx(
    d: Json,
    ps: Seq<Seq<char>>,
    states: Seq<Seq<char>>,
    consts: Seq<Seq<char>>,
    procs: Seq<Seq<char>>,
    counts: Seq<nat>,
) -> AstCtx {
    AstCtx {
        param: ps[0],
        states,
        consts,
        procs,
        counts,
        binds: Seq::empty(),
        params: ps.drop_first(),
        locals: Seq::empty(),
        choices: Seq::empty(),
        post: Seq::empty(),
        vnames: names_in(d, "values"@),
        vals: values_of(d),
        phases: phases_of(d),
        pname: Seq::empty(),
        pid: 0,
        pparam: Seq::empty(),
        plocals: Seq::empty(),
    }
}

/// 動的ドメインの記録 `{"kind": "domain", "name", "index": i, "block"}` は、IRの操作の `i` 番目の公開引数の
/// ドメインの式 `"in"` に対応する。ブロックは `|状態, 前の公開引数...|` を受け取り（引数は `i + 1` 個まで）、
/// 本体の式1つが、そのドメインの式を表す。
pub open spec fn domain_rel(
    d: Json,
    act: Json,
    states: Seq<Seq<char>>,
    consts: Seq<Seq<char>>,
    procs: Seq<Seq<char>>,
    counts: Seq<nat>,
) -> bool {
    match (get(d, "index"@), get(d, "block"@), get(act, "params"@)) {
        (Some(ij), Some(blk), Some(pj)) => match (nat_of(ij), arr(pj), one(blk)) {
            (Some(i), Some(params), Some((k, b))) => {
                &&& i < params.len()
                &&& get(params[i as int], "in"@) is Some
                &&& k == "block"@
                &&& get(b, "parameters"@) is Some
                &&& get(b, "body"@) is Some
                &&& match (str_list(at(b, "parameters"@)), arr(at(b, "body"@))) {
                    (Some(ps), Some(xs)) => {
                        &&& 1 <= ps.len() <= i + 1
                        &&& xs.len() == 1
                        &&& ast_rel(
                            xs[0],
                            at(params[i as int], "in"@),
                            domain_cx(d, ps, states, consts, procs, counts),
                        )
                    },
                    _ => false,
                }
            },
            _ => false,
        },
        _ => false,
    }
}

/// 内部選択のドメインの記録 `{"kind": "choice", "name", "scope", "index": j, "block"}` は、IRの操作の `j` 番目の
/// 内部選択のドメインの式 `"in"` に対応する。ブロックは引数を取らず、guard と同じ外側の名前を参照する（[`action_cx`]）。
pub open spec fn choice_rel(
    d: Json,
    act: Json,
    states: Seq<Seq<char>>,
    consts: Seq<Seq<char>>,
    procs: Seq<Seq<char>>,
    counts: Seq<nat>,
) -> bool {
    match (get(d, "index"@), get(d, "block"@), get(act, "choices"@)) {
        (Some(ij), Some(blk), Some(cj)) => match (nat_of(ij), arr(cj), action_cx(d, act, states, consts, procs, counts)) {
            (Some(j), Some(choices), Some(cx)) => {
                &&& j < choices.len()
                &&& get(choices[j as int], "in"@) is Some
                &&& gblock_rel(blk, at(choices[j as int], "in"@), cx)
            },
            _ => false,
        },
        _ => false,
    }
}

pub open spec fn act_rel(
    k: Seq<char>,
    d: Json,
    act: Json,
    states: Seq<Seq<char>>,
    consts: Seq<Seq<char>>,
    procs: Seq<Seq<char>>,
    counts: Seq<nat>,
) -> bool {
    if k == "guard"@ {
        guard_act_rel(d, act, states, consts, procs, counts)
    } else if k == "update"@ {
        update_rel(d, act, states, consts, procs, counts)
    } else if k == "goto"@ {
        goto_rel(d, act, states, consts, procs, counts)
    } else if k == "domain"@ {
        domain_rel(d, act, states, consts, procs, counts)
    } else if k == "choice"@ {
        choice_rel(d, act, states, consts, procs, counts)
    } else {
        k == "output"@ && output_rel(d, act, states, consts, procs, counts)
    }
}

/// 操作の式の記録の種類か。
pub open spec fn action_kind(k: Seq<char>) -> bool {
    k == "guard"@ || k == "update"@ || k == "output"@ || k == "goto"@ || k == "domain"@ || k == "choice"@
}

/// 文脈に、遷移契約のブロックの引数の名前を置く。
pub open spec fn with_post(cx: AstCtx, ps: Seq<Seq<char>>) -> AstCtx {
    AstCtx {
        param: cx.param,
        states: cx.states,
        consts: cx.consts,
        procs: cx.procs,
        counts: cx.counts,
        binds: cx.binds,
        params: cx.params,
        locals: cx.locals,
        choices: cx.choices,
        post: ps,
        vnames: cx.vnames,
        vals: cx.vals,
        phases: cx.phases,
        pname: cx.pname,
        pid: cx.pid,
        pparam: cx.pparam,
        plocals: cx.plocals,
    }
}

/// 遷移契約のブロック `{"block": {"parameters": [t] か [t, out], "body": [式]}}` は、IRの式 `e` を表す。
/// `t` は遷移後の状態を、`out` は出力を指す。どちらも、操作の外側の名前と重ならず、互いにも重ならない。
pub open spec fn cblock_rel(a: Json, e: Json, cx: AstCtx) -> bool {
    match one(a) {
        Some((k, b)) => k == "block"@ && get(b, "parameters"@) is Some && get(b, "body"@) is Some && match (
            str_list(at(b, "parameters"@)),
            arr(at(b, "body"@)),
        ) {
            (Some(ps), Some(xs)) => {
                &&& 1 <= ps.len() <= 2
                &&& fresh(cx, ps[0])
                &&& ps.len() == 2 ==> fresh(cx, ps[1]) && ps[1] != ps[0]
                &&& xs.len() == 1
                &&& ast_rel(xs[0], e, with_post(cx, ps))
            },
            _ => false,
        },
        None => false,
    }
}

/// 遷移契約の記録 `{"kind": "contract", "name", "action", "scope", "block"}` は、IRの同じ名前の遷移契約
/// （最初に見つかったもの）に対応する。IRの遷移契約が記録と同じ操作のものであり、ブロックがその式を表す。
/// 外側の名前は、その操作のもの（[`action_cx`]）。
pub open spec fn contract_rel(d: Json, ir: Json, procs: Seq<Seq<char>>, counts: Seq<nat>) -> bool {
    match (get(d, "block"@), get(d, "action"@)) {
        (Some(blk), Some(aj)) => match str_of(aj) {
            Some(an) => match (action_of(ir, an), index_of(names_in(ir, "contracts"@), name_of(d)), opt_arr(
                ir,
                "contracts"@,
            )) {
                (Some(act), Some(i), Some(cs)) => match (
                    action_cx(d, act, names_in(ir, "states"@), names_in(ir, "constants"@), procs, counts),
                    get(cs[i], "action"@),
                    get(cs[i], "expr"@),
                ) {
                    (Some(cx), Some(ca), Some(e)) => str_of(ca) == Some(an) && cblock_rel(blk, e, cx),
                    _ => false,
                },
                _ => false,
            },
            None => false,
        },
        _ => false,
    }
}

pub open spec fn kind_of(d: Json) -> Option<Seq<char>> {
    match get(d, "kind"@) {
        Some(x) => str_of(x),
        None => None,
    }
}

/// IRの、名前 `name` の関数（最初に見つかったもの）。
pub open spec fn function_of(ir: Json, name: Seq<char>) -> Option<Json> {
    match (index_of(names_in(ir, "functions"@), name), opt_arr(ir, "functions"@)) {
        (Some(i), Some(xs)) => Some(xs[i]),
        _ => None,
    }
}

/// 関数の記録の `"body"` の、関数のブロック `{"block": {"parameters": ps, "body": [式]}}` の、ただ1つの式。
/// ブロックの引数は `ps` である。本体の途中の代入は、照らす前に式に代入してある（`ast_expand.rs` の localized）。
pub open spec fn fn_body(d: Json, ps: Seq<Seq<char>>) -> Option<Json> {
    match get(d, "body"@) {
        Some(b) => match one(b) {
            Some((k, bb)) => if k == "block"@ && get(bb, "parameters"@) is Some && str_list(at(bb, "parameters"@)) == Some(ps)
                && get(bb, "body"@) is Some {
                match arr(at(bb, "body"@)) {
                    Some(xs) => if xs.len() == 1 {
                        Some(xs[0])
                    } else {
                        None
                    },
                    None => None,
                }
            } else {
                None
            },
            None => None,
        },
        None => None,
    }
}

/// 再帰的な定義の本体 `decreases(減少量) { 式 }` の、減少量の式と、式のブロック。
pub open spec fn decreases_parts(t: Json) -> Option<(Json, Json)> {
    match one(t) {
        Some((k, c)) => if k == "call"@ && get(c, "receiver"@) == Some(Json::Null) && get(c, "safe_navigation"@) == Some(
            Json::Bool(false),
        ) && get(c, "name"@) is Some && str_of(at(c, "name"@)) == Some("decreases"@) && get(c, "block"@) is Some && get(
            c,
            "arguments"@,
        ) is Some {
            match arr(at(c, "arguments"@)) {
                Some(xs) => if xs.len() == 1 {
                    Some((xs[0], at(c, "block"@)))
                } else {
                    None
                },
                None => None,
            }
        } else {
            None
        },
        None => None,
    }
}

/// 再帰的な定義の引数。量化の束縛変数と同じく、IRの同じ名前の局所変数を指す。
pub open spec fn fn_bound(p: Seq<char>) -> Bound {
    Bound { name: p, process: p, id: 0, number: false, quant: true, ir: p }
}

/// 再帰的な定義の本体を読む文脈。状態も外側の名前もなく、引数 `ps` と定数 `consts`、記録に添えた構築時の値
/// （名前 `vnames`、値 `vals`）だけを参照できる。
pub open spec fn fn_cx(ps: Seq<Seq<char>>, consts: Seq<Seq<char>>, vnames: Seq<Seq<char>>, vals: Seq<Json>) -> AstCtx {
    AstCtx {
        param: Seq::empty(),
        states: Seq::empty(),
        consts,
        procs: Seq::empty(),
        counts: Seq::empty(),
        binds: ps.map_values(|p: Seq<char>| fn_bound(p)),
        params: Seq::empty(),
        locals: Seq::empty(),
        choices: Seq::empty(),
        post: Seq::empty(),
        vnames,
        vals,
        phases: Seq::empty(),
        pname: Seq::empty(),
        pid: 0,
        pparam: Seq::empty(),
        plocals: Seq::empty(),
    }
}

/// 再帰的な定義の記録 `{"kind": "function", "name", "parameters": [引数の名前, ...], "body": 本体, "values": 構築時の値}` は、
/// IRの同じ名前の関数に対応する。引数の名前の列がIRの関数の引数の名前の列と等しく、本体が、引数をIRの同じ名前の
/// 局所変数とし、記録に添えた構築時の値 `"values"` を読む文脈（[`fn_cx`]）で、IRの関数の `decreases` と `body` を表す。
///
/// - 本体が `decreases(減少量) { 式 }` なら、減少量がIRの `decreases` を、式がIRの `body` を表す
/// - そうでなければ（減少量を省いた定義）、IRの `decreases` は整数 0 のリテラルで、本体の式がIRの `body` を表す。
///   `decreases(0) { 式 }` と書いた定義と同じIRになる。自分自身を呼べば、減少量が減らないので評価エラーになる
///
/// 引数と戻り値の型は照らさない（操作の引数の型と同じく、構築時のRubyの値から作る）。
pub open spec fn func_decl_rel(d: Json, ir: Json) -> bool {
    function_of(ir, name_of(d)) matches Some(f) && (get(d, "parameters"@) matches Some(pj) && str_list(pj) matches Some(ps)
        && names_in(f, "params"@) == ps && (fn_body(d, ps) matches Some(bd) && get(f, "decreases"@) is Some && get(
        f,
        "body"@,
    ) is Some && match decreases_parts(bd) {
        Some((m, blk)) => ast_rel(m, at(f, "decreases"@), fn_cx(ps, names_in(ir, "constants"@), names_in(d, "values"@), values_of(d))) && gblock_rel(
            blk,
            at(f, "body"@),
            fn_cx(ps, names_in(ir, "constants"@), names_in(d, "values"@), values_of(d)),
        ),
        None => one(at(f, "decreases"@)) == Some(("int"@, Json::Int(0))) && ast_rel(
            bd,
            at(f, "body"@),
            fn_cx(ps, names_in(ir, "constants"@), names_in(d, "values"@), values_of(d)),
        ),
    }))
}

/// 宣言の記録は、記録が指すIRに対応する。
///
/// - 不変条件と終端条件 `{"kind", "name", "block"}`：ブロックが、記録が指すIRの式（[`decl_target`]）に対応する
/// - 操作の guard、更新式、出力 `{"kind", "name", "scope", ...}`：IRの同じ名前の操作に対応する（[`act_rel`]）
/// - 遷移契約：[`contract_rel`]
/// - 関数 `{"kind": "function", "name", "parameters", "body": 関数のブロック, "values"}`：IRの同じ名前の関数に対応する（[`func_decl_rel`]）
///
/// プロセスのインスタンスの数は `procs` と `counts` で読む。
pub open spec fn decl_rel(d: Json, ir: Json, procs: Seq<Seq<char>>, counts: Seq<nat>) -> bool {
    phases_ok(d, ir) && if kind_of(d) matches Some(k) && action_kind(k) {
        action_of(ir, name_of(d)) matches Some(act) && act_rel(
            kind_of(d)->Some_0,
            d,
            act,
            names_in(ir, "states"@),
            names_in(ir, "constants"@),
            procs,
            counts,
        )
    } else if kind_of(d) == Some("contract"@) {
        contract_rel(d, ir, procs, counts)
    } else if kind_of(d) == Some("function"@) {
        func_decl_rel(d, ir)
    } else {
        get(d, "block"@) is Some && (decl_target(d, ir) matches Some(e) && block_rel(
            at(d, "block"@),
            e,
            names_in(ir, "states"@),
            names_in(ir, "constants"@),
            procs,
            counts,
            names_in(d, "values"@),
            values_of(d),
            phases_of(d),
        ))
    }
}

} // verus!
