# frozen_string_literal: true

# 中核（crates/fmspec-core）の Verus による検証（仕様書 §14.1、§14.3）。
#
# `rake verus` は、証明を通すだけでなく、証明が空虚でないことも検査する。
#
# - verus:trusted   信頼する項目（assume、admit、external_body など）が1つもない。
# - verus:contract  未検証コードから呼べる公開関数が、前提条件（requires）を持たない（仕様書 §3.1）。
# - verus:imports   使われない use がない。ghost コードでだけ使う #[cfg(verus_keep_ghost)] の use も調べる。
# - verus:anchors   変異と assert(false) の目印が、それぞれのファイルにちょうど1回ずつ現れる。
#                   証明を変えて目印がずれたことを、時間のかかる verus:mutants を待たずに見つける。
# - verus:mutants   検査を1つ壊した変異と、到達点に assert(false) を置いた変種が、証明に失敗する。
#
# `rake verus` と `rake verus:proof` は、変異の検査を除いて、証明とその他の検査だけを行う。
# 変異の検査は、変種ごとに crate 全体を検証し直すので、すべて回すと数時間かかる。CI では回さない。
# 証明を変えたときに手元で、変えたファイルに絞って実行する。crate のほかのモジュールから証明を使われない
# モジュールの組（VERUS_LEAF_GROUPS）の変種は、その組のモジュールだけを検証する。
#
#   VERUS_MUTANTS_FILES=cert.rs,trace.rs rake verus:mutants
#
# Verus の実行ファイルは環境変数 VERUS で指定する（なければ PATH の verus）。
# バージョンは VERUS_VERSION に固定する。更新は証明の再確認とあわせて行う。
require "open3"
require "tmpdir"
require "fileutils"

VERUS_VERSION = "0.2026.11.02.8bf68ee"
# cargoビルドで使う vstd とその依存（crates.io の版）。VERUS_VERSION のリリースのコミットと、
# この版を公開したコミットとで、これらのクレートのソースは一致する（違うのは Cargo.toml の版番号だけ）。
# VERUS_VERSION を更新するときは、対応する版を選び直し、ソースの一致を確かめる。
VERUS_CRATES_VERSION = "0.0.0-2026-11-01-0251"
VERUS_CRATES = %w[vstd verus_builtin verus_builtin_macros verus_state_machines_macros verus_syn verus_prettyplease].freeze
VERUS_CRATE = File.join(ROOT, "crates/fmspec-core")
VERUS_SOURCES = Dir[File.join(VERUS_CRATE, "src/**/*.rs")].sort
# 中核のフォルダ。下の層から順に並べる。フォルダの中のファイルは、自分より上の層を参照しない（verus:layers）。
VERUS_LAYERS = %w[kernel value slot preserve lower model ir].freeze

# src からの相対パス（変異の目印や、検査の報告に使う）。
def verus_rel(path)
  path.delete_prefix(File.join(VERUS_CRATE, "src") + "/")
end

# モジュールの宣言だけを置くファイル（lib.rs と、フォルダの mod.rs）。verus! ブロックを持たない。
def verus_module_file?(rel)
  rel == "lib.rs" || File.basename(rel) == "mod.rs"
end
# 証明の対象外の、標準トレイトの手書き実装。`verus!` の外にあり、判定の経路から呼ばれない。
VERUS_UNVERIFIED = %w[kernel/impls.rs].freeze

VERUS_TRUST = /#\[verifier::external(?:_body|_fn_specification|_type_specification)?\]|\bassume_specification\b|\bassume\(|\badmit\(\s*\)|exec_allows_no_decreases_clause|#\[verifier::truncate\]/

def verus_bin
  ENV.fetch("VERUS", "verus")
end

def verus_code(path)
  File.read(path, encoding: Encoding::UTF_8).gsub(%r{/\*.*?\*/}m, "").lines.map { |l| l.sub(%r{//.*$}, "") }.join
end

# Verus を実行し、[成功したか, 検証した数, エラーの数, 出力] を返す。エラーの数が nil なら、検証まで進んでいない。
def verus_run(dir, modules = [])
  args = modules.flat_map { |m| ["--verify-module", m] }
  out, status = Open3.capture2e(verus_bin, "--crate-type=lib", File.join(dir, "src/lib.rs"), *args)
  out.force_encoding(Encoding::UTF_8)
  m = out.match(/verification results:: (\d+) verified, (\d+) errors/)
  [status.success?, m && m[1].to_i, m && m[2].to_i, out]
end

# 変異。[ファイル, 元の文字列, 置き換え, 説明]。元の文字列はファイルにちょうど1回現れなければならない。
VERUS_MUTANTS = [
  ["value/infer.rs", "BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => Some(XType::Bool),",
   "BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => Some(XType::Int),", "比較の型を整数にする"],
  ["value/infer.rs", "                    if ts.len() >= 1 {\n                        Some(XType::Tuple(ts))", "                    if ts.len() >= 2 {\n                        Some(XType::Tuple(ts))",
   "要素が1つのTupleを拒否する"],
  ["value/infer.rs", "        TExpr::Local(i) => if *i < lt.len() {\n            Some(copy_xtype(&lt[*i]))", "        TExpr::Local(i) => if *i + 1 < lt.len() {\n            Some(copy_xtype(&lt[*i]))",
   "最も内側の局所変数を拒否する"],
  ["value/stype_exec.rs", "        (XType::Bool, XType::Bool) => true,", "        (XType::Bool, XType::Bool) => false,", "Boolの型を等しくないとする"],
  ["value/stype_exec.rs", "(SType::Int(l1, h1), SType::Int(l2, h2)) => *l1 == *l2 && *h1 == *h2,",
   "(SType::Int(l1, h1), SType::Int(l2, h2)) => *l1 == *l2,", "整数の型の上端を比べない"],
  ["value/stype_exec.rs", "        SType::Option(x) => match keys_exec(x, enums) {\n            Some(k) => Some(k + 1),",
   "        SType::Option(x) => match keys_exec(x, enums) {\n            Some(k) => Some(k),", "Optionの値の数に空を数えない"],
  ["value/stype_exec.rs", "            if names[j] == names[i] {", "            if names[j] == names[i] && j > 0 {",
   "名前の重複検査で先頭を比べない"],
  ["value/keys.rs", "p[i / d.len() as int].push(d[i % d.len() as int])", "p[i % p.len() as int].push(d[i / p.len() as int])",
   "Tupleの正規順で最初の要素を最も速く変える"],
  ["value/keys.rs", "seq![SVal::None] + domain(*x, enums).map_values(|v: SVal| SVal::Some(Box::new(v))),",
   "domain(*x, enums).map_values(|v: SVal| SVal::Some(Box::new(v))) + seq![SVal::None],", "Optionの空を最後に並べる"],
  ["value/keys.rs", "(STy::Int(lo, _), SVal::Int(x)) => x - lo,", "(STy::Int(lo, _), SVal::Int(x)) => x as int,", "整数の番号から下端を引かない"],
  ["value/encoding.rs", "        STy::Option(x) => 1 + width(*x, enums),", "        STy::Option(x) => width(*x, enums),",
   "Optionの幅に有無のスロットを数えない"],
  ["value/encoding.rs", "SVal::List(items) => seq![Value::Int(items.len() as i64)] + enc_items(", "SVal::List(items) => enc_items(",
   "Listの符号化に長さを入れない"],
  ["value/encoding.rs", "        STy::Enum(id) => id < enums.len() && enums[id as int] >= 1,",
   "        STy::Enum(id) => id < enums.len() && enums[id as int] >= 0,", "ラベルのない列挙型を整形式とする"],
  ["value/map_encoding.rs", "let tag: i64 = if present { 1 } else { 0 };",
   "let tag: i64 = if present { 0 } else { 1 };", "Mapの符号化でキーの有無を反転する"],
  ["value/val_codec.rs", "bits.set(r, 1);", "bits.set(r, 0);", "Setの要素の位置を真にしない"],
  ["value/val_codec.rs", "let v = Val::Bool(x == 1);", "let v = Val::Bool(x == 0);", "符号から真偽値を読むとき反転する"],
  ["value/val_codec.rs", "let vv = decode_at(x, enums, xs, base + 1)?;", "let vv = decode_at(x, enums, xs, base)?;",
   "Mapの値を有無のスロットから読む"],
  ["value/val_codec.rs", "out.push(items.len() as i64);", "out.push(*max as i64);", "Listの長さに上限を書く"],
  ["value/rank_code.rs", "                Some(p * k + d)", "                Some(p * k)", "符号の列の番号で末尾の成分を落とす"],
  ["value/rank_code.rs", "let Ghost(last) = unrank_at(&ts[n - 1], enums, r % k, out);",
   "let Ghost(last) = unrank_at(&ts[n - 1], enums, r / k, out);", "番号から符号の列を作るとき末尾の桁を取り違える"],
  ["slot/bindings.rs", "out = Expr::Let(Box::new(binding), Box::new(out));",
   "out = Expr::Let(Box::new(out), Box::new(binding));", "束縛より先に本体を評価する"],
  ["slot/map_lookup.rs", "let offset = base + column;", "let offset = base;", "Mapの値列でも有無フラグを読む"],
  ["slot/ranking.rs", "let base = Expr::Bin(BinOp::Mul,", "let base = Expr::Bin(BinOp::Add,",
   "複合キーの順位で基数を掛けずに足す"],
  ["slot/map_lookup.rs", "            BinOp::Lt,", "            BinOp::Ge,",
   "Mapの値を選ぶときに二分木の枝を逆にする"],
  ["slot/map_lookup.rs", "Box::new(Expr::Fail(Type::Bool, MISSING_KEY)),", "Box::new(Expr::Const(Value::Bool(true))),",
   "Mapの欠損キーで失敗しない"],
  ["kernel/eval.rs", "BinOp::Add => checked(a.checked_add(*b)),", "BinOp::Add => checked(a.checked_sub(*b)),",
   "加算を減算として実行する"],
  ["kernel/eval.rs", "BinOp::Mul => checked(a.checked_mul(*b)),", "BinOp::Mul => Ok(Value::Int(a.wrapping_mul(*b))),",
   "乗算のオーバーフローを循環させる"],
  ["kernel/eval.rs", "            Ok(false) => Ok(Value::Bool(true)),\n            Ok(true) => match to_bool(eval_in(b, c, ls, st)) {",
   "            Ok(false) => Ok(Value::Bool(false)),\n            Ok(true) => match to_bool(eval_in(b, c, ls, st)) {",
   "implies の前件が偽のときに偽を返す"],
  ["kernel/eval.rs", "        Expr::And(a, b) => match to_bool(eval_in(a, c, ls, st)) {\n            Err(k) => Err(k),\n            Ok(false) => Ok(Value::Bool(false)),",
   "        Expr::And(a, b) => match to_bool(eval_in(a, c, ls, st)) {\n            Err(k) => Err(k),\n            Ok(false) => to_bool(eval_in(b, c, ls, st)).map(|_| Value::Bool(false)),",
   "all の短絡評価をやめる"],
  ["kernel/eval.rs", "                    int_result_exec(floor_divmod(*a, *b).0)", "                    int_result_exec(floor_divmod(*a, *b).1)",
   "除算で余りを返す"],
  ["kernel/eval.rs", "        (-(t as i128) - 1, d - (r0 as i128) - 1)", "        (-(t as i128), d - (r0 as i128) - 1)",
   "負の数の除算を0の方向に丸める"],
  ["kernel/eval.rs", "                BinOp::Mod => if *b == 0 {\n                    Err(ErrKind::DivByZero)",
   "                BinOp::Mod => if *b == 0 && *a == 0 {\n                    Err(ErrKind::DivByZero)", "0による剰余を一部しか検査しない"],
  ["kernel/eval.rs", "                ls.push(v);\n                let r = eval_in(b, c, ls, st);", "                let r = eval_in(b, c, ls, st);",
   "let で値を束縛しない"],
  ["kernel/eval.rs", "                ls.pop();\n                assert(ls@ =~= old(ls)@);\n                r", "                r",
   "let の後に局所変数の列を元に戻さない"],
  ["kernel/eval.rs", "            Ok(ls[*i])", "            Ok(ls[ls.len() - 1])", "局所変数を常に最も内側の束縛として読む"],
  ["kernel/eval.rs", "    while x <= hi as i128\n", "    while x < hi as i128\n", "量化の範囲の最後の値をたどらない"],
  ["kernel/eval.rs", "                if b != all {\n                    ls.pop();", "                if b != all && x > lo as i128 {\n                    ls.pop();",
   "量化の最初の値で打ち切らない"],
  ["kernel/eval.rs", "        None => Ok(Value::Bool(all)),\n    }\n}", "        None => Ok(Value::Bool(true)),\n    }\n}", "空の exists を真とする"],
  ["kernel/eval.rs", "                if pend.is_none() {\n                    pend = Some(k);\n                }",
   "                ls.pop();\n                assert(ls@ =~= ls0);\n                return Err(k);", "量化を本体の評価の失敗で打ち切る"],
  ["kernel/eval.rs", "                if pend.is_none() {", "                if true {", "量化で最後の失敗を保留する"],
  ["kernel/eval.rs", "    match pend {\n        Some(k) => Err(k),", "    match pend {\n        Some(k) => Ok(Value::Bool(all)),", "量化で保留した失敗を捨てる"],
  ["kernel/eval.rs", "        Value::Enum(_, k) => *k,", "        Value::Enum(id, _) => *id as i64,", "列挙型の符号に型の添字を返す"],
  ["kernel/state_enc.rs", "        (Type::Int(lo, hi), Value::Int(x)) => if *lo <= *x && *x <= *hi {",
   "        (Type::Int(lo, hi), Value::Int(x)) => if *lo <= *x {", "範囲外更新の上限を検査しない"],
  ["kernel/step.rs", "                                    t.set(u.target, x);", "", "状態更新を適用しない"],
  ["kernel/step.rs", "        Ok(false) => StepR::Disabled,\n        Ok(true) => {", "        Ok(_) => {",
   "guard が偽でも遷移する"],
  ["kernel/step.rs", "    while v <= hi\n", "    while v < hi\n", "引数のドメインの最後の値を列挙しない"],
  ["kernel/step.rs", "                ts.push(tr);", "", "有効な遷移を列挙から落とす"],
  ["kernel/step.rs", "            StepR::Fail(site, k) => {\n                return Some((copy_vec(prefix), site, k));\n            },",
   "            StepR::Fail(site, k) => {},", "評価エラーの遷移を黙って除外する"],
  ["kernel/typing.rs", "                return Err(InvalidModel::DuplicateUpdate(a, u));", "", "重複代入を拒否しない"],
  ["kernel/typing.rs", "            (Some(ETy::Bool), Some(x), Some(y)) => if ety_eq(&x, &y) {\n                Some(x)\n            } else {\n                None\n            },\n            _ => None,\n        },\n        Expr::Local(i) => if *i < lt.len() {",
   "            (Some(ETy::Bool), Some(x), Some(y)) => Some(x),\n            _ => None,\n        },\n        Expr::Local(i) => if *i < lt.len() {",
   "ite の枝の型の一致を検査しない"],
  ["kernel/typing.rs", "        Expr::Forall(ty, lo, hi, body) => if quant_dom_ok_exec(t.enums, ty, *lo, *hi) && is_bool(",
   "        Expr::Forall(ty, lo, hi, body) => if is_bool(", "量化の範囲が型に収まることを検査しない"],
  ["kernel/typing.rs", "            Some(x) => type_in(b, t, &with_ety(lt, x)),", "            Some(x) => type_in(b, t, lt),",
   "let の本体の型検査で束縛した変数を数えない"],
  ["kernel/typing.rs", "        if !vals_ok_exec(&m.enums, &m.state_types, &m.inits[i]) {\n            return Err(InvalidModel::Initial(i));\n        }\n", "",
   "初期状態の型を検査しない"],
  ["kernel/typing.rs", "    if m.inits.len() == 0 {\n        return Err(InvalidModel::NoInitial);\n    }\n", "", "初期状態がないモデルを受理する"],
  ["kernel/cert.rs", "        if m.inits[i].len() != m.state_types.len() || !find_rep(sw, cert, &m.inits[i]) {\n            return Some(Reject::MissingInitial(i));\n        }\n", "",
   "証明書に初期状態があることを検査しない"],
  ["kernel/cert.rs", "    while i < m.inits.len()\n        invariant\n            i <= m.inits@.len(),\n            forall|j: int|\n                0 <= j < i ==>",
   "    while i < m.inits.len() && i < 1\n        invariant\n            i <= m.inits@.len(),\n            forall|j: int|\n                0 <= j < i ==>",
   "証明書の検査で2番目以降の初期状態を調べない"],
  ["kernel/cert.rs", "                if !find_rep(sw, cert, &t.state) {\n                    return Err(Reject::MissingSuccessor(k, a));\n                }\n", "",
   "遷移先が証明書にあることを検査しない"],
  ["kernel/cert.rs", "                        return Err(Reject::ContractNotHeld(k, con));", "", "証明書の検査で遷移契約を無視する"],
  ["kernel/cert.rs", "            return Some(Reject::InvariantNotHeld(k, i));", "", "証明書の検査で不変条件を無視する"],
  ["kernel/cert.rs", "                return Some(Reject::Deadlock(k));", "", "証明書の検査でデッドロックを無視する"],
  ["kernel/cert.rs", "        Enumerated::Fail(_, _, _) => Err(Reject::StepFailed(k, a)),", "        Enumerated::Fail(_, _, _) => Ok(false),",
   "証明書の検査で評価エラーを無視する"],
  ["kernel/state_set.rs", "        if c == 0 {\n            assert(cert@[mid as int]@ == t@);", "        if c <= 0 {\n            assert(cert@[mid as int]@ == t@);",
   "等しくない状態を証明書の要素とみなす"],
  ["kernel/cert.rs", "        if act_on_exec(m, c, a) {\n            match check_action(m, c, sw, cert, k, a, s, st) {",
   "        if act_on_exec(m, c, a) && a > 0 {\n            match check_action(m, c, sw, cert, k, a, s, st) {",
   "証明書の検査で最初の操作を調べない"],
  ["kernel/trace.rs", "    if !is_initial(m, start) {\n        return Some(Reject::BadStart);\n    }\n", "", "トレースの開始状態が初期状態であることを検査しない"],
  ["kernel/trace.rs", "        if vec_eq(&m.inits[i], s) {", "        if vec_eq(&m.inits[0], s) || i > 0 {", "初期状態でない開始状態を受理する"],
  ["kernel/trace.rs", "                if !vec_eq(&t, &sk.state) || !opt_eq(&o, &sk.output) {", "                if !opt_eq(&o, &sk.output) {",
   "トレースの各ステップの状態を照合しない"],
  ["kernel/trace.rs", "                if !vec_eq(&t, &sk.state) || !opt_eq(&o, &sk.output) {", "                if !vec_eq(&t, &sk.state) {",
   "トレースの各ステップの出力を照合しない"],
  ["kernel/trace.rs", "                    if ts.len() > 0 {\n                        return false;\n                    }\n", "",
   "有効な遷移があってもデッドロックとみなす"],
  ["kernel/trace.rs", "                Enumerated::Fail(_, _, _) => {\n                    return false;\n                },", "                Enumerated::Fail(_, _, _) => {},",
   "評価エラーのある状態をデッドロックとみなす"],
  ["kernel/trace.rs", "            let v = eval_terminal(m, last, st);\n            !st.aborted && result_is(&v, false)",
   "            let v = eval_terminal(m, last, st);\n            !st.aborted", "終端の状態をデッドロックとみなす"],
  ["kernel/trace.rs", "            let v = eval_invariant(m, *i, last, st);\n            !st.aborted && result_is(&v, false)",
   "            let v = eval_invariant(m, *i, last, st);\n            !st.aborted && !result_is(&v, true)",
   "不変条件の評価エラーを違反とみなす"],
  ["kernel/trace.rs", "    if m.contracts[k].action != sk.action {\n        return None;\n    }\n", "", "別の操作の契約を最後の遷移に適用する"],
  ["kernel/gate.rs", "                None => Verdict::of(VerdictKind::Verified),\n                Some(r) => Verdict::rejected_unless_aborted(r, st),",
   "                None => Verdict::of(VerdictKind::Verified),\n                Some(r) => Verdict::of(VerdictKind::Verified),",
   "拒否した証明書で Verified を返す"],
  ["kernel/gate.rs", "            None => if is_violation_exec(claim) {\n                Verdict::of(VerdictKind::Violated)\n            } else {\n                Verdict::of(VerdictKind::Error)\n            },\n            Some(r) => Verdict::rejected_unless_aborted(r, st),",
   "            None => Verdict::of(VerdictKind::Violated),\n            Some(r) => Verdict::rejected_unless_aborted(r, st),",
   "評価エラーのトレースで Violated を返す"],
  ["kernel/gate.rs", "            Some(r) => Verdict::rejected_unless_aborted(r, st),\n        },\n        Evidence::Unavailable",
   "            Some(r) => Verdict::of(VerdictKind::Violated),\n        },\n        Evidence::Unavailable",
   "拒否したトレースで Violated を返す"],
  ["kernel/gate.rs", "        Evidence::Unavailable(limit) => Verdict {\n            kind: VerdictKind::Inconclusive,",
   "        Evidence::Unavailable(limit) => Verdict {\n            kind: VerdictKind::Verified,", "証拠がないのに Verified を返す"],
  ["kernel/gate.rs", "        Err(e) => Verdict { kind: VerdictKind::InvalidModel, reject: None, invalid: Some(e), limit: None },\n        Ok(()) => decide_wf(m, c, ev, st),",
   "        Err(e) => decide_wf(m, c, ev, st),\n        Ok(()) => decide_wf(m, c, ev, st),", "IR検証に失敗したモデルを判定する"],
  ["kernel/cert.rs", "        match check_state(m, c, sw, cert, k, st) {\n            Some(r) => {\n                return Err(r);\n            },\n            None => {},\n        }\n", "",
   "証明書の検査（区切って進める検査を含む）で状態を調べない"],
  ["kernel/gate.rs", "        if k < states.len() {\n            return None;\n        }\n", "", "証明書を検査し終える前に Verified を返す"],
  ["kernel/gate.rs", "        match check_initials(m, &none, &cert.states) {\n            Some(r) => Err(Verdict::rejected(r)),",
   "        match check_initials(m, &none, &cert.states) {\n            Some(r) => Ok(CertCheck { model, cond: c, cert, next: 0 }),",
   "区切って進める証明書の検査で初期状態の欠けを見逃す"],
  ["kernel/gate.rs", "        Verdict { kind: VerdictKind::Inconclusive, reject: None, invalid: None, limit: Some(limit) }",
   "        Verdict { kind: VerdictKind::Verified, reject: None, invalid: None, limit: Some(limit) }", "打ち切った検査で Verified を返す"],
  ["kernel/gate.rs", "            invalid: None,\n            limit: Some(*limit),\n        },",
   "            invalid: None,\n            limit: Some(Limit::Interrupted),\n        },", "証拠を得られなかった理由を書き換える"],
  ["kernel/gate.rs", "        Verdict { kind: VerdictKind::Inconclusive, reject: None, invalid: None, limit: Some(limit) }",
   "        Verdict { kind: VerdictKind::Inconclusive, reject: None, invalid: None, limit: Some(Limit::Interrupted) }",
   "打ち切った検査の理由を書き換える"],
  ["kernel/gate.rs", "        Verdict { kind: VerdictKind::Rejected, reject: Some(r), invalid: None, limit: None }",
   "        Verdict { kind: VerdictKind::Rejected, reject: Some(Reject::ClaimNotReproduced), invalid: None, limit: None }",
   "拒否の理由を書き換える"],
  ["kernel/gate.rs", "        Err(e) => Verdict { kind: VerdictKind::InvalidModel, reject: None, invalid: Some(e), limit: None },",
   "        Err(e) => Verdict { kind: VerdictKind::InvalidModel, reject: None, invalid: None, limit: None },",
   "モデルを拒否した理由を記録しない"],
  ["kernel/gate.rs", "VerdictKind::Inconclusive => VerdictOutcome::Inconclusive(self.limit.unwrap()),",
   "VerdictKind::Inconclusive => VerdictOutcome::Inconclusive(Limit::Interrupted),", "outcome が証拠を得られなかった理由を作る"],
  ["kernel/gate.rs", "VerdictKind::Rejected => VerdictOutcome::Rejected(self.reject.unwrap()),",
   "VerdictKind::Rejected => VerdictOutcome::Rejected(Reject::ClaimNotReproduced),", "outcome が拒否の理由を作る"],
  ["kernel/gate.rs", "VerdictKind::InvalidModel => VerdictOutcome::InvalidModel(self.invalid.unwrap()),",
   "VerdictKind::InvalidModel => VerdictOutcome::Rejected(Reject::ClaimNotReproduced),", "outcome がモデルの拒否を証拠の拒否にする"],
  ["kernel/checked.rs", "        if a < self.raw.actions.len() && self.state_ok(s) && vals_ok_exec(\n            &self.raw.enums,\n            &self.raw.actions[a].domains,\n            args,\n        ) {",
   "        if a < self.raw.actions.len() && self.state_ok(s) {", "apply が引数のドメインを確かめない"],
  ["kernel/checked.rs", "            Some(step(&self.raw, a, args, s, st))\n        } else {",
   "            if args.len() == 0 {\n                return None;\n            }\n            Some(step(&self.raw, a, args, s, st))\n        } else {",
   "apply が引数のない操作の遷移を計算しない"],
  ["kernel/checked.rs", "        if a < self.raw.actions.len() && self.state_ok(s) {\n            Some(enumerate(",
   "        if 0 < a && a < self.raw.actions.len() && self.state_ok(s) {\n            Some(enumerate(", "successors が最初の操作を列挙しない"],
  ["kernel/mbt.rs", "            Seen::Value(x) => if x != s[var] {\n                return false;\n            },", "            Seen::Value(x) => {},", "観測した値を照合しない"],
  ["kernel/mbt.rs", "        (SeenOutput::Returned(Seen::Value(y)), Some(x)) => x == y,", "        (SeenOutput::Returned(Seen::Value(y)), Some(x)) => true,", "戻り値を照合しない"],
  ["kernel/mbt.rs", "                r.push(args[ks_exec[k]]);", "", "注入する選択の値を入力に含めない"],
  ["kernel/mbt.rs", "        if c == 0 {\n            assert(v0[mid as int]@ == t@);", "        if c <= 0 {\n            assert(v0[mid as int]@ == t@);", "等しくない状態を候補の列にあるとみなす"],
  ["kernel/mbt.rs", "                Enumerated::Fail(args, site, kind) => {\n                    return Err(ModelError { state: copy_vec(s), action: a, args, site, kind });\n                },\n                Enumerated::Ok(ts) => {\n                    if a == want {", "                Enumerated::Fail(args, site, kind) => {},\n                Enumerated::Ok(ts) => {\n                    if a == want {", "候補の更新で評価エラーを無視する"],
  ["kernel/mbt.rs", "                            l.push((a, x));", "", "状態で有効な入力を落とす"],
  ["kernel/mbt.rs", "                if has_input(&l, a, &common[k].1) {", "                if true {", "全候補で有効でない入力を残す"],
  ["kernel/mbt.rs", "            any = any || l.len() > 0;", "            any = false;", "有効な入力を持つ候補を見落とす"],
  ["kernel/mbt.rs", "            let ok = agrees_exec(&observed, &inits[i], seen);", "            let ok = true;", "初期観測を照合しない"],
  ["kernel/mbt.rs", "        if vec_eq(&xin, input) {", "        if true {", "入力の違う遷移で候補を更新する"],
  ["kernel/mbt.rs", "            if output_matches_exec(output, tr.output) && agrees_exec(obs, &tr.state, seen) {", "            if output_matches_exec(output, tr.output) {", "遷移先の観測を照合しない"],
  ["kernel/mbt.rs", "                insert_state(next, copy_vec(&tr.state));", "", "応答と一致する遷移先を候補に加えない"],
  ["kernel/mbt.rs", "                                *violation = Some((true, k, copy_vec(&tr.state)));", "                                *violation = Some((true, k, copy_vec(s)));", "不変条件の違反に遷移前の状態を記録する"],
  ["kernel/mbt.rs", "        while i < self.cands.states.len()\n", "        while i < self.cands.states.len() && i < 1\n", "2番目以降の候補を更新に使わない"],
  ["kernel/mbt.rs", "                Absorbed::TooMany => {\n                    return ObserveOutcome::TooMany;", "                Absorbed::TooMany => {\n                    return ObserveOutcome::Failure;", "候補数の上限超過を不適合とする"],
  ["kernel/mbt.rs", "                Absorbed::Disabled => {\n                    assert(s0.possible(s@));\n                    return ObserveOutcome::InvalidInput;\n                },", "                Absorbed::Disabled => {},", "入力が無効な候補を無視する"],
  ["lower/lower_core.rs", "let (t, out) = need(layout_slots(&cx.args[*i], 2, enums))?;", "let (t, out) = need(layout_slots(&cx.args[*i], 0, enums))?;", "引数を状態変数として参照する"],
  ["lower/lower_core.rs", "*k < enums[*id]) {", "*k <= enums[*id]) {", "範囲外の列挙型のラベルを受け入れる"],
  ["lower/lowering.rs", "let x = wrap(&blk.binds, copy_expr(&slots[0]));", "let x = copy_expr(&slots[0]);", "スカラーの lowering で束縛を捨てる"],
  ["slot/slot_store.rs", "let e = ite(copy_expr(&in_dom), copy_expr(&r), ci(-1));", "let e = ite(copy_expr(&in_dom), copy_expr(&r), ci(0));", "型に属さないキーの番号を0にする"],
  ["slot/slot_store.rs", "let y = bin(BinOp::Le, copy_expr(&slots[0]), ci(*hi));", "let y = bin(BinOp::Lt, copy_expr(&slots[0]), ci(*hi));", "整数の型の上限を除く"],
  ["lower/lower_map.rs", "let r = lookup_rank(x, cx, sc, blk, &k)?;\n    let ghost b2", "let r = lookup_rank(x, cx, sc, blk, &v)?;\n    let ghost b2", "Mapのキーの番号を値の型で計算する"],
  ["lower/lower_core.rs", "out.push(bin(*op, x, y));", "out.push(bin(*op, y, x));", "比較の左右を入れ替える"],
  ["lower/lower_core.rs", "pad_lets(&ds, j, w - 1, copy_expr(&xa[j]))", "pad_lets(&ds, j, w, copy_expr(&xa[j]))", "条件式のスロットの深さを既定値の let で1つ余分に埋める"],
  ["lower/lower_core.rs", "out.push(not(x));", "out.push(x);", "否定を落とす"],
  ["lower/lower_core.rs", "out.push(bind(blk, Expr::Implies(Box::new(p), Box::new(q)))?);", "out.push(bind(blk, Expr::Or(Box::new(p), Box::new(q)))?);", "含意を論理和にする"],
  ["lower/lower_core.rs", "let joined = tree(&terms, cb(all), if all { Join::RawAnd } else { Join::RawOr });", "let joined = tree(&terms, cb(all), if all { Join::RawOr } else { Join::RawAnd });", "allとanyのたたみ方を入れ替える"],
  ["lower/lower_core.rs", "let out = need(ite_slots(&c, &xs, &ys, d))?;", "let out = need(ite_slots(&c, &ys, &xs, d))?;", "条件式の枝を入れ替える"],
  ["slot/quant.rs", "out.push(bin(BinOp::Add, copy_expr(r), ci(*lo)));", "out.push(bin(BinOp::Sub, copy_expr(r), ci(*lo)));", "整数の番号に下端を足さない"],
  ["slot/quant.rs", "acc = ite(eq(copy_expr(r), ci(k)), Expr::Const(Value::Enum(id, k)), acc);", "acc = ite(eq(copy_expr(r), ci(k)), Expr::Const(Value::Enum(id, 0)), acc);", "列挙型の番号をラベルに対応させない"],
  ["slot/quant.rs", "payload.push(ite(eq(copy_expr(r), ci(0)), copy_expr(&ds[j]), copy_expr(&us[j])));", "payload.push(ite(eq(copy_expr(r), ci(0)), copy_expr(&us[j]), copy_expr(&ds[j])));", "Optionの番号0で中身を作る"],
  ["slot/quant.rs", "let pre = unrank_seq(_parent, ts, n - 1, &q, enums)?;", "let pre = unrank_seq(_parent, ts, n - 1, &m, enums)?;", "組の先頭の番号に剰余を使う"],
  ["slot/pick.rs", "let x = ite(c, a, b);", "let x = ite(c, b, a);", "印を選ぶ木の枝を入れ替える"],
  ["lower/lower_quant.rs", "Expr::Implies(Box::new(guard), Box::new(e))", "Expr::And(Box::new(guard), Box::new(e))", "forallのガードを論理積にする"],
  ["lower/lower_quant.rs", "let at = need(j.checked_mul(stride))?;", "let at = need(j.checked_mul(w))?;", "Mapの有無の位置を値の幅で数える"],
  ["lower/lower_quant.rs", "let hi = n as i64 - 1;", "let hi = n as i64 - 2;", "量化で最後の値をたどらない"],
  ["lower/lower_quant.rs", "guard: cb(true), count: n as usize", "guard: cb(false), count: n as usize", "型の全体をたどる量化で値を選ばない"],
  ["lower/lower_quant.rs", "let g = bin(BinOp::Lt, Expr::Local(d), copy_expr(&cs[0]));", "let g = bin(BinOp::Le, Expr::Local(d), copy_expr(&cs[0]));", "Listの長さの位置まで要素とみなす"],
  ["lower/lower_quant.rs", "let at = need(need(need(k.checked_mul(w))?.checked_add(1))?.checked_add(j))?;", "let at = need(need(k.checked_mul(w))?.checked_add(j))?;", "Listの長さのスロットを要素のスロットとみなす"],
  ["lower/lower_set.rs", "bits = mark(&bits, &r, true);", "bits = mark(&bits, &r, false);", "Setのリテラルの要素に印を付けない"],
  ["lower/lower_set.rs", "out.push(and(bin(BinOp::Ge, r, ci(0)), hit));", "out.push(hit);", "型に属さない要素の番号でSetのスロットを選ぶ"],
  ["lower/lower_set.rs", "let out = mark(&bits, &r, true);", "let out = mark(&bits, &r, false);", "Setに要素を加えずに除く"],
  ["lower/lower_set.rs", "let out = mark(&bits, &r, false);", "let out = mark(&bits, &r, true);", "Setから要素を除かずに加える"],
  ["lower/lowering.rs", "let pos = need(j.checked_mul(stride))?;", "let pos = need(j.checked_mul(w))?;", "Mapの大きさで有無の位置を値の幅で数える"],
  ["lower/lowering.rs", "out.push(not(any_of(&flags)));", "out.push(any_of(&flags));", "空かの判定を反転する"],
  ["lower/lowering.rs", "out.push(eq(len, ci(0)));", "out.push(eq(len, ci(1)));", "Listが空かを長さ1と比べる"],
  ["lower/lower_core.rs", "                if *positive {", "                if !*positive {", "等しさと等しくなさを入れ替える"],
  ["slot/slots.rs", "Some(and(eq(copy_expr(&x[0]), copy_expr(&y[0])), implies(copy_expr(&x[0]), rest)))", "Some(implies(copy_expr(&x[0]), rest))", "Optionの有無を比べない"],
  ["slot/slots.rs", "XType::List(e, max) => *max <= 0x7fff_ffffusize && small_stype(e),", "XType::List(e, _) => small_stype(e),", "Listの長さの上限を確かめずに等しさを比べる"],
  ["slot/total_check.rs", "SType::List(e, max) => *max <= 0x7fff_ffffusize && small_stype(e),", "SType::List(e, _) => small_stype(e),", "入れ子のListの長さの上限を確かめない"],
  ["lower/lower_list.rs", "out.push(ci(es.len() as i64));", "out.push(ci(0));", "Listのリテラルの長さを0にする"],
  ["lower/lower_list.rs", "append_rows(&mut out, &defs, *max - es.len(),", "append_rows(&mut out, &defs, *max - es.len() - 1,", "Listのリテラルを上限まで埋めない"],
  ["lower/lower_list.rs", "let cond = and(bin(BinOp::Ge, copy_expr(&i), ci(0)), bin(BinOp::Lt, copy_expr(&i), len));", "let cond = and(bin(BinOp::Ge, copy_expr(&i), ci(0)), bin(BinOp::Le, copy_expr(&i), len));", "添字の範囲に長さを含める"],
  ["lower/lower_list.rs", "copy_exprs(&rows[0])", "copy_exprs(&rows[rows.len() - 1])", "Listの先頭の代わりに最後の行を返す"],
  ["lower/lower_list.rs", "let i = bind(blk, bin(BinOp::Sub, len, ci(1)))?;", "let i = bind(blk, bin(BinOp::Sub, len, ci(0)))?;", "Listの末尾の添字を長さにする"],
  ["lower/lower_list.rs", "check(blk, bin(BinOp::Lt, copy_expr(&len), ci(max as i64)), FAIL_FULL)?;", "check(blk, bin(BinOp::Le, copy_expr(&len), ci(max as i64)), FAIL_FULL)?;", "満杯のListに要素を加える"],
  ["lower/lower_list.rs", "let new_len = bind(blk, bin(BinOp::Add, copy_expr(&len), ci(1)))?;", "let new_len = bind(blk, bin(BinOp::Add, copy_expr(&len), ci(0)))?;", "要素を加えても長さを増やさない"],
  ["lower/lower_list.rs", "let out = need(ite_rows(&rows, &new_len, &defs))?;", "let out = need(ite_rows(&rows, &ci(0), &defs))?;", "末尾でなく先頭の行を既定値にする"],
  ["lower/lower_list.rs", "let mut p = 1;", "let mut p = 0;", "Listの先頭を除かずに詰める"],
  ["lower/lower_list.rs", "hits.push(and(bin(BinOp::Gt, copy_expr(&len), ci(p as i64)), same));", "hits.push(same);", "Listの長さより後ろの行も比べる"],
  ["lower/lower_list.rs", "if !xtype_eq(&tx, &et) {", "if !xtype_eq(&tx, &tx) {", "Listの要素と値の型を確かめずに比べる"],
  ["lower/lower_map.rs", "out.push(and(known, hit));", "out.push(hit);", "型に属さないキーの番号でMapの行を選ぶ"],
  ["lower/lower_map.rs", "alt.push(cb(false));", "alt.push(cb(true));", "Mapから除いたキーを有りのままにする"],
  ["lower/lower_map.rs", "alt.push(cb(true));", "alt.push(cb(false));", "Mapに置いたキーを無しにする"],
  ["lower/lower_map.rs", "if keys_exec(k, enums).is_none() {", "if keys_exec(k, enums).is_none() && items.len() > 0 {", "キーの数が決まらない型の空のMapを lower する"],
  ["slot/slots.rs", "c.push(copy_expr(&rows[t][j]));", "c.push(copy_expr(&rows[0][j]));", "どの添字でもListの先頭の行を選ぶ"],
  ["slot/lists.rs", "        let start = p.checked_mul(w)?.checked_add(1)?;\n        let end = start.checked_add(w)?;\n        if end > slots.len() {\n            return None;\n        }\n        let ghost i0", "        let start = p.checked_mul(w)?;\n        let end = start.checked_add(w)?;\n        if end > slots.len() {\n            return None;\n        }\n        let ghost i0", "Listの長さのスロットを行に含める"],
  ["slot/maps.rs", "if size != slots.len() {", "if size > slots.len() {", "Mapのスロットの長さを確かめない"],
  ["slot/rows.rs", "vs.push(ite(eq(copy_expr(k), ci(p as i64)), copy_expr(&alt[j]), copy_expr(&rows[p][j])));", "vs.push(ite(eq(copy_expr(k), ci(p as i64)), copy_expr(&rows[p][j]), copy_expr(&alt[j])));", "行の置き換えを逆にする"],
  ["slot/canon.rs", "ite(copy_expr(&slots[0]), inner, empty)", "ite(copy_expr(&slots[0]), empty, inner)", "Optionの有無と中身の判定を入れ替える"],
  ["slot/canon.rs", "if is_bool_lit(&inner, true) && is_bool_lit(&empty, true) {", "if is_bool_lit(&inner, true) {", "Optionの中身が既定値かを確かめずに真にする"],
  ["slot/canon.rs", "items.push(ite(copy_expr(&row[0]), c, empty));", "items.push(c);", "Mapのキーのない行の値を確かめない"],
  ["slot/canon.rs", "items.push(ite(bin(BinOp::Lt, ci(p as i64), copy_expr(&len)), c, empty));", "items.push(ite(bin(BinOp::Le, ci(p as i64), copy_expr(&len)), c, empty));", "Listの長さの位置の行を要素として判定する"],
  ["slot/canon.rs", "items.push(eq(copy_expr(&xs[i]), copy_expr(&ys[i])));", "items.push(eq(copy_expr(&xs[i]), copy_expr(&xs[i])));", "既定値と比べない"],
  ["slot/canon.rs", "items.push(canonical(&ts[i], &parts[i], enums)?);", "items.push(canonical(&ts[0], &parts[i], enums)?);", "組の各要素を最初の要素の型で判定する"],
  ["slot/slot_types.rs", "STy::List(e, max) => seq![Type::Int(0, max as i64)]", "STy::List(e, max) => seq![Type::Int(1, max as i64)]", "Listの長さのスロットの型から0を除く"],
  ["slot/slot_types.rs", "(Type::Int(lo, hi), Value::Int(k)) => lo <= k <= hi,", "(Type::Int(lo, hi), Value::Int(k)) => true,", "整数のスロットの範囲を確かめない"],
  ["model/action_lower.rs", "g = Expr::And(Box::new(c), Box::new(g));", "g = Expr::Or(Box::new(c), Box::new(g));", "引数の正規形の判定を `||` でつなぐ"],
  ["model/action_lower.rs", "        if out.len() == 0 {\n            return Err(LowerError::Update(a, u));", "        if out.len() == usize::MAX {\n            return Err(LowerError::Update(a, u));", "スロットのない代入を受け入れる"],
  ["model/action_lower.rs", "let target = match off.checked_add(j) {", "let target = match off.checked_add(j + 1) {", "代入を1つ後ろのスロットに書く"],
  ["model/action_lower.rs", "if out.len() != 1 {", "if out.len() == 0 {", "出力のスロットの数を確かめない"],
  ["model/action_lower.rs", "SType::Int(lo, hi) => Type::Int(*lo, *hi),", "SType::Int(lo, hi) => Type::Int(*lo, *lo),", "出力の整数の範囲を変える"],
  ["model/action_lower.rs", "let domains = slot_types_list(&sa.args, &cx.enums);", "let domains: Vec<Type> = Vec::new();", "操作のドメインを空にする"],
  ["model/model_init.rs", "            Ok(false) => {},\n            Ok(true) => {", "            Ok(true) => {},\n            Ok(false) => {", "初期条件が偽の状態を残す"],
  ["model/model_init.rs", "let x = concat_codes(&ps[p], &cs[q]);", "let x = concat_codes(&cs[q], &ps[p]);", "候補の符号を逆の順につなぐ"],
  ["model/model_init.rs", "if k < out.len() && vec_eq(&out[k], &x) {", "if k < out.len() {", "等しくない候補を捨てる"],
  ["model/model_init.rs", "    if out.len() == 0 {\n        return Err(Fault::Lower);", "    if out.len() == usize::MAX {\n        return Err(Fault::Lower);", "スロットのない値を評価済みとする"],
  ["model/model_lower.rs", "cx.consts.push(Constant { ty: copy_stype(&c.ty), slots: vals });", "cx.consts.push(Constant { ty: copy_stype(&c.ty), slots: Vec::new() });", "定数のスロットを空にする"],
  ["model/model_lower.rs", "    cx.next = true;", "    cx.next = false;", "遷移契約から遷移後の状態を参照できなくする"],
  ["model/model_lower.rs", "Some(o) => Some(copy_stype(&o.ty)),", "Some(_) => None,", "遷移契約から出力を参照できなくする"],
  ["model/model_lower.rs", "ls.push(Layout { ty: copy_stype(&ts[i]), offset: off });", "ls.push(Layout { ty: copy_stype(&ts[i]), offset: 0 });", "どの位置も0にする"],
  ["model/model_lower.rs", "if !(wf_stype_exec(&ts[i], enums) && small_stype(&ts[i])) {", "if !wf_stype_exec(&ts[i], enums) {", "Listの長さの上限を確かめない"],
  ["slot/slot_types.rs", "out.push(Type::Int(0, *max as i64));", "out.push(Type::Int(1, *max as i64));", "スロットの型の実装でListの長さから0を除く"],
  ["model/model_lower.rs", "    if !check_model(sm) {\n        return Err(LowerError::Type);", "    if false {\n        return Err(LowerError::Type);", "lowering の前にモデルの型を確かめない"],
  ["model/model_init.rs", "        Err(Fail::Depth) => return Err(Fault::Depth),", "        Err(Fail::Depth) => return Err(Fault::Lower),", "値の式の深さの上限を内部の誤りにする"],
  ["model/action_lower.rs", "        Err(Fail::Depth) => return Err(LowerError::Depth),\n        Err(Fail::Type) => return Err(LowerError::Guard(a)),", "        Err(Fail::Depth) => return Err(LowerError::Guard(a)),\n        Err(Fail::Type) => return Err(LowerError::Guard(a)),", "guardの深さの上限を内部の誤りにする"],
  ["lower/lower_list.rs", "                    if rows.len() > 0 {\n                        out.push(defs);\n                    }", "                    out.push(defs);", "上限0のListの `shift` に既定の行を加える"],
  ["kernel/refine.rs", "                if !is_initial(a, &x) {\n                    return Some(Reject::Refine(RefReject::InitialNotMapped(i)));\n                }\n", "",
   "初期状態の写り先が抽象モデルの初期状態かを確かめない"],
  ["kernel/refine.rs", "                        Move::Yes => {},", "                        Move::Yes | Move::Unknown(_) => {},",
   "抽象モデルの遷移列挙の失敗を、移れるとみなす"],
  ["kernel/refine.rs", "                    if vec_eq(&ts[i].state, y) {", "                    if !vec_eq(&ts[i].state, y) {",
   "遷移先と違う状態で、移れるとする"],
  ["kernel/refine.rs", "                        if vec_eq(&a.inits[i], &x) {", "                        if false {",
   "写した状態が抽象モデルの初期状態でも、初期状態の主張を受理する"],
  ["kernel/refine.rs", "        if act_on_exec(b, cb, ac) {\n            match check_ref_action", "        if false {\n            match check_ref_action",
   "具体モデルの遷移を照合しない"],
  ["kernel/refine.rs", "    if vec_eq(x, y) {\n        return Move::Yes;", "    if true {\n        return Move::Yes;", "どの状態へも移れるとする"],
  ["kernel/refine.rs", "reject: None, limit: Some(*limit) },", "reject: None, limit: Some(Limit::Interrupted) },",
   "詳細化で証拠を得られなかった理由を書き換える"],
  ["kernel/refine.rs", "RefVerdictKind::Inconclusive => RefVerdictOutcome::Inconclusive(self.limit.unwrap()),",
   "RefVerdictKind::Inconclusive => RefVerdictOutcome::Inconclusive(Limit::Interrupted),", "詳細化の outcome が証拠を得られなかった理由を作る"],
  ["kernel/refine.rs", "RefVerdictKind::InvalidModel => RefVerdictOutcome::InvalidModel,",
   "RefVerdictKind::InvalidModel => RefVerdictOutcome::Rejected(Reject::ClaimNotReproduced),", "詳細化の outcome が写像の誤りを証拠の拒否にする"],
  ["kernel/sym_check.rs", "(Expr::Var(i), Expr::Var(j)) => *j == rn_exec(*i, p),", "(Expr::Var(i), Expr::Var(j)) => true,", "状態の参照の添字を確かめない"],
  ["kernel/sym_check.rs", "if act_on_exec(m, c, a) != act_on_exec(m, c, act[a]) {", "if false {", "対象の操作が入れ替えで写り合うかを確かめない"],
  ["kernel/sym_check.rs", "if q >= p.len() || p[q] != j || !type_eq(&tys[q], &tys[j]) {", "if q >= p.len() || p[q] != j {", "入れ替えるスロットの型を確かめない"],
  ["kernel/cert.rs", "if !find_rep(sw, cert, &t.state) {", "if false {", "後続の代表元が証明書にあるかを確かめない"],
  ["kernel/sym_check.rs", "t.push(s[p[j]]);", "t.push(s[j]);", "入れ替えを施さない"],
  ["kernel/cert.rs", "|| !find_rep(sw, cert, &m.inits[i]) {", "{", "初期状態の代表元が証明書にあるかを確かめない"],
  ["kernel/sym_check.rs", "if !renamed_eq(e, e, p) {", "if false {", "終端条件が入れ替えで変わらないかを確かめない"],
  ["kernel/sym_check.rs", "if f[i] >= n || f[f[i]] != i {", "if f[i] >= n {", "置換が対合かを確かめない"],
  ["model/action_lower.rs", "            Some(w) => if w != out.len() {", "            Some(w) => if false {", "代入のスロットの数を型の幅と照合しない"],
  ["model/model_wf.rs", "                    lemma_layouts_disjoint(st, ts, enums, v1, v2);", "", "別の状態変数の範囲が重ならないことを使わない"],
  ["lower/lower_quant.rs", "                let pk = if max == 0 {", "                let pk = if false {", "上限0のListをたどる量化で、要素のスロットを既定値にしない"],
  ["ir/ir_check.rs", "TExpr::Var(x) => eqk(k, \"var\") && is_nat(b, *x),", "TExpr::Var(x) => eqk(k, \"next\") && is_nat(b, *x),", "状態変数の参照を遷移後の参照として受け入れる"],
  ["ir/ir_check.rs", "            Some(n) => match last_of_exec(sc, n) {\n                Some(q) => q == *i,", "            Some(n) => match last_of_exec(sc, n) {\n                Some(_) => true,", "局所変数の番号を確かめない"],
  ["ir/ir_check.rs", "TExpr::Eq(pos, x, y) => Some((if *pos { \"eq\" } else { \"ne\" }, r2(x, y))),", "TExpr::Eq(pos, x, y) => Some((if *pos { \"ne\" } else { \"eq\" }, r2(x, y))),", "eq と ne を取り違える"],
  ["ir/ir_check.rs", "*x >= np && *x - np < nc && is_nat(b, *x - np)", "*x >= np && *x - np < nc && is_nat(b, *x)", "内部選択の番号に公開引数の数を足さない"],
  ["ir/ir_check.rs", "            if !check_user_guard(j, &es[idx.len()], ns, np, nc) {", "            if false {", "動的ドメインのあとの guard を確かめない"],
  ["ir/ir_check.rs", "            if a != con.action {", "            if false {", "遷移契約の操作を確かめない"],
  ["ir/ir_check.rs", "        || !distinct_exec(&ns.actions) || !distinct_exec(&ns.fields) || !distinct_exec(&ns.funcs) {",
   "        || !distinct_exec(&ns.fields) || !distinct_exec(&ns.funcs) {", "操作の名前の重複を確かめない"],
  ["ir/ir_json.rs", "            return Some(i);\n        }\n        i += 1;\n    }\n    proof {\n        lemma_index_of(s, x@, i as int);", "            return Some(0);\n        }\n        i += 1;\n    }\n    proof {\n        lemma_index_of(s, x@, i as int);", "名前の位置を常に0にする"],
  ["ir/ir_check.rs", "(Some(x), None) => inits.len() == 1 && check_top(x, &inits[0], ns, 0, 0),", "(Some(x), None) => inits.len() >= 1 && check_top(x, &inits[0], ns, 0, 0),", "initial の候補を1つに限らない"],
  ["ir/ir_json.rs", "Json::Int(n) => *n >= 0 && (*n as u128) == (x as u128),", "Json::Int(n) => (*n as u128) == (x as u128),", "負の数を添字として受け入れる"],
  # 式ブロックの構文木とIRの対応の検査
  ["ir/ast_check.rs", "    } else if eqk(k, \"if\") {\n        match ir_op_exec(e, \"ite\") {", "    } else if eqk(k, \"if\") {\n        match ir_op_exec(e, \"any\") {", "if を ite 以外のIRと照らす"],
  ["ir/ast_check.rs", "            Some(ys) => if ys.len() == 3 {\n                let r = check_list(b, ys, 0, cx);", "            Some(ys) => if true {\n                let r = check_list(b, ys, 0, cx);", "if の ite の引数の数を確かめない"],
  ["ir/ast_check.rs", "                let r = check_list(b, ys, 0, cx);\n                proof {\n                    assert(ys@.skip(0) =~= ys@);\n                }\n                r\n            } else {\n                AstCheck::Mismatch", "                let r = check_list(b, ys, 1, cx);\n                proof {\n                    assert(ys@.skip(0) =~= ys@);\n                }\n                r\n            } else {\n                AstCheck::Mismatch", "if の条件を照らさない"],
  ["ir/ast_check.rs", "    let last = if exclusive {\n        h - 1\n    } else {", "    let last = if exclusive {\n        h\n    } else {", "int の ... の終わりから1を引かない"],
  ["ir/ast_check.rs", "    l <= last && int_type_is_exec(t, l, last)", "    int_type_is_exec(t, l, last)", "int の空の範囲を受け付ける"],
  ["ir/ast_check.rs", "            Some((&xs[0], &xs[1], exclusive))", "            Some((&xs[0], &xs[1], false))", "int の ... を .. と読む"],
  ["ir/ast_check.rs", "    if eqk(k, \"built\") {\n        return match integer_of_exec(x) {", "    if false {\n        return match integer_of_exec(x) {", "範囲の端の展開した構築時の値を整数にしない"],
  ["ir/ast_check.rs", "    } else if eqk(name, \"<=\") {\n        Some(\"le\")", "    } else if eqk(name, \"<=\") {\n        Some(\"lt\")", "<= を lt にする"],
  ["ir/ast_check.rs", "Some((k, x)) => eqk(k, \"var\") && is_nat(x, i),", "Some((k, _)) => eqk(k, \"var\"),", "状態変数の添字を確かめない"],
  ["ir/ast_check.rs", "if eqk(key, \"int\") && *m == n {", "if eqk(key, \"int\") {", "整数リテラルの値を確かめない"],
  ["ir/ast_check.rs", "let want = eqk(k, \"true\");", "let want = eqk(k, \"false\");", "true と false を取り違える"],
  ["ir/ast_check.rs", "        return Some(cx.pid as i128);", "        return Some(cx.pid as i128 + 1);", "インスタンスの番号に、自分の次の番号を使う"],
  ["ir/ast_check.rs", "                _ => AstCheck::Mismatch,\n            }\n        },\n    }\n}", "                _ => check_ast(bd, fb, &cx),\n            }\n        },\n    }\n}", "減少量を省いた定義で、IRの減少量が0かを確かめない"],
  ["ir/ast_check.rs", "    if !constant && cx.pparam.len() > 0", "    if cx.pparam.len() > 0", "定数をプロセスのブロックの引数とみなす"],
  ["ir/ast_check.rs", "        return if args.len() == 0 && is_var(e, i) {", "        return if is_var(e, i) {", "phase の引数を確かめない"],
  ["ir/ast_check.rs", "            if index_of_exec(&vs, l).is_none() {", "            if false {", "during の段階が段階の列にあるかを確かめない"],
  ["ir/ast_check.rs", "            if !is_phase_eq(&ys[t - j], i, &vs[t]) {", "            if !is_phase_eq(&ys[t - j], i, &vs[j]) {",
   "reached で、後の段階との比較を確かめない"],
  ["ir/ast_check.rs", "    if !is_on_state(x, cx) || args.len() != 0 || index_of_exec(cx.plocals, name).is_some() {",
   "    if !is_on_state(x, cx) || args.len() != 0 {", "移行の名前とプロセスのローカル変数を区別しない"],
  ["ir/ast_check.rs", "        Some(ws) => strs_eq(&ws, &vs),", "        Some(_) => true,", "記録の段階の列をIRの列挙型と比べない"],
  ["ir/ast_check.rs", "        if !chars_eq(&a[i], &b[i]) {", "        if false {", "名前の列の要素を比べない"],
  ["ir/ast_check.rs", "                    let r = if check_phases(&x, ir) {", "                    let r = if true {",
   "宣言の記録の段階の列を確かめない"],
  ["ir/ast_check.rs", "    out.push('.');\n    out.push('p');", "    out.push('p');", "段階の状態変数の名前の . を落とす"],
  ["ir/ast_check.rs", "    out.push('.');\n    append(&mut out, n);", "    append(&mut out, n);", "接頭辞の付いた名前の . を落とす"],
  ["ir/ast_check.rs", "        Some(Json::Int(m)) => *m as i128 == h,", "        Some(Json::Int(_)) => true,", "int の型の上限を確かめない"],
  ["ir/ast_check.rs", "        Json::Obj(ms) => if ms.len() != 2 {", "        Json::Obj(ms) => if ms.len() > 3 {", "int の型の余分なキーを許す"],
  ["ir/ast_check.rs", "            Some((name, _)) => eqk(name, \"int\") || eqk(name, \"bool\") || eqk(name, \"option\"),",
   "            Some((name, _)) => eqk(name, \"int\") || eqk(name, \"option\"),", "bool を型の書き方とみなさない"],
  ["ir/ast_check.rs", "        Some((tk, tv)) => eqk(tk, \"option\") && base_type_rel_exec(&args[0], tv, cx),",
   "        Some((_, tv)) => base_type_rel_exec(&args[0], tv, cx),", "option の型のキーを確かめない"],
  ["ir/ast_check.rs", "                Json::Obj(ms) => ms.len() == 0,", "                Json::Obj(_) => true,", "bool の型の中身を確かめない"],
  ["ir/ast_check.rs", "            Some((k, Json::Int(0))) => eqk(k, \"int\"),", "            Some((k, Json::Int(_))) => eqk(k, \"int\"),", "単項のマイナスの 0 を確かめない"],
  ["ir/ast_check.rs", "    if !eqk(k, \"call\") || present(c, \"receiver\").is_some() {", "    if !eqk(k, \"call\") {", "型の書き方の受け手を確かめない"],
  ["ir/ast_check.rs", "    if !is_on_state(x, cx) || args.len() != 0 {\n        return None;\n    }\n    if index_of_exec(cx.states",
   "    if args.len() != 0 {\n        return None;\n    }\n    if index_of_exec(cx.states", "s.接頭辞 の s が状態の引数かを確かめない"],
  ["ir/ast_check.rs", "    if index_of_exec(cx.states, name).is_some() || index_of_exec(cx.consts, name).is_some()",
   "    if index_of_exec(cx.consts, name).is_some()", "接頭辞と状態変数の名前を区別しない"],
  ["ir/ast_check.rs", "match index_of_exec(cx.states, &qualified_name_exec(q, name)) {",
   "match index_of_exec(cx.states, name) {", "合成の状態変数の名前に接頭辞を付けない"],
  ["ir/ast_check.rs", "    if !constant && (lookup_exec(cx, w).is_some() || index_of_exec(cx.params, w).is_some() ||",
   "    if !constant && (lookup_exec(cx, w).is_some() ||", "インスタンスの番号に公開引数の名前を受け付ける"],
  ["ir/ast_check.rs", "        Some(v) => match integer_of_exec(v) {\n            Some(n) => Some(n as i128),",
   "        Some(v) => match integer_of_exec(v) {\n            Some(n) => Some(n as i128 + 1),", "構築時の値の番号をずらす"],
  ["ir/ast_check.rs", "check_pair(b, e, \"all\", cx)", "check_pair(b, e, \"any\", cx)", "&& を any にする"],
  ["ir/ast_check.rs", "AstCheck::Verified => check_ast(&xs[1], &ys[1], cx),", "AstCheck::Verified => AstCheck::Verified,", "&& の右を確かめない"],
  ["ir/ast_check.rs", "    if ys.len() != 2 {\n        return AstCheck::Mismatch;\n    }\n    match check_receiver(b, &ys[0], cx) {\n        AstCheck::Verified => {},\n        other => return other,\n    }\n    match get_exec(b, \"arguments\") {\n        Some(argj) => check_list(argj, ys, 1, cx),", "    if ys.len() != 2 {\n        return AstCheck::Mismatch;\n    }\n    match check_receiver(b, &ys[0], cx) {\n        AstCheck::Verified => {},\n        other => return other,\n    }\n    match get_exec(b, \"arguments\") {\n        Some(argj) => check_list(argj, ys, 0, cx),", "2項の演算子の引数を左のオペランドから比べる"],
  ["ir/ast_check.rs", "                Some(x) => if chars_eq(x, l) {", "                Some(_) => if true {", "ラベルの名前を確かめない"],
  ["ir/ast_check.rs", "                    Some(x) => chars_eq(x, l),", "                    Some(_) => true,", "Record のフィールドの名前を確かめない"],
  ["ir/ast_check.rs", "                Some(Json::Int(m)) => *m == n,", "                Some(Json::Int(_)) => true,", "Tuple の番号を確かめない"],
  ["ir/ast_check.rs", "        Some(\"is_some\")", "        Some(\"is_none\")", "some? を is_none にする"],
  ["ir/ast_check.rs", "        Some((\"implies\", 2))", "        Some((\"implies\", 1))", "implies の引数の数を変える"],
  ["ir/ast_check.rs", "        i += 1;\n        k += 1;", "        i += 1;", "式の列の比べる位置を進めない"],
  ["ir/ast_check.rs", "match ir_op_exec(e, \"tuple\") {", "match ir_op_exec(e, \"list\") {", "Tuple の値を list にする"],
  ["ir/ast_check.rs", "                Some(s) => chars_eq(s, p),", "                Some(_) => true,", "受け手がブロックの引数かを確かめない"],
  ["ir/ast_check.rs", "    if !eqk(k, \"block\") {\n        return AstCheck::Unsupported;\n    }\n    let ps = match get_exec(b, \"parameters\") {\n        Some(x) => match arr_exec", "    if false {\n        return AstCheck::Unsupported;\n    }\n    let ps = match get_exec(b, \"parameters\") {\n        Some(x) => match arr_exec", "ブロックの節点かを確かめない"],
  ["ir/ast_check.rs", " || chars_eq(&ps[1], &ps[0]))", ")", "遷移後の状態と出力を指す引数が重ならないかを確かめない"],
  ["ir/ast_check.rs", "    if !eqk(k, \"block\") {\n        return AstCheck::Unsupported;\n    }\n    match get_exec", "    if false {\n        return AstCheck::Unsupported;\n    }\n    match get_exec", "guard のブロックの節点かを確かめない"],
  ["ir/ast_check.rs", "    } else if d == 1 {\n        '1'", "    } else if d == 1 {\n        '2'", "インスタンスの番号の10進の表記を誤る"],
  ["ir/ast_check.rs", "    out.push('[');", "    out.push('(');", "インスタンスの状態変数の名前を誤る"],
  ["ir/ast_check.rs", "0 <= n && n < (count as i128)", "0 <= n && n <= (count as i128)", "インスタンスの番号がインスタンスの数より小さいかを確かめない"],
  ["ir/ast_check.rs", "                Some(bd) => if bd.number || bd.quant {\n                    None", "                Some(bd) => if bd.quant {\n                    None", "番号を指す引数をインスタンスとして読む"],
  ["ir/ast_check.rs", "                Some(bd) => if bd.number || bd.quant {\n                    None", "                Some(bd) => if bd.number {\n                    None", "量化の束縛変数をインスタンスとして読む"],
  ["ir/ast_check.rs", "&inst_name_exec(pn, id, &pc_chars())", "&inst_name_exec(pn, id, name)", "done を pc でない状態変数と比べる"],
  ["ir/ast_check.rs", "                Some(x) => if chars_eq(x, name) {", "                Some(_) => if true {", "done と crashed のラベルを確かめない"],
  ["ir/ast_check.rs", "BoundExec { name: w, process: pn, id: j, number: false, quant: false, ir: None }", "BoundExec { name: w, process: pn, id: 0, number: false, quant: false, ir: None }", "本体を常に0番目のインスタンスで読む"],
  ["ir/ast_check.rs", "BoundExec { name: i, process: pn, id: j, number: true, quant: false, ir: None }", "BoundExec { name: i, process: pn, id: j, number: false, quant: false, ir: None }", "番号を指す引数をインスタンスにする"],
  ["ir/ast_check.rs", "    if !fresh_exec(cx, w) {", "    if false {", "ブロックの引数が外側の名前と重ならないかを確かめない"],
  ["ir/ast_check.rs", "        ir_op_exec(e, \"all\")", "        ir_op_exec(e, \"any\")", "all? を any にする"],
  ["ir/ast_check.rs", "                ts.push(&ys[1]);", "                ts.push(&ys[0]);", "count の項を取り違える"],
  ["ir/ast_check.rs", "eqk(k, \"int\") && *m == 1,", "eqk(k, \"int\"),", "count の ite の 1 を確かめない"],
  ["ir/ast_check.rs", "    if ts.len() != n {", "    if false {", "展開の数をインスタンスの数と比べない"],
  ["ir/ast_check.rs", "        if !bd.number {", "        if false {", "インスタンスを指す引数を番号として読む"],
  ["ir/ast_check.rs", "        if n < 1 {", "        if false {", "インスタンスの数が1以上かを確かめない"],
  ["ir/ast_check.rs", "        if index_of_exec(states, &inst_name_exec(&ps[i], n, &pc)).is_some() {", "        if false {", "インスタンスの数より先のインスタンスがないかを確かめない"],
  ["ir/ast_check.rs", "            if index_of_exec(states, &inst_name_exec(&ps[i], j, &pc)).is_none() {", "            if false {", "インスタンスの数までのインスタンスがあるかを確かめない"],
  ["ir/ast_check.rs", "                Some(v) => if chars_eq(v, n) {\n                    return false;", "                Some(v) => if false {\n                    return false;", "量化のIRの名前が外側と重ならないかを確かめない"],
  ["ir/ast_check.rs", "    if !fresh_exec(cx, x) {", "    if false {", "量化の束縛変数が外側の名前と重ならないかを確かめない"],
  ["ir/ast_check.rs", "    if !chars_eq(k, name) {", "    if false {", "forall と exists を取り違える"],
  ["ir/ast_check.rs", "                (Some(n), Some(ir)) => chars_eq(n, ir),", "                (Some(_), Some(_)) => true,", "束縛変数の参照のIRの名前を確かめない"],
  ["ir/ast_check.rs", "                Some(v) => chars_eq(v, l),", "                Some(_) => true,", "量化でたどる型の名前を確かめない"],
  ["ir/ast_check.rs", "        if present(o, \"in\").is_some() {", "        if false {", "型をたどる量化に in がないかを確かめない"],
  ["ir/ast_check.rs", "        match check_ast(&args[0], over, cx) {", "        match AstCheck::Verified {", "量化でたどる式を確かめない"],
  ["ir/ast_check.rs", "    check_ast(body, ir_body, &cq)", "    check_ast(body, ir_body, cx)", "量化の本体を束縛変数なしで読む"],
  ["ir/ast_check.rs", "            Some(t) => check_block(block, t, states, consts, procs, counts, &vn, vals, phs),", "            Some(_) => AstCheck::Verified,", "終端条件の式を確かめない"],
  ["ir/ast_check.rs", "    let terminal = present(ir, \"terminal\");", "    let terminal = present(ir, \"initial_constraint\");", "終端条件として別の式を読む"],
  ["ir/ast_check.rs", "Some(i) => if is_index_ref(e, \"param\", i) {", "Some(i) => if is_index_ref(e, \"param\", 0) {", "公開引数の番号を確かめない"],
  ["ir/ast_check.rs", "Some(j) => if is_index_ref(e, \"choice\", j) {", "Some(j) => if is_index_ref(e, \"param\", j) {", "内部選択を公開引数として読む"],
  ["ir/ast_check.rs", "        None => match index_of_exec(cx.locals, w) {", "        None => match Some(0usize) {", "代入された局所変数かを確かめない"],
  ["ir/ast_check.rs", "Some((k, x)) => eqk(k, key) && is_nat(x, i),", "Some((k, _)) => eqk(k, key),", "外側の名前の番号を確かめない"],
  ["ir/ast_check.rs", "    !chars_eq(w, cx.p) && lookup_exec(cx, w).is_none() && index_of_exec(cx.params, w).is_none()", "    !chars_eq(w, cx.p) && lookup_exec(cx, w).is_none()", "束縛する名前が公開引数と重ならないかを確かめない"],
  ["ir/ast_check.rs", "    let mut i = 1;\n    while i < v.len()", "    let mut i = 0;\n    while i < v.len()", "状態の引数を公開引数に含める"],
  ["ir/ast_check.rs", "            Some(ps) => if ps.len() != 0 {", "            Some(ps) => if false {", "guard のブロックが引数を取らないかを確かめない"],
  ["ir/ast_check.rs", "    let choices = names_in_exec(act, \"choices\");", "    let choices = names_in_exec(act, \"params\");", "内部選択の名前を公開引数の名前から読む"],
  ["ir/ast_check.rs", "    if bs.len() == 1 {\n        return check_gblock(&bs[0], g, &cx);", "    if bs.len() >= 1 {\n        return check_gblock(&bs[0], g, &cx);", "複数の guard の最初だけを確かめる"],
  ["ir/ast_check.rs", "    if ys.len() != bs.len() {", "    if ys.len() < bs.len() {", "guard の数と all の要素の数を比べない"],
  ["ir/ast_check.rs", "        match check_gblock(&bs[i], &ys[i], &cx) {", "        match check_gblock(&bs[0], &ys[i], &cx) {", "all の要素を最初の guard と比べる"],
  ["ir/ast_check.rs", "            check_guard(d, &acts[k], states, consts, procs, counts)", "            check_guard(d, &acts[0], states, consts, procs, counts)", "guard を最初の操作と比べる"],
  ["ir/ast_check.rs", "            Some(t) => if is_index_ref(e, \"var\", t) {", "            Some(t) => if is_index_ref(e, \"var\", 0) {", "書かれていない枝を最初の状態変数と比べる"],
  ["ir/ast_check.rs", "            None => AstCheck::Mismatch,\n        },\n    }\n}", "            None => AstCheck::Verified,\n        },\n    }\n}", "出力の書かれていない枝を受け入れる"],
  ["ir/ast_check.rs", "        return check_gblock(v, e, cx);", "        return AstCheck::Verified;", "更新式と出力のブロックを確かめない"],
  ["ir/ast_check.rs", "    match check_gblock(c, &ys[0], cx) {", "    match AstCheck::Verified {", "受理条件を確かめない"],
  ["ir/ast_check.rs", "    match check_arm(get_exec(b, \"accept\"), &ys[1], cx, keep) {", "    match check_arm(get_exec(b, \"reject\"), &ys[1], cx, keep) {", "受理と拒否の枝を取り違える"],
  ["ir/ast_check.rs", "    check_arm(get_exec(b, \"reject\"), &ys[2], cx, keep)\n}", "    check_arm(get_exec(b, \"reject\"), &ys[1], cx, keep)\n}", "拒否の枝を受理の式と比べる"],
  ["ir/ast_check.rs", "            Some(tj) => if is_nat(tj, i) {\n                let e = match get_exec(&us[k], \"expr\") {\n                    Some(e) => e,\n                    None => return AstCheck::Mismatch,\n                };\n                return match check_value(",
   "            Some(_) => if true {\n                let e = match get_exec(&us[k], \"expr\") {\n                    Some(e) => e,\n                    None => return AstCheck::Mismatch,\n                };\n                return match check_value(", "更新先の状態変数の番号を確かめない"],
  ["ir/ast_check.rs", "            Some(tj) => if is_nat(tj, i) {\n                let e = match get_exec(&us[k], \"expr\") {\n                    Some(e) => e,\n                    None => return AstCheck::Mismatch,\n                };\n                return match check_chain(",
   "            Some(_) => if true {\n                let e = match get_exec(&us[k], \"expr\") {\n                    Some(e) => e,\n                    None => return AstCheck::Mismatch,\n                };\n                return match check_chain(", "goto で、プログラムカウンタの番号を確かめない"],
  ["ir/ast_check.rs", "                return match check_value(v, e, &cx, Some(i)) {", "                return match check_value(v, e, &cx, Some(0)) {", "書かれていない枝を最初の状態変数で埋める"],
  ["ir/ast_check.rs", "    check_value(v, e, &cx, None)\n}", "    check_value(v, e, &cx, Some(0))\n}", "出力の書かれていない枝を状態変数で埋める"],
  ["ir/ast_check.rs", "            check_update(d, &acts[k], states, consts, procs, counts)", "            check_output(d, &acts[k], states, consts, procs, counts)", "更新式を出力として確かめる"],
  ["ir/ast_check.rs", "        Some(j) => if j == 1 && is_empty_ref(e, \"output\") {", "        Some(_) => if is_empty_ref(e, \"output\") {", "遷移後の状態を指す引数を出力として読む"],
  ["ir/ast_check.rs", "\n            Json::Obj(ms) => ms.len() == 0,", "\n            Json::Obj(_) => true,", "出力の参照の中身を確かめない"],
  ["ir/ast_check.rs", "                Some(s) => chars_eq(s, t),", "                Some(_) => true,", "遷移後の状態を指す引数かを確かめない"],
  ["ir/ast_check.rs", "        match index_of_exec(cx.states, name) {\n            Some(i) => if is_index_ref(e, \"next\", i) {", "        match index_of_exec(cx.states, name) {\n            Some(i) => if is_index_ref(e, \"var\", i) {", "遷移後の状態を遷移前の状態として読む"],
  ["ir/ast_check.rs", ").is_none() && index_of_exec(cx.post, w).is_none()", ").is_none()", "束縛する名前が遷移契約の引数と重ならないかを確かめない"],
  ["ir/ast_check.rs", "    if !fresh_exec(cx, &ps[0]) {", "    if false {", "遷移後の状態を指す引数が外側の名前と重ならないかを確かめない"],
  ["ir/ast_check.rs", "            Some(s) => if !chars_eq(s, an) {", "            Some(_) => if false {", "遷移契約の操作を確かめない"],
  ["ir/ast_check.rs", "    let c = &cons[i];", "    let c = &cons[0];", "最初の遷移契約と比べる"],
  ["ir/ast_check.rs", "    let act = &acts[k];", "    let act = &acts[0];", "遷移契約の外側の名前を最初の操作から読む"],
  ["ir/ast_check.rs", "            Some((k, x)) => if eqk(k, \"const\") && match str_exec(x) {\n                Some(s) => chars_eq(s, name),", "            Some((k, x)) => if eqk(k, \"const\") && match str_exec(x) {\n                Some(_) => true,", "const(:名前) の定数の名前を確かめない"],
  ["ir/ast_check.rs", "    } else if eqk(name, \"last\") {\n        Some(\"last\")", "    } else if eqk(name, \"last\") {\n        Some(\"first\")", "last を first にする"],
  ["ir/ast_check.rs", "    } else if eqk(name, \"pop\") {\n        Some(\"pop\")", "    } else if eqk(name, \"pop\") {\n        Some(\"shift\")", "pop を shift にする"],
  ["ir/ast_check.rs", "        Some((\"union\", 1))", "        Some((\"intersection\", 1))", "union を intersection にする"],
  ["ir/ast_check.rs", "        Some((\"put\", 2))", "        Some((\"put\", 1))", "put の引数の数を1にする"],
  ["ir/ast_check.rs", "    if eqk(name, \"min\") {\n        Some(\"le\")", "    if eqk(name, \"min\") {\n        Some(\"ge\")", "min を ge の比較にする"],
  ["ir/ast_check.rs", "            match check_list(argj, zs, 0, cx) {\n                AstCheck::Verified => {},\n                other => return other,\n            }", "", "min と max の比較のオペランドを確かめない"],
  ["ir/ast_check.rs", "            return check_list(argj, ys, 1, cx);", "            return AstCheck::Verified;", "min と max の枝を確かめない"],
  ["ir/ast_check.rs", "            Some((k, _)) => if eqk(k, \"remove\") {\n                check_bin(b, e, \"remove\", cx)", "            Some((k, _)) => if eqk(k, \"remove\") {\n                AstCheck::Verified", "Set の delete を確かめない"],
  ["ir/ast_check.rs", "    if ys.len() < 1 || ys.len() - 1 != n {", "    if ys.len() < 1 {", "複合型のメソッドのオペランドの数を確かめない"],
  ["ir/ast_check.rs", "    if ys.len() < 1 || ys.len() - 1 != n {\n        return AstCheck::Mismatch;\n    }\n    match check_receiver(b, &ys[0], cx) {\n        AstCheck::Verified => {},\n        other => return other,\n    }", "    if ys.len() < 1 || ys.len() - 1 != n {\n        return AstCheck::Mismatch;\n    }", "複合型のメソッドの受け手を確かめない"],
  ["ir/ast_check.rs", "            } else {\n                check_built(w, e, cx)\n            },", "            } else {\n                AstCheck::Verified\n            },", "構築時の値を確かめない"],
  ["ir/ast_check.rs", "    if chars_eq(w, cx.p) {\n        return AstCheck::Unsupported;", "    if false {\n        return AstCheck::Unsupported;", "状態を指す引数の名前を構築時の値として読む"],
  ["ir/ast_check.rs", "    let i = match index_of_exec(cx.vnames, w) {", "    let i = match index_of_exec(cx.locals, w) {", "構築時の値を内部選択の局所変数の名前で引く"],
  ["ir/ast_check.rs", "    let v = match get_exec(&cx.vals[i], \"value\") {", "    let v = match get_exec(&cx.vals[0], \"value\") {", "最初の構築時の値と比べる"],
  ["ir/ast_check.rs", "    if !starts_with_exec(&name, &pre) {", "    if false {", "インスタンスの番号をIRの操作の名前と照らさない"],
  ["ir/ast_check.rs", "        if s[i] != pre[i] {", "        if false {", "接頭辞の文字を比べない"],
  ["ir/ast_check.rs", "        Some(ys) => if ys.len() == k + 1 {\n            Some(&ys[k])", "        Some(ys) => if ys.len() == k + 1 {\n            Some(&ys[0])",
   "ステップの guard を pc の条件と比べる"],
  ["ir/ast_check.rs", "            let q = inst_name_exec(cx.pname, cx.pid, name);\n            return match index_of_exec(cx.states, &q) {\n                Some(i) => if is_var(e, i) {", "            let q = inst_name_exec(cx.pname, 0, name);\n            return match index_of_exec(cx.states, &q) {\n                Some(i) => if is_var(e, i) {", "ローカル変数を最初のインスタンスの状態変数として読む"],
  ["ir/ast_check.rs", "            return match index_of_exec(cx.states, &q) {\n                Some(i) => if is_index_ref(e, \"next\", i) {", "            return match index_of_exec(cx.states, &q) {\n                Some(i) => if is_var(e, i) {", "遷移後のローカル変数を遷移前の状態として読む"],
  ["ir/ast_check.rs", "*m >= 0 && (*m as i128) == (cx.pid as i128) {", "*m >= 0 {", "インスタンスの番号の値を確かめない"],
  ["ir/ast_check.rs", "    if !eqk(k, \"record\") {", "    if !eqk(k, \"tuple\") {", "Hash の値を Record 以外の式と照らす"],
  ["ir/ast_check.rs", "    if fs.len() != ps.len() {\n        return AstCheck::Mismatch;", "    if fs.len() < ps.len() {\n        return AstCheck::Mismatch;", "Record のフィールドの数を確かめない"],
  ["ir/ast_check.rs", "            Some(m) => if chars_eq(m, name) {", "            Some(m) => if false {", "Record のフィールドの名前の重複を確かめない"],
  ["ir/ast_check.rs", "    match one_exec(e) {\n        Some((key, _)) => if eqk(key, \"none\") {", "    match one_exec(e) {\n        Some((key, _)) => if true {", "構築時の nil を none と照らさない"],
  ["ir/ast_check.rs", "    if !eqk(k, \"nil\") {\n        return AstCheck::Mismatch;\n    }\n", "", "構築時の値の種類を nil に限らない"],
  ["ir/ast_check.rs", "        return check_built_record(b, e);", "        return AstCheck::Verified;", "構築時の Hash を照らさない"],
  ["ir/ast_check.rs", "        (true, Some(fs)) => fs,", "        (_, Some(fs)) => fs,", "構築時の Hash を Record 以外の式と照らす"],
  ["ir/ast_check.rs", "    if ps.len() != fs.len() {", "    if ps.len() > fs.len() {", "構築時の Hash のフィールドの数を確かめない"],
  ["ir/ast_check.rs", "            Some((k2, b2)) => match check_built_scalar(k2, b2, x) {", "            Some((k2, b2)) => match AstCheck::Verified {", "構築時の Hash のフィールドの値を照らさない"],
  ["ir/ast_check.rs", "            Some(k) => chars_eq(k, l),", "            Some(_) => true,", "Hash の組のキーを確かめない"],
  ["ir/ast_check.rs", "        Some(x) => check_ast(&kv[1], x, cx),", "        Some(x) => check_ast(&kv[0], x, cx),", "Hash の組のキーをフィールドの値と照らす"],
  ["ir/ast_check.rs", "                Some(n) => eqk(n, \"Set\"),", "                Some(_) => true,", "Set[...] の受け手の定数の名前を確かめない"],
  ["ir/ast_check.rs", "    if !eqk(k, \"set\") || get_exec(o, \"of\").is_none() {", "    if get_exec(o, \"of\").is_none() {", "Set[...] を Set 以外の式と照らす"],
  ["ir/ast_check.rs", "        if !eqk(name, \"[]\") {\n            return AstCheck::Unsupported;\n        }\n        check_set", "        check_set", "Set の [] 以外の呼び出しを Set の値と照らす"],
  ["ir/ast_check.rs", "            Some((key, _)) => if eqk(key, \"none\") {", "            Some((_, _)) => if true {", "nil を none 以外の式と照らす"],
  ["ir/ast_check.rs", "            Some(w) => check_built(w, e, cx),", "            Some(_) => AstCheck::Verified,", "定数を構築時の値と照らさない"],
  ["ir/ast_check.rs", "    if !eqk(key, \"set\") || get_exec(o, \"of\").is_none() {", "    if get_exec(o, \"of\").is_none() {", "構築時の Set を Set 以外の式と照らす"],
  ["ir/ast_check.rs", "    if ys.len() != vs.len() {", "    if ys.len() < vs.len() {", "構築時の Set の要素の数を確かめない"],
  ["ir/ast_check.rs", "        match check_lit(k2, b2, &ys[i]) {", "        match check_lit(k2, b2, &ys[0]) {", "構築時の Set の要素を先頭の要素とだけ照らす"],
  ["ir/ast_check.rs", "    if !is_variant(&ys[1], t) {", "    if false {", "goto の行き先を確かめない"],
  ["ir/ast_check.rs", "    let r = check_chain(gs, j + 1, &ys[2], cx);", "    let r = AstCheck::Verified;", "goto の残りの連なりを確かめない"],
  ["ir/ast_check.rs", "            Some(x) => chars_eq(x, t),", "            Some(_) => true,", "goto の行き先のラベルの名前を比べない"],
  ["ir/ast_check.rs", "    let pc = inst_name_exec(&pn, pid, &pc_chars());", "    let pc = inst_name_exec(&pn, 0, &pc_chars());", "goto をインスタンス0の pc の更新と照らす"],
  ["ir/ast_check.rs", "    if pn.len() == 0 {\n        return AstCheck::Mismatch;\n    }\n", "", "プロセスの外の goto の記録を受け入れる"],
  ["ir/ast_check.rs", "        } else if eqk(kind, \"goto\") {\n            check_goto(", "        } else if eqk(kind, \"goto\") {\n            check_update(", "goto の記録を更新式として確かめる"],
  ["ir/ast_expand.rs", "            ys.push(subst_exec(e, &ns, &ebs));", "            ys.push(copy_exec(e));", "本体の最後の式に、代入を代入しない"],
  ["ir/ast_expand.rs", "            if contains_exec(&names, &ns[j]) {\n                return None;\n            }\n", "", "代入の右辺が、自分と後の名前を参照してもよいとする"],
  ["ir/ast_expand.rs", "        Some(Json::Int(0)) => {},", "        Some(Json::Int(_)) => {},", "外側の変数への代入も、本体の代入とする"],
  ["ir/ast_expand.rs", "        if contains_exec(&ns, n) || contains_exec(ps, n) || !hygienic_exec(v, &ns, &ebs) {", "        if contains_exec(ps, n) || !hygienic_exec(v, &ns, &ebs) {", "本体の代入の名前の重なりを確かめない"],
  ["ir/ast_expand.rs", "        if contains_exec(&ns, n) || contains_exec(ps, n) || !hygienic_exec(v, &ns, &ebs) {", "        if contains_exec(&ns, n) || !hygienic_exec(v, &ns, &ebs) {", "本体の代入の名前と、ブロックの引数との重なりを確かめない"],
  ["ir/ast_expand.rs", "    if !hygienic_exec(e, &ns, &ebs) {\n        return None;\n    }\n", "", "本体の最後の式で、代入で名前が捕まらないことを確かめない"],
  ["ir/ast_check.rs", "            Some(qs) => if !strs_eq(&qs, ps) {", "            Some(qs) => if false {", "関数のブロックの引数を、記録の引数と照らさない"],
  ["ir/ast_expand.rs", "        if chars_eq(&v[i], x) {", "        if !chars_eq(&v[i], x) {", "contains_exec の名前の比較を逆にする"],
  ["ir/ast_expand.rs", "        Some((k, v)) => if eqk(k, \"local\") {", "        Some((k, v)) => if true {", "local でない節点もローカル変数の参照とする"],
  ["ir/ast_expand.rs", "        Json::Bool(b) => Json::Bool(*b),", "        Json::Bool(b) => Json::Bool(!*b),", "真偽値を反転して写す"],
  ["ir/ast_expand.rs", "            return copy_exec(&eas[j]);", "            return copy_exec(&eas[0]);", "代入する木を先頭の引数にする"],
  ["ir/ast_expand.rs", "                let v = subst_exec(&ms[i].value, ps, eas);", "                let v = copy_exec(&ms[i].value);", "Object の値に代入しない"],
  ["ir/ast_expand.rs", "                Some(w) => contains_exec(scope, w),", "                Some(_) => true,", "閉じているかで、ローカル変数を範囲と照らさない"],
  ["ir/ast_expand.rs", "                Some(w) => eqk(w, \"Set\") || contains_exec(scope, w),", "                Some(_) => true,", "閉じているかで、定数を Set と範囲の名前に限らない"],
  ["ir/ast_expand.rs", "                if !closed_exec(&xs[i], scope) {\n                    return false;", "                if !closed_exec(&xs[i], scope) {\n                    return true;", "閉じているかで、配列の残りの要素を確かめない"],
  ["ir/ast_expand.rs", "        append_names(out, &ps);\n        proof {\n            lemma_concat_contains(start, strs(ps@));\n        }\n", "", "ブロックの引数を集めない"],
  ["ir/ast_expand.rs", "                collect_binders(&xs[i], out);\n", "", "配列の要素の中のブロックの引数を集めない"],
  ["ir/ast_expand.rs", "        out.push(copy_chars(w));\n", "", "ローカル変数の参照の名前を集めない"],
  ["ir/ast_expand.rs", "        collect_mentions(&eas[j], &mut names);\n", "", "引数の木に現れる名前を集めない"],
  ["ir/ast_expand.rs", "        if contains_exec(ps, &binders[k]) || contains_exec(&names, &binders[k]) {", "        if contains_exec(ps, &binders[k]) {", "ブロックの引数と、引数の木の名前との重なりを確かめない"],
  ["ir/ast_expand.rs", "        if contains_exec(ps, &binders[k]) || contains_exec(&names, &binders[k]) {", "        if contains_exec(&names, &binders[k]) {", "ブロックの引数と、定義の引数との重なりを確かめない"],
  ["ir/ast_expand.rs", "    if !matches!(get_exec(c, \"receiver\"), Some(Json::Null)) || ", "    if ", "受け手のある呼び出しも定義の呼び出しとする"],
  ["ir/ast_expand.rs", "    if !matches!(get_exec(c, \"safe_navigation\"), Some(Json::Bool(false))) {\n        return None;\n    }\n", "", "&. の呼び出しも定義の呼び出しとする"],
  ["ir/ast_expand.rs", "    let names = def_names_exec(defs, n);", "    let names = def_names_exec(defs, defs.len());", "後の定義の名前でも呼び出しを探す"],
  ["ir/ast_expand.rs", "        if args.len() != ps.len() {", "        if args.len() > ps.len() {", "引数の足りない呼び出しを展開する"],
  ["ir/ast_expand.rs", "        let eb = match expand_exec(body, defs, i) {", "        let eb = match expand_exec(body, defs, n) {", "本体を、後の定義でも展開する"],
  ["ir/ast_expand.rs", "            match expand_exec(&args[j], defs, n) {", "            match Some(copy_exec(&args[j])) {", "引数を展開しない"],
  ["ir/ast_expand.rs", "            return built_node_exec(&vals[j]);", "            return Some(copy_exec(t));", "定義の本体が読んだローカル変数を、構築時の値にしない"],
  ["ir/ast_expand.rs", "        if !eqk(w, \"Set\") {", "        if false {", "定義の本体が読んだ Ruby の定数を、構築時の値にしない"],
  ["ir/ast_expand.rs", "        if !closed_exec(&eb, &scope) || !hygienic_exec(&eb, &scope, &eas) {", "        if !hygienic_exec(&eb, &scope, &eas) {", "本体が閉じていることを確かめない"],
  ["ir/ast_expand.rs", "        if !closed_exec(&eb, &scope) || !hygienic_exec(&eb, &scope, &eas) {", "        if !closed_exec(&eb, &scope) {", "名前が捕まらないことを確かめない"],
  ["ir/ast_expand.rs", " || !hygienic_exec(&eb, &scope, &eas) {", " || !hygienic_exec(&eb, &ps, &eas) {", "本体のブロックの引数と、構築時の値の名前との重なりを確かめない"],
  ["ir/ast_expand.rs", "                match expand_exec(&xs[i], defs, n) {", "                match Some(copy_exec(&xs[i])) {", "配列の要素を展開しない"],
  ["ir/ast_expand.rs", "    let r = expand_exec(a, defs, defs.len());", "    let r = expand_exec(a, defs, 0);", "定義を使わずに展開する"],
  ["ir/ast_expand.rs", "    match arr_exec(body) {\n        Some(xs) => if ps.len() == 0 && xs.len() == 1 {", "    match arr_exec(body) {\n        Some(xs) => if xs.len() == 1 {", "引数のある let のブロックを受け付ける"],
  ["ir/ast_expand.rs", "    scope_names_exec(d, \"choices\", &mut out);\n", "", "内部選択の名前を外側の名前に含めない"],
  ["ir/ast_expand.rs", "    append_names(&mut out, &vn);\n", "", "構築時の値の名前を外側の名前に含めない"],
  ["ir/ast_expand.rs", "                pp.push(copy_chars(w));\n", "", "プロセスのブロックの引数を外側の名前に含めない"],
  ["ir/ast_expand.rs", "        if contains_exec(&ns, n) || contains_exec(&outer, n) || ", "        if contains_exec(&outer, n) || ", "let の名前どうしの重なりを確かめない"],
  ["ir/ast_expand.rs", "        if contains_exec(&ns, n) || contains_exec(&outer, n) || ", "        if contains_exec(&ns, n) || ", "let の名前と外側の名前の重なりを確かめない"],
  ["ir/ast_expand.rs", " || !hygienic_exec(body, &ns, &ebs) {", " {", "let の式で名前が捕まらないことを確かめない"],
  ["ir/ast_expand.rs", "        let eb = subst_exec(body, &ns, &ebs);", "        let eb = copy_exec(body);", "let の式に前の let を代入しない"],
  ["ir/ast_expand.rs", "        let v = if eqk(&ms[k].key, \"lets\") {", "        let v = if true {", "記録のどの要素にも let を代入しない"],
  ["ir/ast_expand.rs", "            if !hygienic_exec(&ms[k].value, &ns, &ebs) {\n                return None;\n            }\n", "", "記録で名前が捕まらないことを確かめない"],
  ["ir/ast_expand.rs", "            subst_exec(&ms[k].value, &ns, &ebs)\n", "            copy_exec(&ms[k].value)\n", "記録に let を代入しない"],
  ["ir/ast_check.rs", "            Some(y) => match expand_all(&y, defs) {", "            Some(y) => match expand_all(&ds[i], defs) {", "let を代入する前の記録を展開する"],
  ["ir/ast_check.rs", "    if eqk(name, \"all\") {\n        Some(\"all\")", "    if eqk(name, \"all\") {\n        Some(\"any\")", "all を any にする"],
  ["ir/ast_check.rs", "        if let Some(key) = nary_key_exec(name) {\n            if args.len() < 3 {",
   "        if let Some(key) = nary_key_exec(name) {\n            if args.len() < 2 {", "引数が2個の all と any を受け付ける"],
  ["ir/ast_check.rs", "            let r = check_list(argj, ys, 0, cx);\n            proof {\n                assert(ys@.skip(0) =~= ys@);\n            }\n            return r;\n        }\n        let (key, n)",
   "            let r = check_list(argj, ys, 1, cx);\n            proof {\n                assert(ys@.skip(0) =~= ys@);\n            }\n            return r;\n        }\n        let (key, n)", "all と any の最初の引数を確かめない"],
  ["ir/ast_check.rs", "            conj_left_exec(&ys[0], n - 1)", "            conj_left_exec(&ys[1], n - 1)", "初期条件の包みの2つ目をたどる"],
  ["ir/ast_check.rs", "    if n == 0 {\n        return Some(e);", "    if n <= 1 {\n        return Some(e);", "初期条件の包みを1回少なくたどる"],
  ["ir/ast_check.rs", "        let n: usize = match get_exec(d, \"wrapped\") {\n            None => 0,", "        let n: usize = match get_exec(d, \"wrapped\") {\n            None => 1,",
   "wrapped がなければ1回たどる"],
  ["ir/ast_check.rs", "            Some(t) => match conj_left_exec(t, n) {", "            Some(t) => match conj_left_exec(t, 0) {", "初期条件の包みをたどらない"],
  ["ir/ast_check.rs", "    if ps.len() < 1 || ps.len() > i + 1 {", "    if ps.len() < 1 || ps.len() > i + 2 {", "ドメインのブロックの引数が多くても受け付ける"],
  ["ir/ast_check.rs", "    let e = match get_exec(&params[i], \"in\") {", "    let e = match get_exec(&params[0], \"in\") {", "最初の公開引数のドメインと照らす"],
  ["ir/ast_check.rs", "        params: &rest,\n", "        params: &none,\n", "ドメインのブロックの前の公開引数を文脈に置かない"],
  ["ir/ast_check.rs", "        } else if eqk(kind, \"domain\") {\n            check_domain(", "        } else if eqk(kind, \"domain\") {\n            check_guard(",
   "ドメインの記録を guard として確かめる"],
  ["ir/ast_check.rs", "    let k: usize = match get_exec(d, \"prefix\") {\n        None => 1,", "    let k: usize = match get_exec(d, \"prefix\") {\n        None => 2,",
   "ステップの guard の前の要素を2つとする"],
  ["ir/ast_check.rs", "    let e = match get_exec(&cs[j], \"in\") {", "    let e = match get_exec(&cs[0], \"in\") {", "最初の内部選択のドメインと照らす"],
  ["ir/ast_check.rs", "        } else if eqk(kind, \"choice\") {\n            check_choice(", "        } else if eqk(kind, \"choice\") {\n            check_guard(",
   "内部選択のドメインの記録を guard として確かめる"],
  ["ir/ast_check.rs", "                check_block(block, &ys[1], states, consts, procs, counts, &vn, vals, phs)", "                check_block(block, &ys[0], states, consts, procs, counts, &vn, vals, phs)",
   "holds を段階の条件と照らす"],
  ["ir/ast_check.rs", "    if present(d, \"process\").is_none() && present(d, \"prefix\").is_none() {", "    if present(d, \"process\").is_none() {",
   "prefix のある記録の guard を、展開が作る要素ごと照らす"],
  ["ir/ast_check.rs", "    Some((&xs[0], &zs[0]))", "    Some((&zs[0], &xs[0]))", "モニタの応答とトリガーを入れ替える"],
  ["ir/ast_check.rs", "    target.push('d');\n", "", "モニタの状態変数の名前を作り損ねる"],
  ["ir/ast_check.rs", "    if ys.len() != 2 || !is_index_ref(&ys[0], \"var\", k) {", "    if ys.len() != 2 {", "モニタの状態変数を確かめない"],
  ["ir/ast_check.rs", "    if leaf {\n        return Some(x);", "    if true {\n        return Some(x);", "モニタの初期条件の leaf を見ない"],
  ["ir/ast_check.rs", "        let e = if eqk(kind, \"trigger\") {\n            t\n", "        let e = if eqk(kind, \"trigger\") {\n            r\n", "トリガーを応答と照らす"],
  # List と Map のリテラル
  ["ir/ast_check.rs", "            None => check_list_value(b, e, cx),", "            None => AstCheck::Verified,", "Tuple でない配列リテラルを確かめない"],
  ["ir/ast_check.rs", "if !eqk(k, \"list\") || get_exec(o, \"of\").is_none() || get_exec(o, \"max\").is_none() {", "if !eqk(k, \"list\") {", "List の値の型と上限を確かめない"],
  ["ir/ast_check.rs", "        if is_map_value(e) {\n            check_map(b, e, cx)", "        if is_map_value(e) {\n            AstCheck::Verified", "Map の値を確かめない"],
  ["ir/ast_check.rs", "if !eqk(k, \"map\") || get_exec(o, \"key\").is_none()", "if get_exec(o, \"key\").is_none()", "Map の値の種類を確かめない"],
  ["ir/ast_check.rs", "    if ys.len() != ps.len() {\n        return AstCheck::Mismatch;\n    }\n    let mut i = 0;\n    while i < ps.len()", "    let mut i = 0;\n    while i < ps.len()", "Map の組の数を確かめない"],
  ["ir/ast_check.rs", "    match check_ast(&kv[0], &ky[0], cx) {", "    match AstCheck::Verified {", "Map のキーを確かめない"],
  ["ir/ast_check.rs", "    check_ast(&kv[1], &ky[1], cx)\n}", "    check_ast(&kv[1], &ky[0], cx)\n}", "Map の値をキーと照らす"]
].freeze

# 到達点に置く assert(false)。[ファイル, 直前に挿入する位置の文字列, 説明]。
# 前提や不変条件が矛盾していて証明が空虚に通っているなら、ここの assert(false) も通ってしまう。
VERUS_CANARIES = [
  ["value/infer.rs", "            assert(decreases_to!(*_parent => item.value));", "check_items のループ"],
  ["value/infer.rs", "            let ok = check_all(e, es, &XType::Bool, s, lt);", "check_fold"],
  ["value/keys.rs", "        assert(pre.push(vs.last()) == vs);", "lemma_rank_seq_in_product の帰納"],
  ["value/keys.rs", "        assert(vs.drop_last() == p[q]);", "lemma_product_rank の帰納"],
  ["value/encoding.rs", "        assert(s.skip(prefix.len() as int) == last);", "lemma_models_enc_seq の帰納"],
  ["value/encoding.rs", "            assert(rows =~= Seq::new(n, |_i: int| None::<SVal>));", "lemma_default_len のMap"],
  ["value/encoding.rs", "            assert(n * w >= 1) by (nonlinear_arith)", "lemma_width_pos のMap"],
  ["kernel/eval.rs", "    to_bool(eval(e, c, st))\n}", "eval_prop"],
  ["kernel/eval.rs", "    if i < tys.len() && i < xs.len() {\n        Ok(decode_value(&tys[i], xs[i]))", "lookup_value"],
  ["kernel/eval.rs", "        assert(ls@.subrange(0, n as int) =~= ls0);\n        x = x + 1;", "quant のループの末尾"],
  ["kernel/eval.rs", "                if pend.is_none() {", "quant の本体の評価の失敗"],
  ["kernel/eval.rs", "        (-(t as i128) - 1, d - (r0 as i128) - 1)", "pos_divmod の負の被除数"],
  ["kernel/eval.rs", "                let r = eval_in(b, c, ls, st);", "eval_in の let"],
  ["kernel/step.rs", "            match &act.output {\n                None => StepR::To(t, None),", "step の更新の後"],
  ["kernel/step.rs", "        v = v + 1;\n    }\n    assert(covers_prefix", "enum_rec のループの末尾"],
  ["kernel/step.rs", "    None\n}\n\n/// 状態 `s` での操作 `a` の有効な遷移を、引数の辞書順に列挙する。", "enum_rec の出口"],
  ["kernel/typing.rs", "    Ok(())\n}\n\n// ---- 型健全性", "validate_raw の受理"],
  ["kernel/typing.rs", "                        lemma_updates_typed(m, a, env, k + 1, acc2);", "lemma_updates_typed の再帰"],
  ["kernel/typing.rs", "    lemma_prop_typed(m.actions@[a].guard, t, env);", "lemma_step_typed"],
  ["kernel/typing.rs", "        lemma_quant_sound(all, ty, lo, hi, body, t, env, ls, lt, x + 1, next);", "lemma_quant_sound の再帰"],
  ["kernel/typing.rs", "                    lemma_type_sound_l(*b, t, env, ls.push(v), lt.push(x));", "let の型健全性"],
  ["kernel/cert.rs", "        lemma_reach_in_cert(m, c, cert, p, (n - 1) as nat);", "lemma_reach_in_cert の帰納"],
  ["kernel/cert.rs", "        assert(in_cert(cert, m.inits@[i]@));", "lemma_reach_in_cert の初期状態"],
  ["kernel/cert.rs", "            Ok(ts.len() > 0)", "check_action の受理"],
  ["kernel/cert.rs", "    if c.deadlock && !enabled {\n        let rt = eval_terminal(m, s, st);", "check_state の操作の後"],
  ["kernel/cert.rs", "            lemma_inductive_without_swaps(*m, *c, cert@);", "check_certificate の受理"],
  ["kernel/trace.rs", "        assert(step_ok(*m, *c, start@, steps@, k as int));\n        k = k + 1;", "replay のステップの受理"],
  ["kernel/trace.rs", "    true\n}\n\nfn result_is", "is_stuck の受理"],
  ["kernel/trace.rs", "    if check_claim(m, c, start, steps, claim, st) {\n        None", "check_trace の受理"],
  ["kernel/gate.rs", "            match check_certificate(m, c, &cert.states, st) {", "decide の証明書の検査の前"],
  ["kernel/gate.rs", "    decide_wf(model.raw(), c, ev, st)\n}", "decide"],
  ["kernel/gate.rs", "    match validate_raw(m) {\n        Err(e) => Verdict {", "decide_raw"],
  ["kernel/cert.rs", "        k = k + 1;\n        left = left - 1;", "check_states_range のループの末尾"],
  ["kernel/gate.rs", "        Some(Verdict::of(VerdictKind::Verified))\n    }", "CertCheck::advance の受理"],
  ["kernel/mbt.rs", "        Begun::Started(Session {", "Session::start の受理"],
  ["kernel/mbt.rs", "    Absorbed::Enabled\n}", "absorb の受理"],
  ["kernel/mbt.rs", "        Ok((common, any))\n", "common_inputs の受理"],
  ["kernel/mbt.rs", "            return ObserveOutcome::Failure;", "observe の不適合"],
  ["kernel/mbt.rs", "        self.cands = Candidates { states: next, hist: Ghost(h1) };", "observe の更新"],
  ["kernel/mbt.rs", "            assert(consistent(m, c, obs, inj, first, h1, t));", "lemma_next_exact の構成"],
  ["preserve/preserve_map.rs", "assert(key_rank(l3, rank_local) == rk as int);", "lemma_get のキーの番号"],
  ["lower/lowering.rs", "assert(store_ok(_c, stored@, env, l, v, sty(*st), se.enums));", "lower_stored の値の場合"],
  ["lower/lowering.rs", "assert(slot_vals(slots@, env, l) =~= seq![eval_l(slots@[0], env, l)->Ok_0]);", "scalar_in の値の場合"],
  ["preserve/preserve_ops.rs", "            assert(ctx_ok(cx, sc2, env, se, l2, sls2));", "lemma_let の局所変数の対応"],
  ["preserve/preserve_ops.rs", "                lemma_fold_eq(all, es@, terms, se, sls, env, l);", "lemma_fold の値の場合"],
  ["preserve/preserve_ops.rs", "                    assert(lk.take((d + j) as int) =~= lj);", "lemma_ite_prefix の帰納"],
  ["preserve/preserve_ops.rs", "            lemma_pad_eval(ds, xs[j], env, ls);", "lemma_pads_closed の各スロット"],
  ["lower/lower_core.rs", "            lemma_pads_closed(*a, *cx, sc0, top as nat, (d + j) as nat, dj, xty(*tx), xa@);", "low_ite のスロットの束縛"],
  ["preserve/preserve_ops.rs", "        assert(s.skip(cut) =~= mix2(a.skip(cut), b.skip(cut), m.skip(cut)));", "lemma_models_seq_mix の帰納"],
  ["slot/slot_store.rs", "        assert(v1.drop_last() =~= v0);", "lemma_mixed_eval の帰納"],
  ["preserve/preserve_quant.rs", "            lemma_qscan(all, ty, qb, env, l, bits, dom, body, se, sls, 0);", "lemma_quant の値の場合"],
  ["preserve/preserve_quant.rs", "        lemma_guard_pick(g, fs, bits, env, l);", "lemma_over_map_at の値の場合"],
  ["preserve/preserve_quant.rs", "            lemma_list_quant_at(st, max, w, cs, us, g, items, env, l, enums);", "lemma_over_list の値の場合"],
  ["preserve/preserve_quant.rs", "        lemma_models_enc(item, st, enums);", "lemma_list_quant_at の要素"],
  ["preserve/preserve_quant.rs", "        lemma_scalar_bool(eval_src(body, se, sls2), eval_l(b, env, lx), se.enums);", "lemma_quant_step の選ぶ位置"],
  ["preserve/preserve_quant.rs", "            lemma_qscan(all, ty, qb, env, l, bits, dom, body, se, sls, n + 1);\n        } else if s is Err {", "lemma_qscan の帰納"],
  ["preserve/preserve_quant.rs", "            lemma_qscan(all, ty, qb, env, l, bits, dom, body, se, sls, n + 1);\n        } else {", "lemma_qscan の失敗を保留する帰納"],
  ["preserve/preserve_quant.rs", "        assert(bits.take(n) =~= bits.take(bits.len() as int));", "lemma_qscan のたどり終えた場合"],
  ["lower/lower_set.rs", "                    lemma_setlit_step(es@.take(i + 1), *cx, sc0, b0, b1, *blk, sty(*t), bv, r, bits@);", "Setのリテラルのループ"],
  ["preserve/preserve_set.rs", "                    lemma_mark(true, bits, r, out, p, i as i64, env, l2);\n                    let q", "lemma_insert の値の場合"],
  ["preserve/preserve_set.rs", "                lemma_count_none(bits);", "lemma_is_empty の空の場合"],
  ["preserve/preserve_set.rs", "            lemma_count_some(v->Map_0);\n            }\n            lemma_one_denotes(x, env, l2", "lemma_size のMap"],
  ["preserve/preserve_ops.rs", "                lemma_one_denotes(out[0], env, l, Value::Bool((va == vb) == positive), XTy::Bool, se.enums);", "lemma_eq の値の場合"],
  ["slot/equality.rs", "            lemma_inj_items(i1, i2, *e, enums);", "lemma_enc_inj のList"],
  ["slot/equality.rs", "            lemma_kinds_rows(rows, *x, enums);", "lemma_kinds のMap"],
  ["slot/equality.rs", "            lemma_enc_inj(vx, vy, st, enums);", "lemma_eq_coll の等しい場合"],
  ["slot/equality.rs", "            lemma_and(e0, imp, env, l, true, w1 == w2);", "lemma_eq_option の中身がある場合"],
  ["preserve/preserve_list.rs", "assert(slot_vals(out, env, l2) =~= seq![Value::Int(n)] + enc_items(items, st, enums));", "lemma_listlit_step の値の場合"],
  ["preserve/preserve_list.rs", "lemma_clean_concat(o2, lits(tail), env, l);", "lemma_listlit_done の値の場合"],
  ["preserve/preserve_list.rs", "lemma_select(rows, y, out, pad_vals(items, st, max as nat, enums), env, l4, n);", "lemma_at の範囲内の場合"],
  ["preserve/preserve_list.rs", "lemma_items_member(items, st, enums, 0);", "lemma_first の値の場合"],
  ["preserve/preserve_list.rs", "lemma_select(rows, i, out, pad_vals(items, st, max as nat, enums), env, l3, n);", "lemma_last の値の場合"],
  ["preserve/preserve_list.rs", "lemma_list_join(new_len, out, env, l4, items2, st, max, enums);", "lemma_push の値の場合"],
  ["preserve/preserve_list.rs", "lemma_ite_rows(out, rows, new_len, defs, pad_vals(items, st, max as nat, enums), dv, env, l3, (m - 1) as i64);", "lemma_pop の値の場合"],
  ["preserve/preserve_list.rs", "lemma_items_drop_first(items, st, enums);", "lemma_shift の値の場合"],
  ["preserve/preserve_list.rs", "lemma_any_of(hits, env, l2);", "lemma_list_contains の値の場合"],
  ["preserve/preserve_map.rs", "lemma_none_rows(keys_or_zero(kt, enums), vt, enums);", "lemma_maplit_base"],
  ["preserve/preserve_map.rs", "assert(denotes(s1, env, l1, SVal::Map(rows), XTy::Map(Box::new(kt), Box::new(vt)), se.enums));", "lemma_maplit_step の値の場合"],
  ["preserve/preserve_map.rs", "lemma_rows_update(rows, vt, enums, rk as int, Some(vv));", "lemma_put の値の場合"],
  ["preserve/preserve_map.rs", "assert(denotes(ms, env, l1, SVal::Map(rows), mt, se.enums));", "lemma_put_expr の値の場合"],
  ["preserve/preserve_map.rs", "assert(slot_vals(h, env, l1) =~= enc(SVal::Set(bits), STy::Set(Box::new(kt)), enums));", "lemma_keys の値の場合"],
  ["preserve/preserve_map.rs", "assert(eval_src(e, se, sls) == eval_src(es, se, sls));", "lemma_has_key の意味の一致"],
  ["preserve/preserve_map.rs", "lemma_rows_update(rows, vt, enums, rkk, None);", "lemma_delete のキーがある場合"],
  ["slot/maps.rs", "lemma_enc_rows_index(rows, vt, enums, p, j);", "lemma_map_parts の各スロット"],
  ["slot/maps.rs", "lemma_flat_rows(a, b, t, env, l, enums);", "lemma_flat_rows の帰納"],
  ["slot/maps.rs", "lemma_rows_update(rows.drop_last(), t, enums, r, o);", "lemma_rows_update の帰納"],
  ["slot/lists.rs", "assert(slot_vals(out[p], env, l) =~= nv[p]);", "lemma_ite_rows の各行"],
  ["slot/lists.rs", "lemma_flat(a, b, st, env, l, enums);", "lemma_flat の帰納"],
  ["slot/rows.rs", "assert(ite_row(out@[p as int]@, rows@[p as int]@, *k, alt@, p as int));", "ite_rows のループ"],
  ["slot/maps.rs", "rows.push(sub_exprs(slots, at, end));", "map_rows のループ"],
  ["slot/canon.rs", "        lemma_map_join(rows, env, ls, rs, k, x, enums);", "lemma_canon_map_eval の正規形の組み立て"],
  ["slot/canon.rs", "        lemma_list_join(len, rows, env, ls, its, e, max, enums);", "lemma_canon_list_eval の正規形の組み立て"],
  ["slot/canon.rs", "        lemma_concat_split(slots, parts, xts, enums);", "lemma_canon_tuple_eval の正規形の組み立て"],
  ["slot/canon.rs", "        let v = SVal::Some(Box::new(w));", "lemma_canon_option_vals の中身のある値"],
  ["slot/canon.rs", "        lemma_flat_split(t, a, w);", "lemma_flat_split の帰納"],
  ["slot/members.rs", "            lemma_ty_repeat_add(et, n, m);", "lemma_member_in のList"],
  ["slot/members.rs", "                lemma_in_member(*w, *x, enums);", "lemma_in_member のOption"],
  ["slot/members.rs", "        lemma_in_member(vs.last(), ts.last(), enums);", "lemma_in_members の帰納"],
  ["lower/lowering.rs", "                            lemma_in_member(v, sty(*st), se.enums);", "lower_stored の型に属する値"],
  ["model/action_lower.rs", "    lemma_out(sa.output, cx, m, a, env, se);", "lemma_step の出力"],
  ["model/model_safe.rs", "    lemma_env_act(sm, cv, m, st, cs[a], a, p, ps, vs, xs);", "lemma_trans の環境"],
  ["model/model_safe.rs", "    if safe(m, c) {", "lemma_safe"],
  ["model/model_safe.rs", "        lemma_reach_core(sm, cv, m, st, cs, ks, sx, c, q, (n - 1) as nat);", "lemma_reach_core の帰納"],
  ["model/model_init.rs", "    assert(ts.take(n) =~= ts);", "lemma_init_ok"],
  ["model/model_lower.rs", "        lemma_init_ok(*sm, cv, m, stg, sx, psg, cc);", "lower_model の結論"],
  ["model/model_init.rs", "            lemma_prod_step(*sm, cv, k as int, ps@, cands@[k as int]@, next@);", "lower_model の候補の直積"],
  ["model/model_lower.rs", "            crate::model::model_wf::lemma_cx_tok(*cx, cv, stys(sm.states@), stys(sa.args@));\n            assert(out_sty(*sa)", "lower_contracts の文脈"],
  ["model/action_lower.rs", "                lemma_upd_pre(*sa, *cx, u as int);", "lower_action の代入の前提"],
  ["kernel/refine.rs", "        assert(ref_state_ok(b, cb, a, f, cert[j]@));\n    }\n}", "lemma_cert_refines の遷移"],
  ["kernel/refine.rs", "            Move::No\n", "find_move の移れない場合"],
  ["kernel/refine.rs", "            assert(reach(a, ca, y, m + 1));", "lemma_refines_reach の遷移"],
  ["kernel/refine.rs", "    let am = a.raw();", "decide_refinement"],
  ["kernel/cert.rs", "        assert(reps(sw, cert, t));", "lemma_reach_reps の遷移"],
  ["kernel/sym.rs", "                lemma_con_sw(m, c, w, k, s, s2, args, t, t2, o);", "lemma_safe_sw の遷移契約"],
  ["kernel/sym.rs", "        lemma_rename_eval(body, p, e1, e2, l);", "lemma_rename_quant の本体"],
  ["kernel/gate.rs", "            match crate::kernel::sym_check::symmetry(m, c, swaps) {", "decide_symmetric の証明書"],
  ["model/model_wf.rs", "        lemma_action_frame(sm, m, a, cs[a]);", "lemma_model_frame の操作"],
  ["lower/lower_list.rs", "                    lemma_tree_typed(hits@, bool_lit(false), Join::Or, tv, blt(b2, *cx), ETy::Bool);", "low_list_contains の型"],
  ["lower/lower_list.rs", "                    lemma_lrows_typed(ls@, len, rows_view(rows@), slot_tys(st, cx.enums@), max as nat, tv, blt(b3, *cx));", "low_at の型"],
  ["lower/lower_quant.rs", "            lemma_bind_typed(b1, *blk, q, z, *cx, ETy::Bool);", "low_quant の型"],
  ["model/action_lower.rs", "                lemma_ups_typed(before, ups@, out@, cx.states->Some_0@, su.var as int, tv, enums);", "lower_action の代入の型"],
  ["model/model_lower.rs", "    crate::model::model_wf::lemma_model_wf(m);", "lemma_model_types"],
  ["model/model_wf.rs", "        crate::slot::members::lemma_member_in(cv[i], t, enums);", "lemma_cx_tok の定数"],
  ["slot/lower_types.rs", "    lemma_mrows_typed(ms, rows, row, n, t, lt);", "lemma_map_rows_typed"],
  ["ir/ir_check.rs", "            lemma_doms_step(xs, i as int);", "domains のループ"],
  ["ir/ir_check.rs", "                lemma_index_of_bound(strs(ns.actions@), an@);", "check_contract の操作"],
  ["ir/ir_check.rs", "    Some(lower_model_map(sm, maps))", "lower_checked"],
  ["ir/ir_json.rs", "        assert(a@.subrange(0, a@.len() as int) =~= a@);", "copy_chars"],
  ["ir/ir.rs", "                vstd::std_specs::vec::axiom_vec_index_decreases(ms, i);", "lemma_get_dec"],
  ["ir/ast_check.rs", "        let n = name_of_exec(&xs[i]);", "names_in_exec のループ"],
  ["ir/ast_check.rs", "            assert(rest[i as int] == ys@[k as int]);", "check_list のループ"],
  ["ir/ast_check.rs", "    Some(out)\n}\n\n} // verus!", "check_declarations"],
  ["ir/ast_check.rs", "        let name = name_of_exec(&xs[i]);", "read_instances のループ"],
  ["ir/ast_check.rs", "    check_ast(body, ir_body, &cq)", "check_quant"],
  ["ir/ast_check.rs", "    if eqk(name, \"phase\") {\n        return if", "check_phase"],
  ["ir/ast_check.rs", "        if !check_phase_ok(&ps[i], ir) {", "check_phases のループ"],
  ["ir/ast_check.rs", "        let n = name_of_exec(&ps[i]);", "phase_names_exec のループ"],
  ["ir/ast_check.rs", "    Some(name)\n}\n\n/// 受け手が `s.移行`", "qualifier_of_exec"],
  ["ir/ast_check.rs", "    l <= last && int_type_is_exec(t, l, last)\n}", "base_type_rel_exec"],
  ["ir/ast_check.rs", "        if !chars_eq(&a[i], &b[i]) {", "strs_eq のループ"],
  ["ir/ast_check.rs", "    if !constant && cx.pparam.len() > 0 && chars_eq(w, cx.pparam) {\n        return Some(cx.pid as i128);", "instance_number_exec"],
  ["ir/ast_check.rs", "        let bd = cx.binds[i];", "ir_fresh_exec のループ"],
  ["ir/ast_check.rs", "            assert(actx(cj) == iter_cx(actx(*cx), w@, numv, pn@, j as nat));", "check_iter のループ"],
  ["ir/ast_check.rs", "            assert forall|q: int, k: nat| 0 <= q < i + 1 && k < counts[q] implies index_of(", "check_procs のループ"],
  ["ir/ast_check.rs", "        i += 1;\n    }\n    proof {\n        assert(strs(out@) =~= xs@", "str_list_exec のループ"],
  ["ir/ast_check.rs", "        out.push(copy_chars(&v[i]));", "tail_names のループ"],
  ["ir/ast_check.rs", "        match check_gblock(&bs[i], &ys[i], &cx) {", "check_guard のループ"],
  ["ir/ast_check.rs", "    check_ast(&body[0], e, cx)\n}", "check_gblock の受理"],
  ["ir/ast_check.rs", "                return match check_value(v, e, &cx, Some(i)) {", "check_update のループ"],
  ["ir/ast_check.rs", "    check_arm(get_exec(b, \"reject\"), &ys[2], cx, keep)\n}", "check_value の受理"],
  ["ir/ast_check.rs", "    check_value(v, e, &cx, None)\n}", "check_output"],
  ["ir/ast_check.rs", "    check_ast(&body[0], e, &cp)\n}", "check_cblock"],
  ["ir/ast_check.rs", "    check_cblock(block, e, &cx)\n}", "check_contract"],
  ["ir/ast_check.rs", "            return check_list(argj, ys, 1, cx);", "check_call の min と max"],
  ["ir/ast_check.rs", "        return check_nary(b, e, key, n, cx);", "check_method の複合型のメソッド"],
  ["ir/ast_check.rs", "    let v = match get_exec(&cx.vals[i], \"value\") {", "check_built"],
  ["ir/ast_check.rs", "    match present(d, \"values\") {", "values_exec"],
  ["ir/ast_check.rs", "    Some((pn, pid, pp, pl))\n}", "proc_scope_exec の受理"],
  ["ir/ast_check.rs", "    match ir_op_exec(g, \"all\") {\n        Some(ys) => if ys.len() == k + 1 {", "user_guard_exec"],
  ["ir/ast_check.rs", "        match check_assoc(&ps[j], &fs[i], cx) {", "check_record のループ"],
  ["ir/ast_check.rs", "    key_index_exec(ps, name)\n}", "field_pair"],
  ["ir/ast_check.rs", "            AstCheck::Verified\n        } else {\n            AstCheck::Mismatch\n        },\n        None => AstCheck::Mismatch,\n    }\n}\n\n/// 構築時の値の Hash", "check_built_scalar の nil"],
  ["ir/ast_check.rs", "            assert(built_field_rel(ps@[j as int], fs@[i as int]));", "check_built_record のループ"],
  ["ir/ast_check.rs", "            return Some(j);", "key_index_exec のループ"],
  ["ir/ast_check.rs", "    match get_exec(f, \"expr\") {", "check_assoc"],
  ["ir/ast_check.rs", "    r\n}\n\n/// `&&` と `||`", "check_set"],
  ["ir/ast_check.rs", "        match check_lit(k2, b2, &ys[i]) {", "check_built_value のループ"],
  ["ir/ast_check.rs", "    let r = check_chain(gs, j + 1, &ys[2], cx);", "check_chain の再帰"],
  ["ir/ast_check.rs", "                return match check_chain(gs, 0, e, &cx) {", "check_goto の更新の発見"],
  ["ir/ast_check.rs", "    if !eqk(key, \"enum\") {\n        return false;", "is_variant"],
  ["ir/ast_expand.rs", "                assert(strs(v@)[i as int] == x@);", "contains_exec の発見"],
  ["ir/ast_expand.rs", "        out.push(copy_chars(&v[i]));", "append_names のループ"],
  ["ir/ast_expand.rs", "                let v = copy_exec(&ms[i].value);", "copy_exec の Object のループ"],
  ["ir/ast_expand.rs", "            return copy_exec(&eas[j]);", "subst_exec の代入"],
  ["ir/ast_expand.rs", "                    closed_exec(body, &inner)", "closed_exec のブロック"],
  ["ir/ast_expand.rs", "        append_names(out, &ps);", "collect_binders のブロック"],
  ["ir/ast_expand.rs", "        out.push(copy_chars(w));", "collect_mentions の参照"],
  ["ir/ast_expand.rs", "        out.push(name_of_exec(&defs[k]));", "def_names_exec のループ"],
  ["ir/ast_expand.rs", "            match arr_exec(aj) {\n                Some(args) => Some((i, args)),", "def_call_exec の発見"],
  ["ir/ast_expand.rs", "    true\n}\n\n/// 木 `a` の、最初の", "hygienic_exec の受理"],
  ["ir/ast_expand.rs", "        let x = match inst_exec(&eb, &ps, &eas, &vn, vals) {", "expand_exec の呼び出しの展開"],
  ["ir/ast_expand.rs", "                match expand_exec(&ms[i].value, defs, n) {", "expand_exec の Object のループ"],
  ["ir/ast_expand.rs", "    let r = expand_exec(a, defs, defs.len());", "expand_all"],
  ["ir/ast_expand.rs", "            Some((n, &xs[0]))", "let_parts_exec の受理"],
  ["ir/ast_expand.rs", "                append_names(out, &ns);\n                return;", "scope_names_exec の名前"],
  ["ir/ast_expand.rs", "    append_names(&mut out, &pp);", "outer_names_exec"],
  ["ir/ast_expand.rs", "        let eb = subst_exec(body, &ns, &ebs);", "expand_lets の let のループ"],
  ["ir/ast_expand.rs", "            subst_exec(&ms[k].value, &ns, &ebs)\n", "expand_lets の記録の代入"],
  ["ir/ast_expand.rs", "    let y = Json::Obj(zs);", "expand_lets の受理"],
  ["ir/ast_check.rs", "                        check_declaration(&x,", "check_declarations の let と定義の展開"],
  ["ir/ast_check.rs", "            let r = check_list(argj, ys, 0, cx);\n            proof {\n                assert(ys@.skip(0) =~= ys@);\n            }\n            return r;\n        }\n        let (key, n)", "all と any の引数の照合"],
  ["ir/ast_check.rs", "            conj_left_exec(&ys[0], n - 1)", "conj_left_exec の再帰"],
  ["ir/ast_check.rs", "        return match initial {\n            Some(t) => match conj_left_exec(t, n) {", "check_declaration の初期条件"],
  ["ir/ast_check.rs", "    check_ast(&body[0], e, &cx)\n}\n\n/// 遷移契約のブロックが", "check_domain"],
  ["ir/ast_check.rs", "    Some((&xs[0], &zs[0]))", "monitor_parts_exec"],
  ["ir/ast_check.rs", "        let e = if eqk(kind, \"trigger\") {", "check_declaration の有界応答性"],
  ["ir/ast_check.rs", "    check_gblock(blk, e, &cx)\n}", "check_choice"],
  ["ir/ast_check.rs", "    if eqk(kind, \"holds\") {\n        return match ir_op_exec(expr, \"implies\") {", "check_declaration の移行の holds"],
  ["ir/ast_check.rs", "        match check_entry(&ps[i], &ys[i], cx) {", "check_map のループ"],
  ["ir/ast_check.rs", "    check_ast(&kv[1], &ky[1], cx)\n}", "check_entry"],
  ["ir/ast_check.rs", "    r\n}\n\n/// Hash の値が、IRの Map", "check_list_value"]
].freeze

def verus_replace_once(text, from, to, what)
  count = text.scan(from).length
  abort "verus: #{what}: 置き換える箇所が #{count} 件ある（ちょうど1件でなければならない）。rakelib/verus.rake を更新する" unless count == 1
  text.sub(from) { to }
end

# crate のほかのモジュールから使われないモジュールの組。組の中のモジュールは、互いの証明を使ってよい。
# 組のモジュールを壊しても、組の外のモジュールの証明は変わらないので、変種は組のモジュールだけを検証する。
VERUS_LEAF_GROUPS = [%w[ir/ast_check.rs ir/ast_expand.rs]].freeze

# 変種を検証するモジュール。組の外のファイルが使っていれば、使われないという前提が崩れているので止める。
def verus_variant_modules(file)
  group = VERUS_LEAF_GROUPS.find { |files| files.include?(file) } or return []
  names = group.map { |f| Regexp.escape(File.basename(f, ".rs")) }
  users = Dir[File.join(VERUS_CRATE, "src/**/*.rs")].reject do |path|
    rel = path.delete_prefix(File.join(VERUS_CRATE, "src/"))
    group.include?(rel) || rel.end_with?("/mod.rs") || rel == "lib.rs"
  end.select { |path| File.read(path, encoding: Encoding::UTF_8).match?(/\b(#{names.join('|')})::/) }
  unless users.empty?
    abort "verus: #{group.join('、')} は #{users.join(', ')} から使われている。VERUS_LEAF_GROUPS から外す"
  end
  group.map { |f| f.delete_suffix(".rs").gsub("/", "::") }
end

def verus_variant(name, file, description)
  dir = File.join(Dir.tmpdir, "fmspec-verus-#{Process.pid}", name)
  FileUtils.mkdir_p(dir)
  FileUtils.cp_r(File.join(VERUS_CRATE, "src"), dir)
  path = File.join(dir, "src", file)
  File.write(path, yield(File.read(path, encoding: Encoding::UTF_8)))
  ok, verified, errors, out = verus_run(dir, verus_variant_modules(file))
  if ok || errors.nil? || errors.zero?
    reason = errors.nil? && !ok ? "検証まで進まなかった" : "証明が通ってしまった"
    return "#{file}: #{description}: #{reason}\n#{out.lines.last(15).join}"
  end
  nil
ensure
  FileUtils.rm_rf(dir) if dir
end

def verus_parallel(jobs)
  queue = Queue.new
  jobs.each { |j| queue << j }
  failures = Queue.new
  Array.new(4) do
    Thread.new do
      loop do
        job = begin
          queue.pop(true)
        rescue ThreadError
          break
        end
        failure = job.call
        failures << failure if failure
      end
    end
  end.each(&:join)
  Array.new(failures.size) { failures.pop }
end

namespace :verus do
  desc "Verus と、cargoビルドで使う vstd の版が、固定したものと一致することを確かめる"
  task :version do
    out, = Open3.capture2e(verus_bin, "--version")
    out.force_encoding(Encoding::UTF_8)
    version = out[/Version: (\S+)/, 1]
    abort "verus: #{verus_bin} のバージョンは #{version.inspect}。固定したバージョンは #{VERUS_VERSION}" unless version == VERUS_VERSION

    lock = File.read(File.join(ROOT, "Cargo.lock"), encoding: Encoding::UTF_8)
    VERUS_CRATES.each do |name|
      found = lock.scan(/^name = "#{name}"\nversion = "([^"]+)"/).flatten
      abort "verus: Cargo.lock に #{name} がない" if found.empty?
      found.each do |v|
        abort "verus: Cargo.lock の #{name} は #{v}。VERUS_VERSION に対応する版は #{VERUS_CRATES_VERSION}" unless v == VERUS_CRATES_VERSION
      end
    end
  end

  desc "信頼する項目（assume、external_body など）が中核にないことを確かめる"
  task :trusted do
    VERUS_SOURCES.each do |path|
      found = verus_code(path).scan(VERUS_TRUST)
      abort "verus: #{path} に信頼する項目がある: #{found.uniq.join(', ')}" unless found.empty?
    end
    puts "verus: 信頼する項目は0件"
  end

  desc "証明の対象外のコードが、決めたファイルの外にないことを確かめる"
  task :coverage do
    VERUS_SOURCES.each do |path|
      name = verus_rel(path)
      code = File.read(path, encoding: Encoding::UTF_8)
      if verus_module_file?(name)
        # モジュールの宣言とコメントと属性しか置かない。
        stray = code.lines.map(&:strip).reject { |l| l.empty? || l.start_with?("//", "#[", "#![") || l.match?(/\A(pub )?mod \w+;\z/) }
        abort "verus: #{name} にはモジュールの宣言しか置かない: #{stray.first(3).join(' / ')}" unless stray.empty?
        next
      end

      inside = code.include?("verus! {")
      abort "verus: #{name} は証明の対象外のはずだが verus! ブロックがある" if VERUS_UNVERIFIED.include?(name) && inside
      next if VERUS_UNVERIFIED.include?(name)

      abort "verus: #{name} に verus! ブロックがない" unless inside
      # verus! の外には、use と属性と空行しか置かない。
      abort "verus: #{name} の verus! ブロックは1つにまとめる" unless code.scan(/^verus! \{$/).length == 1
      before, rest = code.split(/^verus! \{$/, 2)
      outside = before + rest.split(/^\} \/\/ verus!$/, 2).last.to_s
      stray = outside.lines.map(&:strip).reject { |l| l.empty? || l.start_with?("use ", "#[", "//") }
      abort "verus: #{name} の verus! の外にコードがある: #{stray.first(3).join(' / ')}" unless stray.empty?
    end
    puts "verus: 証明の対象外は #{VERUS_UNVERIFIED.join(', ')} だけ"
  end

  desc "中核のフォルダが、自分より上の層を参照しないことを確かめる"
  task :layers do
    VERUS_SOURCES.each do |path|
      name = verus_rel(path)
      next unless name.include?("/")

      own = VERUS_LAYERS.index(name.split("/").first)
      abort "verus: #{name} は層のフォルダの外にある" unless own
      verus_code(path).scan(/\bcrate::(\w+)::/).flatten.uniq.each do |dir|
        layer = VERUS_LAYERS.index(dir)
        abort "verus: #{name} が上の層 #{dir} を参照する" if layer && layer > own
      end
    end
    puts "verus: 層の向きは #{VERUS_LAYERS.join(' → ')} に従う"
  end

  desc "公開関数が前提条件を持たないことを確かめる"
  task :contract do
    VERUS_SOURCES.each do |path|
      lines = verus_code(path).lines.map(&:rstrip)
      lines.each_with_index do |line, i|
        next unless line.strip.match?(/\Apub fn \w+/)

        signature = lines[i..].take_while { |l| l.strip != "{" && !l.end_with?(" {") }
        next unless signature.any? { |l| l.strip == "requires" }

        abort "verus: #{path}:#{i + 1}: 公開関数 #{line.strip[/pub fn (\w+)/, 1]} が requires を持つ。" \
              "未検証コードから呼べる関数は、必要な条件を自分で検査する"
      end
    end
    puts "verus: 公開関数は前提条件を持たない"
  end

  # ghost コードだけで使う use には #[cfg(verus_keep_ghost)] を付けるので、cargoビルドでは消えて警告されない。
  # Verus も unused_imports を止めている（#![allow] を足す）ので、使われなくなっても残る。
  # ここでは、ghost コードを残したビルドの型検査だけを Verus に行わせ（証明と寿命の検査はしない）、
  # --force-warn で、その allow と、ソースの #[allow(unused_imports)] を越えて警告させる。
  # 寿命の検査では ghost コードを消したビルドも型検査するので、--no-lifetime を付けないと誤検出が出る。
  desc "使われない use（ghost コードでだけ使う use も含めて）がないことを確かめる"
  task imports: :version do
    out, status = Open3.capture2e(verus_bin, "--crate-type=lib", "--no-verify", "--no-lifetime",
                                  File.join(VERUS_CRATE, "src/lib.rs"), "--force-warn", "unused_imports")
    out.force_encoding(Encoding::UTF_8)
    abort "verus: 型検査に失敗した\n#{out}" unless status.success?
    found = out.scan(/^warning: (unused imports?: .*)\n\s*--> (\S+)/).map do |message, at|
      "#{at.delete_prefix("#{ROOT}/")}: #{message}"
    end
    abort "verus: 使われない use がある\n#{found.join("\n")}" unless found.empty?
    puts "verus: 使われない use は0件"
  end

  desc "検査を壊した変異と assert(false) が、証明に失敗することを確かめる"
  desc "変異と assert(false) の目印が、ちょうど1回ずつ現れることを確かめる"
  task :anchors do
    sources = Hash.new { |h, f| h[f] = File.read(File.join(VERUS_CRATE, "src", f), encoding: Encoding::UTF_8) }
    stale = (VERUS_MUTANTS.map { |f, from, _, d| [f, from, d] } + VERUS_CANARIES).filter_map do |file, anchor, description|
      count = sources[file].scan(anchor).length
      "#{file}: #{description}: #{count} 件" unless count == 1
    end
    abort "verus: 目印が1件でない変異と assert(false) がある。rakelib/verus.rake を更新する\n#{stale.join("\n")}" unless stale.empty?
    puts "verus: 変異 #{VERUS_MUTANTS.length} 件と assert(false) #{VERUS_CANARIES.length} 件の目印は、どれも1回ずつ現れる"
  end

  task mutants: :version do
    # VERUS_MUTANTS_FILES（カンマ区切りの、src からのパスかファイル名）があれば、そのファイルの変異と assert(false) だけを検査する。
    files = ENV.fetch("VERUS_MUTANTS_FILES", "").split(",").map(&:strip).reject(&:empty?)
    unless files.empty?
      known = (VERUS_MUTANTS + VERUS_CANARIES).map(&:first).uniq
      files = files.map { |f| f.include?("/") ? f : known.find { |k| File.basename(k) == f } || f }
      unknown = files - known
      abort "verus: VERUS_MUTANTS_FILES の #{unknown.join(', ')} には変異も assert(false) もない" unless unknown.empty?
    end
    selected = ->(file) { files.empty? || files.include?(file) }
    mutants = VERUS_MUTANTS.each_with_index.select { |(file, *), _| selected.(file) }
    canaries = VERUS_CANARIES.each_with_index.select { |(file, *), _| selected.(file) }
    jobs = mutants.map do |(file, from, to, description), n|
      -> { verus_variant("mutant#{n}", file, description) { |src| verus_replace_once(src, from, to, description) } }
    end
    jobs += canaries.map do |(file, anchor, description), n|
      lambda do
        verus_variant("canary#{n}", file, "assert(false): #{description}") do |src|
          verus_replace_once(src, anchor, "assert(false);\n#{anchor}", description)
        end
      end
    end
    failures = verus_parallel(jobs)
    unless failures.empty?
      puts failures
      abort "verus: #{failures.length} 件の変異または assert(false) が証明を通った。証明が検査を捉えていない"
    end
    puts "verus: 変異 #{mutants.length} 件と assert(false) #{canaries.length} 件は、すべて証明に失敗した"
  end
end

namespace :verus do
  # 変異と assert(false) の検査（verus:mutants）を除いたもの。CI では push と PR ごとにこれを実行する。
  desc "中核の証明だけを検証する（変異と assert(false) の検査を除く）"
  task proof: %w[verus:version verus:trusted verus:coverage verus:layers verus:contract verus:imports verus:anchors] do
    ok, verified, errors, out = verus_run(VERUS_CRATE)
    puts out.lines.grep(/verification results|^(error|warning)/)
    abort "verus: 証明に失敗した\n#{out}" unless ok && errors&.zero?
    abort "verus: 警告がある\n#{out}" if out.match?(/^warning/)
    puts "verus: #{verified} 件を検証した"
  end
end

# 変異の検査（verus:mutants）は数時間かかるので含めない。
desc "中核の証明（Verus #{VERUS_VERSION} が必要）"
task verus: %w[verus:proof]
