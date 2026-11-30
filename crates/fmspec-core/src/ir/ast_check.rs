//! `invariant_ast` の構文木とIRのJSONの対応の検査。
//!
//! [`check_declarations`] は、宣言の記録ごとに、対応を確かめた（[`AstCheck::Verified`]）、
//! 対応を定めていない構文を含む（[`AstCheck::Unsupported`]）、対応しない（[`AstCheck::Mismatch`]）のどれかを返す。
//! `Verified` なら [`crate::ir::ast::decl_rel`] が成り立つ。`Unsupported` と `Mismatch` は何も主張しない。

#[cfg(verus_keep_ghost)]
use crate::ir::ast::{args_rel, ast_rel, bin_rel, binary_key, block_rel, call_rel, decl_rel, function_key, integer_of};
#[cfg(verus_keep_ghost)]
use crate::ir::ast::{ir_op, method_rel, name_of, names_in, node_rel, on_state, pair_rel, receiver_rel, symbol_of};
#[cfg(verus_keep_ghost)]
use crate::ir::ast::{unary_key, AstCtx};
#[cfg(verus_keep_ghost)]
use crate::ir::ir::{lemma_arr_dec, lemma_get_dec, lemma_one_dec};
#[cfg(verus_keep_ghost)]
use crate::ir::ir_json::{arr, index_of, opt_arr, strs};
use crate::ir::ir_json::{arr_exec, chars_eq, copy_chars, eqk, get_exec, index_of_exec, is_nat, one_exec, present};
use crate::ir::ir_json::{str_exec, Json};
use vstd::prelude::*;

verus! {

/// 宣言の記録の検査の結果。
pub enum AstCheck {
    /// 対応を確かめた。
    Verified,
    /// 対応を定めていない構文を含むので、確かめていない。
    Unsupported,
    /// 対応しない。
    Mismatch,
}

pub open spec fn ctx(p: Seq<char>, states: Seq<Vec<char>>, consts: Seq<Vec<char>>) -> AstCtx {
    AstCtx { param: p, states: strs(states), consts: strs(consts) }
}

/// オブジェクトのキー `k` の値が配列なら、その配列（[`ir_op`] の実行版）。
fn ir_op_exec<'a>(e: &'a Json, k: &str) -> (r: Option<&'a Vec<Json>>)
    requires
        k.is_ascii(),
    ensures
        match r {
            Some(ys) => ir_op(*e, k@) == Some(ys@),
            None => ir_op(*e, k@) is None,
        },
{
    match one_exec(e) {
        Some((key, b)) => if eqk(key, k) {
            arr_exec(b)
        } else {
            None
        },
        None => None,
    }
}

/// 2項の演算子のIRのキー（[`binary_key`] の実行版）。
fn binary_key_exec(name: &Vec<char>) -> (r: Option<&'static str>)
    ensures
        match r {
            Some(k) => k.is_ascii() && binary_key(name@) == Some(k@),
            None => binary_key(name@) is None,
        },
{
    proof {
        reveal_strlit("+");
        reveal_strlit("-");
        reveal_strlit("*");
        reveal_strlit("/");
        reveal_strlit("%");
        reveal_strlit("<");
        reveal_strlit("<=");
        reveal_strlit(">");
        reveal_strlit(">=");
        reveal_strlit("==");
        reveal_strlit("!=");
        reveal_strlit("add");
        reveal_strlit("sub");
        reveal_strlit("mul");
        reveal_strlit("div");
        reveal_strlit("mod");
        reveal_strlit("lt");
        reveal_strlit("le");
        reveal_strlit("gt");
        reveal_strlit("ge");
        reveal_strlit("eq");
        reveal_strlit("ne");
    }
    if eqk(name, "+") {
        Some("add")
    } else if eqk(name, "-") {
        Some("sub")
    } else if eqk(name, "*") {
        Some("mul")
    } else if eqk(name, "/") {
        Some("div")
    } else if eqk(name, "%") {
        Some("mod")
    } else if eqk(name, "<") {
        Some("lt")
    } else if eqk(name, "<=") {
        Some("le")
    } else if eqk(name, ">") {
        Some("gt")
    } else if eqk(name, ">=") {
        Some("ge")
    } else if eqk(name, "==") {
        Some("eq")
    } else if eqk(name, "!=") {
        Some("ne")
    } else {
        None
    }
}

/// 1項の演算子と述語のIRのキー（[`unary_key`] の実行版）。
fn unary_key_exec(name: &Vec<char>) -> (r: Option<&'static str>)
    ensures
        match r {
            Some(k) => k.is_ascii() && unary_key(name@) == Some(k@),
            None => unary_key(name@) is None,
        },
{
    proof {
        reveal_strlit("!");
        reveal_strlit("some?");
        reveal_strlit("none?");
        reveal_strlit("empty?");
        reveal_strlit("not");
        reveal_strlit("is_some");
        reveal_strlit("is_none");
        reveal_strlit("is_empty");
    }
    if eqk(name, "!") {
        Some("not")
    } else if eqk(name, "some?") {
        Some("is_some")
    } else if eqk(name, "none?") {
        Some("is_none")
    } else if eqk(name, "empty?") {
        Some("is_empty")
    } else {
        None
    }
}

/// 関数のIRのキーと引数の数（[`function_key`] の実行版）。
fn function_key_exec(name: &Vec<char>) -> (r: Option<(&'static str, usize)>)
    ensures
        match r {
            Some((k, n)) => k.is_ascii() && function_key(name@) == Some((k@, n as nat)),
            None => function_key(name@) is None,
        },
{
    proof {
        reveal_strlit("ite");
        reveal_strlit("implies");
        reveal_strlit("some");
    }
    if eqk(name, "ite") {
        Some(("ite", 3))
    } else if eqk(name, "implies") {
        Some(("implies", 2))
    } else if eqk(name, "some") {
        Some(("some", 1))
    } else {
        None
    }
}

fn symbol_of_exec(a: &Json) -> (r: Option<&Vec<char>>)
    ensures
        match r {
            Some(l) => symbol_of(*a) == Some(l@),
            None => symbol_of(*a) is None,
        },
{
    proof {
        reveal_strlit("symbol");
    }
    match one_exec(a) {
        Some((k, x)) => if eqk(k, "symbol") {
            str_exec(x)
        } else {
            None
        },
        None => None,
    }
}

fn integer_of_exec(a: &Json) -> (r: Option<i64>)
    ensures
        r == integer_of(*a),
{
    proof {
        reveal_strlit("integer");
    }
    match one_exec(a) {
        Some((k, Json::Int(n))) => if eqk(k, "integer") {
            Some(*n)
        } else {
            None
        },
        _ => None,
    }
}

/// 構文木の式 `a` が、IRの式 `e` を表すかを確かめる。
fn check_ast(a: &Json, e: &Json, p: &Vec<char>, states: &Vec<Vec<char>>, consts: &Vec<Vec<char>>) -> (r: AstCheck)
    ensures
        r is Verified ==> ast_rel(*a, *e, ctx(p@, states@, consts@)),
    decreases a, 5nat,
{
    let (k, b) = match one_exec(a) {
        Some(x) => x,
        None => return AstCheck::Unsupported,
    };
    proof {
        lemma_one_dec(*a);
    }
    check_node(k, b, e, p, states, consts)
}

/// 構文木の節点が、IRの式 `e` を表すかを確かめる（[`node_rel`]）。
fn check_node(k: &Vec<char>, b: &Json, e: &Json, p: &Vec<char>, states: &Vec<Vec<char>>, consts: &Vec<Vec<char>>) -> (r:
    AstCheck)
    ensures
        r is Verified ==> node_rel(k@, *b, *e, ctx(p@, states@, consts@)),
    decreases b, 4nat,
{
    proof {
        lemma_arr_dec(*b);
        reveal_strlit("integer");
        reveal_strlit("int");
        reveal_strlit("true");
        reveal_strlit("false");
        reveal_strlit("bool");
        reveal_strlit("symbol");
        reveal_strlit("enum");
        reveal_strlit("type");
        reveal_strlit("variant");
        reveal_strlit("array");
        reveal_strlit("tuple");
        reveal_strlit("parentheses");
        reveal_strlit("and");
        reveal_strlit("or");
        reveal_strlit("call");
        reveal_strlit("all");
        reveal_strlit("any");
    }
    if eqk(k, "integer") {
        let n = match b {
            Json::Int(n) => *n,
            _ => return AstCheck::Unsupported,
        };
        match one_exec(e) {
            Some((key, x)) => match x {
                Json::Int(m) => if eqk(key, "int") && *m == n {
                    AstCheck::Verified
                } else {
                    AstCheck::Mismatch
                },
                _ => AstCheck::Mismatch,
            },
            None => AstCheck::Mismatch,
        }
    } else if eqk(k, "true") || eqk(k, "false") {
        let want = eqk(k, "true");
        match one_exec(e) {
            Some((key, x)) => match x {
                Json::Bool(v) => if eqk(key, "bool") && *v == want {
                    AstCheck::Verified
                } else {
                    AstCheck::Mismatch
                },
                _ => AstCheck::Mismatch,
            },
            None => AstCheck::Mismatch,
        }
    } else if eqk(k, "symbol") {
        let l = match str_exec(b) {
            Some(l) => l,
            None => return AstCheck::Unsupported,
        };
        let (key, o) = match one_exec(e) {
            Some(x) => x,
            None => return AstCheck::Mismatch,
        };
        if !eqk(key, "enum") {
            return AstCheck::Mismatch;
        }
        match get_exec(o, "type") {
            Some(t) => if str_exec(t).is_none() {
                return AstCheck::Mismatch;
            },
            None => return AstCheck::Mismatch,
        }
        match get_exec(o, "variant") {
            Some(v) => match str_exec(v) {
                Some(x) => if chars_eq(x, l) {
                    AstCheck::Verified
                } else {
                    AstCheck::Mismatch
                },
                None => AstCheck::Mismatch,
            },
            None => AstCheck::Mismatch,
        }
    } else if eqk(k, "array") {
        match ir_op_exec(e, "tuple") {
            Some(ys) => {
                let r = check_list(b, ys, 0, p, states, consts);
                proof {
                    assert(ys@.skip(0) =~= ys@);
                }
                r
            },
            None => AstCheck::Mismatch,
        }
    } else if eqk(k, "parentheses") {
        match arr_exec(b) {
            Some(xs) => if xs.len() == 1 {
                check_ast(&xs[0], e, p, states, consts)
            } else {
                AstCheck::Unsupported
            },
            None => AstCheck::Unsupported,
        }
    } else if eqk(k, "and") {
        check_pair(b, e, "all", p, states, consts)
    } else if eqk(k, "or") {
        check_pair(b, e, "any", p, states, consts)
    } else if eqk(k, "call") {
        check_call(b, e, p, states, consts)
    } else {
        AstCheck::Unsupported
    }
}

/// `&&` と `||` の2つの式が、IRのキー `key` のオペランドを表すかを確かめる（[`pair_rel`]）。
fn check_pair(b: &Json, e: &Json, key: &str, p: &Vec<char>, states: &Vec<Vec<char>>, consts: &Vec<Vec<char>>) -> (r:
    AstCheck)
    requires
        key.is_ascii(),
    ensures
        r is Verified ==> pair_rel(*b, ir_op(*e, key@), ctx(p@, states@, consts@)),
    decreases b, 0nat,
{
    proof {
        lemma_arr_dec(*b);
    }
    let xs = match arr_exec(b) {
        Some(xs) => xs,
        None => return AstCheck::Unsupported,
    };
    if xs.len() != 2 {
        return AstCheck::Unsupported;
    }
    let ys = match ir_op_exec(e, key) {
        Some(ys) => ys,
        None => return AstCheck::Mismatch,
    };
    if ys.len() != 2 {
        return AstCheck::Mismatch;
    }
    match check_ast(&xs[0], &ys[0], p, states, consts) {
        AstCheck::Verified => check_ast(&xs[1], &ys[1], p, states, consts),
        other => other,
    }
}

/// 式の配列 `j` の各要素が、IRの式の列 `ys` の `from` 番目からを表すかを確かめる（[`args_rel`]）。
fn check_list(j: &Json, ys: &Vec<Json>, from: usize, p: &Vec<char>, states: &Vec<Vec<char>>, consts: &Vec<Vec<char>>) -> (r:
    AstCheck)
    requires
        from <= ys@.len(),
    ensures
        r is Verified ==> args_rel(*j, ys@.skip(from as int), ctx(p@, states@, consts@)),
    decreases j, 0nat,
{
    proof {
        lemma_arr_dec(*j);
    }
    let xs = match arr_exec(j) {
        Some(xs) => xs,
        None => return AstCheck::Unsupported,
    };
    let n = ys.len();
    if xs.len() != n - from {
        return AstCheck::Mismatch;
    }
    let ghost rest = ys@.skip(from as int);
    let mut i = 0;
    let mut k = from;
    while i < xs.len()
        invariant
            i <= xs@.len(),
            k == from + i,
            n == ys@.len(),
            xs@.len() == rest.len(),
            xs@.len() + from == ys@.len(),
            rest == ys@.skip(from as int),
            from <= ys@.len(),
            arr(*j) == Some(xs@),
            forall|q: int| 0 <= q < xs@.len() ==> decreases_to!(*j => #[trigger] xs@[q]),
            forall|q: int| 0 <= q < i ==> ast_rel(#[trigger] xs@[q], rest[q], ctx(p@, states@, consts@)),
        decreases xs.len() - i,
    {
        proof {
            assert(rest[i as int] == ys@[k as int]);
        }
        match check_ast(&xs[i], &ys[k], p, states, consts) {
            AstCheck::Verified => {},
            other => return other,
        }
        i += 1;
        k += 1;
    }
    AstCheck::Verified
}

/// 呼び出しの受け手が、ブロックの引数（状態）か（[`on_state`]）。
fn is_on_state(b: &Json, p: &Vec<char>) -> (r: bool)
    ensures
        forall|states: Seq<Vec<char>>, consts: Seq<Vec<char>>| r == on_state(*b, #[trigger] ctx(p@, states, consts)),
{
    proof {
        reveal_strlit("receiver");
        reveal_strlit("local");
    }
    match get_exec(b, "receiver") {
        Some(r) => match one_exec(r) {
            Some((k, x)) => eqk(k, "local") && match str_exec(x) {
                Some(s) => chars_eq(s, p),
                None => false,
            },
            None => false,
        },
        None => false,
    }
}

/// 呼び出しが、IRの式 `e` を表すかを確かめる（[`call_rel`]）。
fn check_call(b: &Json, e: &Json, p: &Vec<char>, states: &Vec<Vec<char>>, consts: &Vec<Vec<char>>) -> (r: AstCheck)
    ensures
        r is Verified ==> call_rel(*b, *e, ctx(p@, states@, consts@)),
    decreases b, 3nat,
{
    proof {
        lemma_get_dec(*b);
        reveal_strlit("block");
        reveal_strlit("safe_navigation");
        reveal_strlit("name");
        reveal_strlit("arguments");
        reveal_strlit("receiver");
        reveal_strlit("var");
        reveal_strlit("const");
    }
    if present(b, "block").is_some() {
        return AstCheck::Unsupported;
    }
    match get_exec(b, "safe_navigation") {
        Some(Json::Bool(false)) => {},
        _ => return AstCheck::Unsupported,
    }
    let name = match get_exec(b, "name") {
        Some(x) => match str_exec(x) {
            Some(s) => s,
            None => return AstCheck::Unsupported,
        },
        None => return AstCheck::Unsupported,
    };
    let argj = match get_exec(b, "arguments") {
        Some(x) => x,
        None => return AstCheck::Unsupported,
    };
    let args = match arr_exec(argj) {
        Some(xs) => xs,
        None => return AstCheck::Unsupported,
    };
    if is_on_state(b, p) {
        if args.len() != 0 {
            return AstCheck::Unsupported;
        }
        match index_of_exec(states, name) {
            Some(i) => match one_exec(e) {
                Some((k, x)) => if eqk(k, "var") && is_nat(x, i) {
                    AstCheck::Verified
                } else {
                    AstCheck::Mismatch
                },
                None => AstCheck::Mismatch,
            },
            None => match index_of_exec(consts, name) {
                Some(_) => match one_exec(e) {
                    Some((k, x)) => if eqk(k, "const") && match str_exec(x) {
                        Some(s) => chars_eq(s, name),
                        None => false,
                    } {
                        AstCheck::Verified
                    } else {
                        AstCheck::Mismatch
                    },
                    None => AstCheck::Mismatch,
                },
                None => AstCheck::Unsupported,
            },
        }
    } else if matches!(get_exec(b, "receiver"), Some(Json::Null)) {
        let (key, n) = match function_key_exec(name) {
            Some(x) => x,
            None => return AstCheck::Unsupported,
        };
        if args.len() != n {
            return AstCheck::Unsupported;
        }
        let ys = match ir_op_exec(e, key) {
            Some(ys) => ys,
            None => return AstCheck::Mismatch,
        };
        let r = check_list(argj, ys, 0, p, states, consts);
        proof {
            assert(ys@.skip(0) =~= ys@);
        }
        r
    } else {
        check_method(b, name, args, e, p, states, consts)
    }
}

/// 受け手のある呼び出しが、IRの式 `e` を表すかを確かめる（[`method_rel`]）。
fn check_method(
    b: &Json,
    name: &Vec<char>,
    args: &Vec<Json>,
    e: &Json,
    p: &Vec<char>,
    states: &Vec<Vec<char>>,
    consts: &Vec<Vec<char>>,
) -> (r: AstCheck)
    ensures
        r is Verified ==> method_rel(*b, name@, args@, *e, ctx(p@, states@, consts@)),
    decreases b, 2nat,
{
    proof {
        reveal_strlit("include?");
        reveal_strlit("[]");
        reveal_strlit("contains");
        reveal_strlit("get");
        reveal_strlit("at");
        reveal_strlit("field");
        reveal_strlit("nth");
        reveal_strlit("of");
        reveal_strlit("name");
        reveal_strlit("index");
    }
    if let Some(key) = binary_key_exec(name) {
        if args.len() != 1 {
            return AstCheck::Unsupported;
        }
        return check_bin(b, e, key, p, states, consts);
    }
    if eqk(name, "include?") {
        if args.len() != 1 {
            return AstCheck::Unsupported;
        }
        return check_bin(b, e, "contains", p, states, consts);
    }
    if eqk(name, "[]") {
        if args.len() != 1 {
            return AstCheck::Unsupported;
        }
        let (k, o) = match one_exec(e) {
            Some(x) => x,
            None => return AstCheck::Mismatch,
        };
        if eqk(k, "get") {
            return check_bin(b, e, "get", p, states, consts);
        }
        if eqk(k, "at") {
            return check_bin(b, e, "at", p, states, consts);
        }
        let of = match get_exec(o, "of") {
            Some(x) => x,
            None => return AstCheck::Mismatch,
        };
        if eqk(k, "field") {
            let l = match symbol_of_exec(&args[0]) {
                Some(l) => l,
                None => return AstCheck::Mismatch,
            };
            let same = match get_exec(o, "name") {
                Some(nm) => match str_exec(nm) {
                    Some(x) => chars_eq(x, l),
                    None => false,
                },
                None => false,
            };
            if !same {
                return AstCheck::Mismatch;
            }
            return check_receiver(b, of, p, states, consts);
        }
        if eqk(k, "nth") {
            let n = match integer_of_exec(&args[0]) {
                Some(n) => n,
                None => return AstCheck::Mismatch,
            };
            let same = match get_exec(o, "index") {
                Some(Json::Int(m)) => *m == n,
                _ => false,
            };
            if !same {
                return AstCheck::Mismatch;
            }
            return check_receiver(b, of, p, states, consts);
        }
        return AstCheck::Mismatch;
    }
    let key = match unary_key_exec(name) {
        Some(key) => key,
        None => return AstCheck::Unsupported,
    };
    if args.len() != 0 {
        return AstCheck::Unsupported;
    }
    let ys = match ir_op_exec(e, key) {
        Some(ys) => ys,
        None => return AstCheck::Mismatch,
    };
    if ys.len() != 1 {
        return AstCheck::Mismatch;
    }
    check_receiver(b, &ys[0], p, states, consts)
}

/// 受け手と1つの引数が、IRのキー `key` の2つのオペランドを表すかを確かめる（[`bin_rel`]）。
fn check_bin(b: &Json, e: &Json, key: &str, p: &Vec<char>, states: &Vec<Vec<char>>, consts: &Vec<Vec<char>>) -> (r:
    AstCheck)
    requires
        key.is_ascii(),
    ensures
        r is Verified ==> bin_rel(*b, ir_op(*e, key@), ctx(p@, states@, consts@)),
    decreases b, 1nat,
{
    proof {
        lemma_get_dec(*b);
        reveal_strlit("arguments");
    }
    let ys = match ir_op_exec(e, key) {
        Some(ys) => ys,
        None => return AstCheck::Mismatch,
    };
    if ys.len() != 2 {
        return AstCheck::Mismatch;
    }
    match check_receiver(b, &ys[0], p, states, consts) {
        AstCheck::Verified => {},
        other => return other,
    }
    match get_exec(b, "arguments") {
        Some(argj) => check_list(argj, ys, 1, p, states, consts),
        None => AstCheck::Unsupported,
    }
}

/// 呼び出しの受け手が、IRの式 `e` を表すかを確かめる（[`receiver_rel`]）。
fn check_receiver(b: &Json, e: &Json, p: &Vec<char>, states: &Vec<Vec<char>>, consts: &Vec<Vec<char>>) -> (r: AstCheck)
    ensures
        r is Verified ==> receiver_rel(*b, *e, ctx(p@, states@, consts@)),
    decreases b, 0nat,
{
    proof {
        lemma_get_dec(*b);
        reveal_strlit("receiver");
    }
    match get_exec(b, "receiver") {
        Some(r) => check_ast(r, e, p, states, consts),
        None => AstCheck::Unsupported,
    }
}

// ---- 宣言 ----

proof fn lemma_index_of_bound(s: Seq<Seq<char>>, x: Seq<char>)
    ensures
        index_of(s, x) matches Some(i) ==> 0 <= i < s.len(),
    decreases s.len(),
{
    if s.len() > 0 && s[0] != x {
        lemma_index_of_bound(s.drop_first(), x);
    }
}

/// オブジェクトの `name` の文字列（[`name_of`] の実行版）。
fn name_of_exec(j: &Json) -> (r: Vec<char>)
    ensures
        r@ == name_of(*j),
{
    proof {
        reveal_strlit("name");
    }
    match get_exec(j, "name") {
        Some(Json::Str(s)) => copy_chars(s),
        _ => Vec::new(),
    }
}

/// IRの定義の列 `k` の名前の列（[`names_in`] の実行版）。
fn names_in_exec(ir: &Json, k: &str) -> (r: Vec<Vec<char>>)
    requires
        k.is_ascii(),
    ensures
        strs(r@) == names_in(*ir, k@),
{
    let xs = match present(ir, k) {
        None => {
            let out: Vec<Vec<char>> = Vec::new();
            proof {
                assert(strs(out@) =~= names_in(*ir, k@));
            }
            return out;
        },
        Some(x) => match arr_exec(x) {
            Some(xs) => xs,
            None => {
                let out: Vec<Vec<char>> = Vec::new();
                proof {
                    assert(strs(out@) =~= names_in(*ir, k@));
                }
                return out;
            },
        },
    };
    let mut out: Vec<Vec<char>> = Vec::new();
    let mut i = 0;
    while i < xs.len()
        invariant
            i <= xs@.len(),
            opt_arr(*ir, k@) == Some(xs@),
            strs(out@) =~= xs@.take(i as int).map_values(|x: Json| name_of(x)),
        decreases xs.len() - i,
    {
        let n = name_of_exec(&xs[i]);
        let ghost before = out@;
        out.push(n);
        proof {
            assert(xs@.take(i as int + 1) =~= xs@.take(i as int).push(xs@[i as int]));
            assert(strs(out@) =~= strs(before).push(name_of(xs@[i as int])));
            assert(xs@.take(i as int + 1).map_values(|x: Json| name_of(x)) =~= xs@.take(i as int).map_values(
                |x: Json| name_of(x),
            ).push(name_of(xs@[i as int])));
        }
        i += 1;
    }
    proof {
        assert(xs@.take(xs@.len() as int) =~= xs@);
    }
    out
}

/// ブロックが、IRの式 `e` を表すかを確かめる（[`block_rel`]）。
fn check_block(a: &Json, e: &Json, states: &Vec<Vec<char>>, consts: &Vec<Vec<char>>) -> (r: AstCheck)
    ensures
        r is Verified ==> block_rel(*a, *e, strs(states@), strs(consts@)),
{
    proof {
        reveal_strlit("block");
        reveal_strlit("parameters");
        reveal_strlit("body");
    }
    let (k, b) = match one_exec(a) {
        Some(x) => x,
        None => return AstCheck::Unsupported,
    };
    if !eqk(k, "block") {
        return AstCheck::Unsupported;
    }
    let ps = match get_exec(b, "parameters") {
        Some(x) => match arr_exec(x) {
            Some(ps) => ps,
            None => return AstCheck::Unsupported,
        },
        None => return AstCheck::Unsupported,
    };
    let body = match get_exec(b, "body") {
        Some(x) => match arr_exec(x) {
            Some(xs) => xs,
            None => return AstCheck::Unsupported,
        },
        None => return AstCheck::Unsupported,
    };
    if ps.len() != 1 || body.len() != 1 {
        return AstCheck::Unsupported;
    }
    let p = match str_exec(&ps[0]) {
        Some(p) => p,
        None => return AstCheck::Unsupported,
    };
    check_ast(&body[0], e, p, states, consts)
}

/// 宣言の記録の列 `{"declarations": [...]}` の要素。
pub open spec fn declarations(records: Json) -> Seq<Json> {
    match opt_arr(records, "declarations"@) {
        Some(ds) => ds,
        None => Seq::empty(),
    }
}

/// 宣言の記録が、IRの同じ名前の宣言に対応するかを確かめる（[`decl_rel`]）。
fn check_declaration(
    d: &Json,
    Ghost(ir): Ghost<Json>,
    invs: &Vec<Json>,
    inv_names: &Vec<Vec<char>>,
    states: &Vec<Vec<char>>,
    consts: &Vec<Vec<char>>,
) -> (r: AstCheck)
    requires
        opt_arr(ir, "invariants"@) == Some(invs@),
        strs(inv_names@) == names_in(ir, "invariants"@),
        strs(states@) == names_in(ir, "states"@),
        strs(consts@) == names_in(ir, "constants"@),
    ensures
        r is Verified ==> decl_rel(*d, ir),
{
    proof {
        reveal_strlit("kind");
        reveal_strlit("invariant");
        reveal_strlit("block");
        reveal_strlit("expr");
    }
    match get_exec(d, "kind") {
        Some(x) => match str_exec(x) {
            Some(s) => if !eqk(s, "invariant") {
                return AstCheck::Unsupported;
            },
            None => return AstCheck::Mismatch,
        },
        None => return AstCheck::Mismatch,
    }
    let block = match get_exec(d, "block") {
        Some(x) => x,
        None => return AstCheck::Mismatch,
    };
    let name = name_of_exec(d);
    let i = match index_of_exec(inv_names, &name) {
        Some(i) => i,
        None => return AstCheck::Mismatch,
    };
    proof {
        assert(names_in(ir, "invariants"@).len() == invs@.len());
        lemma_index_of_bound(strs(inv_names@), name@);
    }
    let expr = match get_exec(&invs[i], "expr") {
        Some(x) => x,
        None => return AstCheck::Mismatch,
    };
    check_block(block, expr, states, consts)
}

/// 宣言の記録の列 `records`（`{"declarations": [{"kind", "name", "block"}, ...]}`）の各記録が、
/// IRのJSON `ir` の同じ名前の宣言に対応するかを確かめる。結果は記録の順に並ぶ。
/// 記録の列が読めなければ `None`。
pub fn check_declarations(records: &Json, ir: &Json) -> (r: Option<Vec<AstCheck>>)
    ensures
        r matches Some(rs) ==> rs@.len() == declarations(*records).len() && forall|i: int|
            0 <= i < rs@.len() ==> (#[trigger] rs@[i] is Verified ==> decl_rel(declarations(*records)[i], *ir)),
{
    proof {
        reveal_strlit("declarations");
        reveal_strlit("invariants");
        reveal_strlit("states");
        reveal_strlit("constants");
    }
    let ds = match present(records, "declarations") {
        Some(x) => match arr_exec(x) {
            Some(ds) => ds,
            None => return None,
        },
        None => return None,
    };
    let invs = match present(ir, "invariants") {
        Some(x) => match arr_exec(x) {
            Some(xs) => xs,
            None => return None,
        },
        None => return None,
    };
    let inv_names = names_in_exec(ir, "invariants");
    let states = names_in_exec(ir, "states");
    let consts = names_in_exec(ir, "constants");
    let mut out: Vec<AstCheck> = Vec::new();
    let mut i = 0;
    while i < ds.len()
        invariant
            i <= ds@.len(),
            out@.len() == i,
            declarations(*records) == ds@,
            opt_arr(*ir, "invariants"@) == Some(invs@),
            strs(inv_names@) == names_in(*ir, "invariants"@),
            strs(states@) == names_in(*ir, "states"@),
            strs(consts@) == names_in(*ir, "constants"@),
            forall|q: int| 0 <= q < i ==> (#[trigger] out@[q] is Verified ==> decl_rel(ds@[q], *ir)),
        decreases ds.len() - i,
    {
        let r = check_declaration(&ds[i], Ghost(*ir), invs, &inv_names, &states, &consts);
        out.push(r);
        i += 1;
    }
    Some(out)
}

} // verus!
