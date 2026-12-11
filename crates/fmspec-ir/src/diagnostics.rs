//! 中核の lowering と中核のIR検証が返す誤りを、IRの定義の名前と位置で説明する。

use crate::model::{invalid, LoadError, Names};
use crate::resolve::Constant;
use fmspec_core::kernel::eval::ErrKind;
use fmspec_core::kernel::typing::InvalidModel;
use fmspec_core::model::lower_error::{Fault, LowerError};
use fmspec_core::model::model_init::MAX_INITIAL_CANDIDATES;

/// 中核の lowering の失敗を、読み込みの誤りにする。
/// 型の誤りと未定義の参照は名前解決で報告するので、残るのは値の評価の失敗と、型の不正である。
pub(crate) fn lower_error(
    e: LowerError,
    names: &Names,
    constants: &[Constant],
    choice_paths: &[Vec<String>],
) -> LoadError {
    let internal = |path: &str| LoadError::Schema {
        path: path.to_string(),
        message: "internal error: the core lowering does not accept the expression".to_string(),
    };
    let too_deep = |path: &str| LoadError::Schema {
        path: path.to_string(),
        message: "the expression is too large (local variable bindings are nested too deeply)".to_string(),
    };
    let eval = |path: &str, k: ErrKind| LoadError::Schema {
        path: path.to_string(),
        message: format!("cannot evaluate the value ({k:?})"),
    };
    let budget = |path: &str| LoadError::Schema {
        path: path.to_string(),
        message: "the evaluation budget for function calls (nesting depth or number of calls) is exhausted".to_string(),
    };
    let reason = |r: InvalidModel| invalid(r, describe(&r, names));
    match e {
        LowerError::State(i) => reason(InvalidModel::StateType(i)),
        LowerError::Const(i, f) => {
            let path = format!("$.constants[{i}].value");
            match f {
                Fault::Lower => internal(&path),
                Fault::Depth => too_deep(&path),
                Fault::Budget => budget(&path),
                Fault::Eval(ErrKind::OutOfRange(x)) => LoadError::Schema {
                    message: format!("the value {x} of constant {:?} is outside its type", constants[i].name),
                    path,
                },
                Fault::Eval(k) => eval(&path, k),
            }
        }
        LowerError::Init(i, j, f) => {
            let path = &choice_paths[i][j];
            match f {
                Fault::Lower => internal(path),
                Fault::Depth => too_deep(path),
                Fault::Budget => budget(path),
                // 中核の InvalidModel::Initial は初期状態の添字だが、ここでは初期状態をまだ作っていない
                // （j は状態変数の中の候補の添字である）ので、定数と同じく、値の位置を示す形式の誤りとする。
                Fault::Eval(ErrKind::OutOfRange(x)) => LoadError::Schema {
                    message: format!(
                        "the initial value {x} of state variable {:?} is outside its type",
                        names.states.get(i).map(String::as_str).unwrap_or("?")
                    ),
                    path: path.clone(),
                },
                Fault::Eval(k) => eval(path, k),
            }
        }
        LowerError::InitCount => LoadError::Schema {
            path: "$.states".to_string(),
            message: format!("the combinations of initial value candidates exceed {MAX_INITIAL_CANDIDATES}"),
        },
        LowerError::Constraint(Fault::Lower) => internal("$.initial_constraint"),
        LowerError::Constraint(Fault::Depth) => too_deep("$.initial_constraint"),
        LowerError::Constraint(Fault::Budget) => budget("$.initial_constraint"),
        LowerError::Constraint(Fault::Eval(k)) => LoadError::Schema {
            path: "$.initial_constraint".to_string(),
            message: format!("cannot evaluate the initial condition ({k:?})"),
        },
        LowerError::NoInit => LoadError::Schema {
            path: "$.initial_constraint".to_string(),
            message: "no initial state satisfies the initial condition".to_string(),
        },
        LowerError::Args(a, d) => reason(InvalidModel::Domain(a, d)),
        LowerError::Guard(a) => reason(InvalidModel::Guard(a)),
        LowerError::Update(a, u) => reason(InvalidModel::Update(a, u)),
        LowerError::Output(a) => reason(InvalidModel::Output(a)),
        LowerError::Invariant(i) => reason(InvalidModel::Invariant(i)),
        LowerError::Contract(k) => reason(InvalidModel::Contract(k)),
        LowerError::Terminal => reason(InvalidModel::Terminal),
        LowerError::Type => LoadError::Schema {
            path: "$".to_string(),
            message: "internal error: fmspec-ir and the core type check disagree".to_string(),
        },
        LowerError::Depth => too_deep("$"),
        LowerError::Mapping(_) => internal("$"),
    }
}

/// 中核のIR検証が返した理由の添字（スロットと中核の更新）を、IRの定義の添字に戻す。
pub(crate) fn user_reason(reason: InvalidModel, names: &Names) -> InvalidModel {
    let update = |a: usize, k: usize| {
        names
            .actions
            .get(a)
            .and_then(|act| act.updates.get(k))
            .map(|o| o.update)
            .unwrap_or(k)
    };
    match reason {
        InvalidModel::StateType(i) => InvalidModel::StateType(names.state_of_slot(i).map(|(v, _)| v).unwrap_or(i)),
        InvalidModel::Domain(a, d) => InvalidModel::Domain(
            a,
            names
                .actions
                .get(a)
                .and_then(|act| act.arg_of_slot(d))
                .map(|(x, _)| x)
                .unwrap_or(d),
        ),
        InvalidModel::Update(a, k) => InvalidModel::Update(a, update(a, k)),
        InvalidModel::DuplicateUpdate(a, k) => InvalidModel::DuplicateUpdate(a, update(a, k)),
        other => other,
    }
}

pub(crate) fn describe(reason: &InvalidModel, names: &Names) -> String {
    let action = |a: &usize| names.actions[*a].name.as_str();
    match reason {
        InvalidModel::EmptyEnum(i) => format!("enum {:?} has no labels", names.enums[*i].name),
        InvalidModel::StateType(i) => {
            format!(
                "the type of state variable {:?} is invalid (an empty integer range or an undefined enum)",
                names.states.get(*i).map(String::as_str).unwrap_or("?")
            )
        }
        InvalidModel::NoInitial => "there is no initial state".to_string(),
        InvalidModel::Func(g) => format!(
            "the type, measure or body of function {:?} is invalid",
            names.functions.get(*g).map(String::as_str).unwrap_or("?")
        ),
        InvalidModel::Initial(_) => "an initial value is outside the type of its state variable".to_string(),
        InvalidModel::Params(a) => format!("the number of arguments of action {:?} is invalid", action(a)),
        InvalidModel::Domain(a, d) => {
            let act = &names.actions[*a];
            let name = act.arg_names().nth(*d).map(String::as_str).unwrap_or("?");
            format!(
                "the domain of argument {name:?} of action {:?} is invalid (an empty integer range or an undefined enum)",
                act.name
            )
        }
        InvalidModel::Guard(a) => {
            format!(
                "the guard of action {:?} is not a Bool expression or contains an undefined reference",
                action(a)
            )
        }
        InvalidModel::Update(a, u) => format!(
            "update #{} of action {:?} is invalid (the target is undefined, or the type of the expression does not match the target)",
            action(a),
            u + 1
        ),
        InvalidModel::DuplicateUpdate(a, u) => {
            format!(
                "update #{} of action {:?} assigns to the same state variable twice",
                action(a),
                u + 1
            )
        }
        InvalidModel::Output(a) => format!("the output type or expression of action {:?} is invalid", action(a)),
        InvalidModel::Invariant(i) => {
            format!(
                "invariant {:?} is not a Bool expression or contains an undefined reference",
                names.invariants[*i]
            )
        }
        InvalidModel::Contract(c) => {
            format!(
                "contract {:?} is not a Bool expression or contains an undefined reference",
                names.contracts[*c]
            )
        }
        InvalidModel::Terminal => "the terminal condition is not a Bool expression or contains an undefined reference".to_string(),
    }
}
