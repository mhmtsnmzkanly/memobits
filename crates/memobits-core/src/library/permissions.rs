//! Console policy expressed in the same checked operations as other Core methods.
use super::*;

pub const QUERY: &str = "\0console:console_granted";

pub fn query() -> Vec<Step> {
    vec![Result(Var(QUERY).invoke([]).binary("==", Number(1)))]
}

pub fn checked_call(raw: &str, argument: Option<(&str, bool)>, unit: bool) -> Vec<Step> {
    let denied = Var(QUERY).invoke([]).binary("==", Number(0));
    let error = Value::Record(ty("Permission"), vec![("code", Number(1))]);
    let mut body = vec![guard(denied, Var("\0prelude:Err").invoke([error]))];
    let operation = Value::Binding(raw.into());
    let call = match argument {
        None => operation.invoke([]),
        Some((name, share)) => {
            let v = Value::Binding(name.into());
            operation.invoke([if share { v.call("share", []) } else { v }])
        }
    };
    let result = if unit {
        body.push(Eval(call));
        Value::Unit
    } else {
        body.push(bind("\0console:answer", call));
        Var("\0console:answer")
    };
    body.push(Result(Var("\0prelude:Ok").invoke([result])));
    body
}
