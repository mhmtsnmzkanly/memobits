//! Provider policy expressed in the same checked operations as other Core methods.
use super::*;

pub const QUERY: &str = "\0host:granted";

pub fn query() -> Vec<Step> {
    vec![Result(Var(QUERY).invoke([]).binary("==", Number(1)))]
}

pub fn checked_call<'a>(
    raw: &str,
    arguments: impl Iterator<Item = (&'a str, bool)>,
    unit: bool,
) -> Vec<Step> {
    let denied = Var(QUERY).invoke([]).binary("==", Number(0));
    let error = Value::Record(ty("Permission"), vec![("code", Number(1))]);
    let mut body = vec![guard(denied, Var("\0prelude:Err").invoke([error]))];
    let operation = Value::Binding(raw.into());
    let args = arguments
        .map(|(name, share)| {
            let v = Value::Binding(name.into());
            if share {
                v.call("share", [])
            } else {
                v
            }
        })
        .collect();
    let call = Value::Call(Box::new(operation), args, None);
    let result = if unit {
        body.push(Eval(call));
        Value::Unit
    } else {
        body.push(bind("\0host:answer", call));
        Var("\0host:answer")
    };
    body.push(Result(Var("\0prelude:Ok").invoke([result])));
    body
}
