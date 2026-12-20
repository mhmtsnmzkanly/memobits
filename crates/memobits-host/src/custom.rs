//! Scalar callbacks for an explicitly registered application host.
use std::{collections::BTreeMap, sync::Arc};

pub const MODULE: &str = "memobits:custom";
pub const MAX_PARAMS: usize = 16;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    I32,
    I64,
    F32,
    F64,
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Value {
    I32(i32),
    I64(i64),
    F32(f32),
    F64(f64),
}

impl Value {
    pub fn kind(&self) -> Kind {
        match self {
            Self::I32(_) => Kind::I32,
            Self::I64(_) => Kind::I64,
            Self::F32(_) => Kind::F32,
            Self::F64(_) => Kind::F64,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Signature {
    pub params: Vec<Kind>,
    pub result: Option<Kind>,
}
type Callback = dyn Fn(&[Value]) -> Result<Option<Value>, String> + Send + Sync;

#[derive(Clone)]
pub struct Function {
    signature: Signature,
    callback: Arc<Callback>,
}

impl Function {
    pub fn signature(&self) -> &Signature {
        &self.signature
    }
    pub fn call(&self, args: &[Value]) -> Result<Option<Value>, String> {
        if !args
            .iter()
            .map(Value::kind)
            .eq(self.signature.params.iter().copied())
        {
            return Err("custom argument type mismatch".into());
        }
        let value =
            std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| (self.callback)(args)))
                .map_err(|_| "custom callback panicked")??;
        if value.as_ref().map(Value::kind) != self.signature.result {
            return Err("custom result type mismatch".into());
        }
        Ok(value)
    }
}

#[derive(Clone, Default)]
pub struct Registry(BTreeMap<String, Function>);

pub fn valid_name(name: &str) -> bool {
    (1..=128).contains(&name.len())
        && !matches!(name, "granted" | "console_granted" | "Permission" | "_")
        && name
            .bytes()
            .enumerate()
            .all(|(i, b)| b == b'_' || b.is_ascii_alphabetic() || (i != 0 && b.is_ascii_digit()))
}

impl Registry {
    pub fn register(
        &mut self,
        name: &str,
        params: &[Kind],
        result: Option<Kind>,
        callback: impl Fn(&[Value]) -> Result<Option<Value>, String> + Send + Sync + 'static,
    ) -> Result<(), String> {
        if !valid_name(name) || params.len() > MAX_PARAMS {
            return Err(format!("invalid custom signature for '{name}'"));
        }
        if self.0.contains_key(name) {
            return Err(format!("duplicate custom function '{name}'"));
        }
        self.0.insert(
            name.into(),
            Function {
                signature: Signature {
                    params: params.to_vec(),
                    result,
                },
                callback: Arc::new(callback),
            },
        );
        Ok(())
    }
    pub fn get(&self, name: &str) -> Option<&Function> {
        self.0.get(name)
    }
    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn registry_checks_names_arity_and_both_sides_of_calls() {
        let mut r = Registry::default();
        for name in ["", "granted", "x::y", "3rd", "Permission"] {
            assert!(r.register(name, &[], None, |_| Ok(None)).is_err());
        }
        assert!(r
            .register("many", &[Kind::I32; MAX_PARAMS + 1], None, |_| Ok(None))
            .is_err());
        r.register("echo", &[Kind::I64], Some(Kind::I64), |args| {
            Ok(Some(args[0]))
        })
        .unwrap();
        assert!(r.register("echo", &[], None, |_| Ok(None)).is_err());
        let f = r.get("echo").unwrap();
        assert!(f.call(&[Value::I32(1)]).is_err());
        assert_eq!(f.call(&[Value::I64(42)]), Ok(Some(Value::I64(42))));
        r.register("bad", &[], None, |_| Ok(Some(Value::I32(42))))
            .unwrap();
        assert!(r.get("bad").unwrap().call(&[]).is_err());
    }
}
