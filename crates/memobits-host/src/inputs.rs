//! Process inputs are immutable snapshots. Guest keys never reach the OS.
use crate::files::{Outputs, Snapshot, READ, WRITE};
use std::sync::Arc;

use crate::http::{Client, Provider, MODULE as HTTP};
pub const ARGS: &str = "memobits:args";
pub const ENV: &str = "memobits:env";

#[derive(Clone, Default)]
pub enum Access<T> {
    #[default]
    Absent,
    Denied,
    Granted(T),
}

impl<T> Access<T> {
    pub fn decision(&self) -> Option<bool> {
        match self {
            Self::Absent => None,
            Self::Denied => Some(false),
            Self::Granted(_) => Some(true),
        }
    }

    pub(crate) fn get(&self) -> Result<&T, &'static str> {
        match self {
            Self::Granted(value) => Ok(value),
            _ => Err("process input permission denied"),
        }
    }
}

#[derive(Clone, Default)]
pub struct Inputs {
    pub http: Access<Provider>,
    pub args: Access<Arc<[Arc<str>]>>,
    pub env: Access<Snapshot>,
    pub reads: Access<Snapshot>,
    pub writes: Access<Arc<Outputs>>,
}

impl Inputs {
    pub fn decision(&self, module: &str) -> Option<bool> {
        match module {
            HTTP => self.http.decision(),
            ARGS => self.args.decision(),
            ENV => self.env.decision(),
            READ => self.reads.decision(),
            WRITE => self.writes.decision(),
            _ => None,
        }
    }

    pub fn accepts(&self, module: &str, name: &str, params: usize, results: usize) -> bool {
        if self.decision(module).is_none() {
            return false;
        }
        matches!(
            (module, name, params, results),
            (_, "granted", 0, 1)
                | (HTTP, "start" | "poll" | "close" | "body_len", 1, 1)
                | (HTTP, "body_copy", 3, 0)
                | (ARGS, "count", 0, 1)
                | (ARGS, "get_len", 1, 1)
                | (ARGS, "get_copy", 3, 0)
                | (ENV | READ, "get_len", 2, 1)
                | (ENV | READ, "get_copy", 4, 0)
                | (WRITE, "create" | "move" | "rename", 4, 1)
                | (WRITE, "delete", 2, 1)
        )
    }

    pub fn count(&self) -> Result<i32, &'static str> {
        i32::try_from(self.args.get()?.len()).map_err(|_| "too many arguments")
    }

    pub fn http_session(&self) -> Option<Client> {
        self.http.get().ok().map(Provider::session)
    }
    pub fn indexed(
        &self,
        module: &str,
        client: Option<&Client>,
        index: i32,
    ) -> Result<Option<Arc<str>>, &'static str> {
        match module {
            HTTP => client.ok_or("HTTP permission denied")?.body(index as u32),
            ARGS => self.argument(index),
            _ => Err("invalid indexed service"),
        }
    }
    pub fn argument(&self, index: i32) -> Result<Option<Arc<str>>, &'static str> {
        Ok(self.args.get()?.get(index as u32 as usize).cloned())
    }

    pub fn variable(
        &self,
        memory: &[u8],
        ptr: i32,
        len: i32,
    ) -> Result<Option<Arc<str>>, &'static str> {
        self.lookup(ENV, memory, ptr, len)
    }

    pub fn lookup(
        &self,
        module: &str,
        memory: &[u8],
        ptr: i32,
        len: i32,
    ) -> Result<Option<Arc<str>>, &'static str> {
        let values = match module {
            READ => self.reads.get()?,
            ENV => self.env.get()?,
            _ => return Err("unknown input module"),
        };
        if module == READ && len as u32 as usize > crate::files::MAX_KEY {
            return Ok(None);
        }
        Ok(values.get(text(memory, ptr, len)?).cloned())
    }
}
pub(crate) fn text(memory: &[u8], ptr: i32, len: i32) -> Result<&str, &'static str> {
    let end = (ptr as u32)
        .checked_add(len as u32)
        .ok_or("input text range overflow")?;
    let key = memory
        .get(ptr as u32 as usize..end as usize)
        .ok_or("input text out of bounds")?;
    std::str::from_utf8(key).map_err(|_| "invalid UTF-8 input text")
}

/// Repeating the lookup keeps nested calls independent across linked modules.
pub fn length(value: Option<Arc<str>>) -> Result<i32, &'static str> {
    value.map_or(Ok(-1), |s| {
        i32::try_from(s.len()).map_err(|_| "input value too large")
    })
}

pub fn copy(
    value: Option<Arc<str>>,
    memory: &mut [u8],
    ptr: i32,
    len: i32,
) -> Result<(), &'static str> {
    let value = value.ok_or("missing input value")?;
    if value.len() != len as u32 as usize {
        return Err("input length mismatch");
    }
    let end = (ptr as u32)
        .checked_add(len as u32)
        .ok_or("input destination overflow")?;
    memory
        .get_mut(ptr as u32 as usize..end as usize)
        .ok_or("input destination out of bounds")?
        .copy_from_slice(value.as_bytes());
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::BTreeMap;
    #[test]
    fn empty_missing_and_unauthorized_inputs_are_distinct() {
        let mut inputs = Inputs {
            args: Access::Granted(vec![Arc::from("")].into()),
            env: Access::Denied,
            ..Inputs::default()
        };
        assert_eq!(inputs.argument(0).unwrap().as_deref(), Some(""));
        assert_eq!(inputs.argument(-1).unwrap(), None);
        assert_eq!(
            inputs.lookup(ENV, &[], -1, 1).unwrap_err(),
            "process input permission denied"
        );
        inputs.env = Access::Granted(Arc::new(BTreeMap::from([("KEY".into(), Arc::from("é"))])));
        assert_eq!(
            inputs.lookup(ENV, b"_KEY", 1, 3).unwrap().as_deref(),
            Some("é")
        );
        assert_eq!(inputs.lookup(ENV, b"key", 0, 3).unwrap(), None);
        assert!(inputs.lookup(ENV, &[255], 0, 1).is_err());
        assert!(inputs.lookup(ENV, &[], -1, 2).is_err());
    }

    #[test]
    fn copies_are_independent_and_bounds_checked() {
        let mut data = [42; 2];
        let first = Some(Arc::from("é"));
        assert_eq!(length(first.clone()), Ok(2));
        assert_eq!(length(Some(Arc::from(""))), Ok(0));
        assert_eq!(length(None), Ok(-1));
        assert!(copy(first.clone(), &mut data, 1, 2).is_err());
        assert!(copy(first.clone(), &mut data, 0, 1).is_err());
        assert!(copy(None, &mut data, 0, 0).is_err());
        assert_eq!(data, [42; 2]);
        copy(first, &mut data, 0, 2).unwrap();
        assert_eq!(&data, "é".as_bytes());
    }
}
