//! Process inputs are immutable snapshots. Guest keys never reach the OS.
use std::{collections::BTreeMap, sync::Arc};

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

    fn get(&self) -> Result<&T, &'static str> {
        match self {
            Self::Granted(value) => Ok(value),
            _ => Err("process input permission denied"),
        }
    }
}

#[derive(Clone, Default)]
pub struct Inputs {
    pub args: Access<Arc<[Arc<str>]>>,
    pub env: Access<Arc<BTreeMap<String, Arc<str>>>>,
}

impl Inputs {
    pub fn accepts(&self, module: &str, name: &str, params: usize, results: usize) -> bool {
        match module {
            ARGS if self.args.decision().is_some() => matches!(
                (name, params, results),
                ("granted" | "count", 0, 1) | ("get_len", 1, 1) | ("get_copy", 3, 0)
            ),
            ENV if self.env.decision().is_some() => matches!(
                (name, params, results),
                ("granted", 0, 1) | ("get_len", 2, 1) | ("get_copy", 4, 0)
            ),
            _ => false,
        }
    }

    pub fn count(&self) -> Result<i32, &'static str> {
        i32::try_from(self.args.get()?.len()).map_err(|_| "too many arguments")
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
        let values = self.env.get()?;
        let end = (ptr as u32)
            .checked_add(len as u32)
            .ok_or("environment key range overflow")?;
        let key = memory
            .get(ptr as u32 as usize..end as usize)
            .ok_or("environment key out of bounds")?;
        let key = std::str::from_utf8(key).map_err(|_| "invalid UTF-8 environment key")?;
        Ok(values.get(key).cloned())
    }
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
    #[test]
    fn empty_missing_and_unauthorized_inputs_are_distinct() {
        let mut inputs = Inputs {
            args: Access::Granted(vec![Arc::from("")].into()),
            env: Access::Denied,
        };
        assert_eq!(inputs.argument(0).unwrap().as_deref(), Some(""));
        assert_eq!(inputs.argument(-1).unwrap(), None);
        assert_eq!(
            inputs.variable(&[], -1, 1).unwrap_err(),
            "process input permission denied"
        );
        inputs.env = Access::Granted(Arc::new(BTreeMap::from([("KEY".into(), Arc::from("é"))])));
        assert_eq!(
            inputs.variable(b"_KEY", 1, 3).unwrap().as_deref(),
            Some("é")
        );
        assert_eq!(inputs.variable(b"key", 0, 3).unwrap(), None);
        assert!(inputs.variable(&[255], 0, 1).is_err());
        assert!(inputs.variable(&[], -1, 2).is_err());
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
