//! Preflight the exact version and shape of every component interface.
use super::*;
use memobits_host::{
    http, inputs, samples,
    wit::{self, Operation, ValueType},
};
use wasmtime::component::{
    types::{ComponentItem, Type},
    Val,
};

use memobits_host::{custom, files};
pub(super) enum Binding {
    Builtin(&'static Operation),
    Callback(String, Option<custom::Function>),
}

fn matches_type(kind: ValueType, actual: &Type) -> bool {
    match kind {
        ValueType::S32 => *actual == Type::S32,
        ValueType::U32 => *actual == Type::U32,
        ValueType::S64 => *actual == Type::S64,
        ValueType::Text => *actual == Type::String,
        ValueType::Bytes => matches!(actual,Type::List(list) if list.ty()==Type::U8),
        ValueType::Line => {
            matches!(actual,Type::Option(opt) if matches_type(ValueType::Bytes,&opt.ty()))
        }
    }
}

fn callback_kind(ty: Type) -> Option<custom::Kind> {
    Some(match ty {
        Type::S32 => custom::Kind::I32,
        Type::S64 => custom::Kind::I64,
        Type::Float32 => custom::Kind::F32,
        Type::Float64 => custom::Kind::F64,
        _ => return None,
    })
}

fn callback_name(member: &str) -> Option<String> {
    let encoded = member.strip_prefix("call-x")?;
    if encoded.len() > 256 || !encoded.len().is_multiple_of(2) || !encoded.is_ascii() {
        return None;
    }
    let bytes = (0..encoded.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&encoded[i..i + 2], 16).ok())
        .collect::<Option<Vec<_>>>()?;
    let name = String::from_utf8(bytes).ok()?;
    (custom::valid_name(&name) && wit::callback_name(&name) == member).then_some(name)
}

pub(super) fn callback(
    function: Option<&custom::Function>,
    args: &[Val],
    results: &mut [Val],
) -> wasmtime::Result<()> {
    let function = function.ok_or_else(|| wasmtime::Error::msg("custom permission denied"))?;
    let values = args
        .iter()
        .map(|v| {
            Ok(match v {
                Val::S32(n) => custom::Value::I32(*n),
                Val::S64(n) => custom::Value::I64(*n),
                Val::Float32(n) => custom::Value::F32(*n),
                Val::Float64(n) => custom::Value::F64(*n),
                _ => return Err(wasmtime::Error::msg("invalid callback argument")),
            })
        })
        .collect::<wasmtime::Result<Vec<_>>>()?;
    if let Some(value) = function.call(&values).map_err(wasmtime::Error::msg)? {
        results[0] = match value {
            custom::Value::I32(n) => Val::S32(n),
            custom::Value::I64(n) => Val::S64(n),
            custom::Value::F32(n) => Val::Float32(n),
            custom::Value::F64(n) => Val::Float64(n),
        };
    }
    Ok(())
}

fn decision(op: &Operation, host: &Host) -> Option<bool> {
    match op.module {
        console::MODULE => console::accepts_import(
            &host.capabilities,
            op.name,
            op.core_arity(),
            usize::from(op.result.is_some() && op.result != Some(ValueType::Text)),
        )
        .then(|| !host.capabilities.contains(&HostCapability::ConsoleDenied)),
        samples::WALL | samples::MONOTONIC | samples::RANDOM => host.samples.decision(op.module),
        custom::MODULE => host.custom.decision(),
        _ => host.inputs.decision(op.module),
    }
}

pub(super) fn check(
    name: &str,
    item: ComponentItem,
    engine: &wasmtime::Engine,
    host: &Host,
) -> Result<Vec<Binding>, RunError> {
    let invalid = || RunError::UnsupportedImport {
        module: "component".into(),
        name: name.into(),
    };
    let ComponentItem::ComponentInstance(interface) = item else {
        return Err(invalid());
    };
    let mut functions = Vec::new();
    for (member, item) in interface.exports(engine) {
        let ComponentItem::ComponentFunc(func) = item else {
            return Err(invalid());
        };
        if name == wit::CUSTOM_INTERFACE && member != "granted" {
            let key = callback_name(member).ok_or_else(invalid)?;
            if func.params().len() > custom::MAX_PARAMS || func.results().len() > 1 {
                return Err(invalid());
            }
            let signature = custom::Signature {
                params: func
                    .params()
                    .map(|(_, t)| callback_kind(t))
                    .collect::<Option<_>>()
                    .ok_or_else(invalid)?,
                result: func
                    .results()
                    .next()
                    .map(|t| callback_kind(t).ok_or_else(invalid))
                    .transpose()?,
            };
            let function = match &host.custom {
                inputs::Access::Granted(registry) => Some(
                    registry
                        .get(&key)
                        .filter(|f| f.signature() == &signature)
                        .ok_or_else(invalid)?
                        .clone(),
                ),
                inputs::Access::Denied => None,
                inputs::Access::Absent => return Err(invalid()),
            };
            functions.push(Binding::Callback(member.to_owned(), function));
            continue;
        }
        let op = wit::from_component(name, member).ok_or_else(invalid)?;
        if decision(op, host).is_none()
            || func.params().len() != op.parameters().count()
            || !func
                .params()
                .zip(op.parameters())
                .all(|((_, actual), (_, expected))| matches_type(expected, &actual))
            || func.results().len() != op.result.iter().count()
            || !func
                .results()
                .zip(op.result)
                .all(|(actual, expected)| matches_type(expected, &actual))
        {
            return Err(invalid());
        }
        functions.push(Binding::Builtin(op));
    }
    if functions.is_empty() {
        return Err(invalid());
    }
    Ok(functions)
}

fn input_result(op: &Operation, value: Option<std::sync::Arc<str>>) -> wasmtime::Result<Val> {
    if op.indirect() {
        Ok(Val::String(
            value
                .ok_or_else(|| wasmtime::Error::msg("missing host input"))?
                .to_string(),
        ))
    } else {
        Ok(Val::S32(
            inputs::length(value).map_err(wasmtime::Error::msg)?,
        ))
    }
}

pub(super) fn invoke(
    host: &Host,
    session: Option<&http::Client>,
    line: &std::sync::Mutex<Option<String>>,
    op: &Operation,
    params: &[Val],
    results: &mut [Val],
) -> wasmtime::Result<()> {
    let granted = decision(op, host) == Some(true);
    if matches!(op.name, "granted" | "console_granted") {
        results[0] = Val::U32(u32::from(granted));
        return Ok(());
    }
    if !granted {
        return Err(wasmtime::Error::msg(format!(
            "{} permission denied",
            op.module
        )));
    }
    match (op.module, op.name, params) {
        (console::MODULE, "write_str" | "write_error", [Val::String(text)]) => {
            let write = if op.name == "write_str" {
                console::write_str
            } else {
                console::write_error
            };
            write(text.as_bytes(), 0, i32::try_from(text.len())?)?;
        }
        (console::MODULE, "write_bytes", [Val::List(bytes)]) => {
            let data = bytes
                .iter()
                .map(|v| match v {
                    Val::U8(b) => Ok(*b),
                    _ => Err(wasmtime::Error::msg("expected byte")),
                })
                .collect::<wasmtime::Result<Vec<_>>>()?;
            results[0] =
                Val::U32(console::write_bytes(&data, 0, i32::try_from(data.len())?)? as u32);
        }
        (console::MODULE, "read_into" | "read_line_into", [Val::U32(size)]) => {
            if *size > 16 * 1024 * 1024 {
                return Err(wasmtime::Error::msg("console buffer exceeds 16 MiB"));
            }
            let mut data = vec![0; *size as usize];
            let line = op.name == "read_line_into";
            let read = if line {
                console::read_line_into
            } else {
                console::read_into
            };
            let n = read(&mut data, 0, *size as i32)?;
            data.truncate(n.max(0) as usize);
            let value = Val::List(data.into_iter().map(Val::U8).collect());
            results[0] = if line {
                Val::Option((n >= 0).then(|| Box::new(value)))
            } else {
                value
            };
        }
        (console::MODULE, "read_line_len", []) => {
            *line.lock().unwrap() = None;
            let pending = console::PendingLine::default();
            let n = pending.read()?;
            if n >= 0 {
                let mut data = Vec::new();
                data.try_reserve_exact(n as usize)?;
                data.resize(n as usize, 0);
                pending.copy(&mut data, 0, n)?;
                *line.lock().unwrap() = Some(String::from_utf8(data)?);
            }
            results[0] = Val::S32(n);
        }
        (console::MODULE, "read_line_copy", []) => {
            results[0] = Val::String(
                line.lock()
                    .unwrap()
                    .take()
                    .ok_or_else(|| wasmtime::Error::msg("no pending line"))?,
            );
        }
        (
            inputs::ARGS | http::MODULE,
            "get_len" | "body_len" | "get_copy" | "body_copy",
            [Val::U32(id)],
        ) => {
            let value = host
                .inputs
                .indexed(op.module, session, *id as i32)
                .map_err(wasmtime::Error::msg)?;
            results[0] = input_result(op, value)?;
        }
        (inputs::ENV | files::READ, "get_len" | "get_copy", [Val::String(key)]) => {
            let value = host
                .inputs
                .lookup(op.module, key.as_bytes(), 0, i32::try_from(key.len())?)
                .map_err(wasmtime::Error::msg)?;
            results[0] = input_result(op, value)?;
        }
        (files::WRITE, _, [Val::String(key), ..]) => {
            let other = match params.get(1) {
                Some(Val::String(v)) => v.as_str(),
                _ => "",
            };
            let mut data = key.as_bytes().to_vec();
            data.extend_from_slice(other.as_bytes());
            let n = i32::try_from(key.len())?;
            let m = i32::try_from(other.len())?;
            let writes = &host.inputs.writes;
            let status = if op.name == "create" {
                files::create(writes, &data, 0, n, n, m)
            } else {
                files::change(writes, op.name, &data, (0, n), (n, m))
            };
            results[0] = Val::U32(status.map_err(wasmtime::Error::msg)? as u32);
        }
        (console::MODULE, "write_i32", [Val::S32(n)]) => console::write_i32(*n),
        (console::MODULE, "write_scalar", [Val::U32(n)]) => console::write_scalar(*n)?,
        (console::MODULE, "read_scalar", []) => results[0] = Val::U32(console::read_scalar()?),
        (console::MODULE, "write_byte", [Val::U32(n)]) => console::write_byte(*n)?,
        (console::MODULE, "flush", [Val::U32(n)]) => console::flush(*n)?,
        (console::MODULE, "is_terminal", [Val::U32(n)]) => {
            results[0] = Val::U32(console::is_terminal(*n)? as u32)
        }
        (inputs::ARGS, "count", []) => {
            results[0] = Val::U32(host.inputs.count().map_err(wasmtime::Error::msg)? as u32)
        }
        (samples::WALL, "unix_ms", []) => {
            results[0] = Val::S64(host.samples.wall.sample().map_err(wasmtime::Error::msg)?)
        }
        (samples::MONOTONIC, "elapsed_ns", []) => {
            results[0] = Val::S64(
                host.samples
                    .monotonic
                    .sample()
                    .map_err(wasmtime::Error::msg)?,
            )
        }
        (samples::RANDOM, "next_u32", []) => {
            results[0] = Val::U32(host.samples.random.sample().map_err(wasmtime::Error::msg)?)
        }
        (http::MODULE, action, [Val::U32(id)]) => {
            let client = session.ok_or_else(|| wasmtime::Error::msg("HTTP unavailable"))?;
            results[0] = Val::U32(
                match action {
                    "start" => client.start(*id),
                    "poll" => client.poll(*id),
                    "close" => client.close(*id),
                    _ => Err("unknown HTTP operation"),
                }
                .map_err(wasmtime::Error::msg)?,
            );
        }
        _ => return Err(wasmtime::Error::msg("unsupported component operation")),
    }
    Ok(())
}

#[test]
fn denied_component_services_expose_only_grant_queries() {
    use memobits_host::inputs::{Access, Inputs};
    let denied = Host {
        capabilities: vec![HostCapability::ConsoleDenied],
        inputs: Inputs {
            args: Access::Denied,
            env: Access::Denied,
            reads: Access::Denied,
            writes: Access::Denied,
            http: Access::Denied,
        },
        samples: samples::Samples::native(Some(false), Some(false), Some(false)),
        custom: Access::Denied,
    };
    for op in wit::OPERATIONS {
        assert_eq!(decision(op, &Host::default()), None, "{op:?}");
        assert_eq!(decision(op, &denied), Some(false), "{op:?}");
        let mut results = [Val::U32(1)];
        // No argument may be inspected before the grant check.
        let result = invoke(&denied, None, &Default::default(), op, &[], &mut results);
        if matches!(op.name, "granted" | "console_granted") {
            result.unwrap();
            assert!(matches!(results[0], Val::U32(0)));
        } else {
            assert!(
                result
                    .unwrap_err()
                    .to_string()
                    .contains("permission denied"),
                "{op:?}"
            );
        }
    }
}
