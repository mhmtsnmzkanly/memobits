//! Preflight the exact version and shape of every component interface.
use super::*;
use memobits_host::{
    http, inputs, samples,
    wit::{self, Operation, Scalar},
};
use wasmtime::component::{
    types::{ComponentItem, Type},
    Val,
};

fn ty(kind: Scalar) -> Type {
    match kind {
        Scalar::S32 => Type::S32,
        Scalar::U32 => Type::U32,
        Scalar::S64 => Type::S64,
    }
}

fn decision(op: &Operation, host: &Host) -> Option<bool> {
    match op.module {
        console::MODULE => console::accepts_import(
            &host.capabilities,
            op.name,
            usize::from(op.param.is_some()),
            usize::from(op.result.is_some()),
        )
        .then(|| !host.capabilities.contains(&HostCapability::ConsoleDenied)),
        samples::WALL | samples::MONOTONIC | samples::RANDOM => host.samples.decision(op.module),
        _ => host.inputs.decision(op.module),
    }
}

pub(super) fn check(
    name: &str,
    item: ComponentItem,
    engine: &wasmtime::Engine,
    host: &Host,
) -> Result<Vec<&'static Operation>, RunError> {
    let invalid = || RunError::UnsupportedImport {
        module: "component".into(),
        name: name.into(),
    };
    let ComponentItem::ComponentInstance(interface) = item else {
        return Err(invalid());
    };
    let mut functions = Vec::new();
    for (member, item) in interface.exports(engine) {
        let op = wit::from_component(name, member).ok_or_else(invalid)?;
        let ComponentItem::ComponentFunc(func) = item else {
            return Err(invalid());
        };
        if decision(op, host).is_none()
            || !func
                .params()
                .map(|(_, t)| t)
                .eq(op.param.into_iter().map(ty))
            || !func.results().eq(op.result.into_iter().map(ty))
        {
            return Err(invalid());
        }
        functions.push(op);
    }
    if functions.is_empty() {
        return Err(invalid());
    }
    Ok(functions)
}

pub(super) fn invoke(
    host: &Host,
    session: Option<&http::Client>,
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
        custom: Access::Absent,
    };
    for op in wit::OPERATIONS {
        assert_eq!(decision(op, &Host::default()), None, "{op:?}");
        assert_eq!(decision(op, &denied), Some(false), "{op:?}");
        let mut results = [Val::U32(1)];
        // No argument may be inspected before the grant check.
        let result = invoke(&denied, None, op, &[], &mut results);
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
