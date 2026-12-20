//! Adapt optional console declarations before name and type checking.
//! Only the generated wrapper can name the private raw import. The backend
//! still checks the raw signature against the same table as a required import.
use memobits_core::library::permissions::{checked_call, query, QUERY};
use memobits_diagnostics::{Diagnostic, SourceId};
use memobits_syntax::{
    core_body, Access, Block, Item, ItemKind, Module, Type, TypeArgument, TypeDefinition,
};

pub const RAW_CONSOLE: &str = "\0host:";
pub fn operation_name<'a>(module: &str, name: &'a str) -> &'a str {
    if name == QUERY && crate::provider(module).is_none_or(|p| p.capability == "console") {
        return "console_granted";
    }
    name.strip_prefix(RAW_CONSOLE).unwrap_or(name)
}

pub(crate) fn install(
    id: SourceId,
    module: &mut Module,
    optional: bool,
    service: Option<&str>,
) -> Result<(), Diagnostic> {
    let provider = service.is_some();
    let original = module.items.len();
    let span = memobits_diagnostics::Span {
        source: id,
        start: 0,
        end: 0,
    };
    let scalar = |name: &str| Type {
        span,
        path: vec![name.into()],
        arguments: vec![],
    };
    let function = |name: &str, result: &str, external: bool, body: Block| Item {
        span,
        kind: ItemKind::Function {
            public: provider && !external,
            external,
            name: name.into(),
            body,
            result: Some(scalar(result)),
            constant: false,
            test: false,
            parameters: vec![],
            bounds: vec![],
            generic_parameters: vec![],
            return_source: None,
            default_result: None,
        },
    };
    module
        .items
        .push(function(QUERY, "u32", true, core_body(span, vec![])));
    if !provider {
        let imported = module.items.iter().any(|item| {
            matches!(&item.kind, ItemKind::Use { path, alias, .. }
                if path == &["host", "console", "Permission"]
                    && alias.as_deref().is_none_or(|name| name == "Permission"))
        });
        if !imported {
            // Legacy declarations and provider calls must return the same nominal error.
            module.items.push(Item {
                span,
                kind: ItemKind::Use {
                    public: false,
                    path: vec!["host".into(), "console".into(), "Permission".into()],
                    alias: None,
                    group: vec![],
                },
            });
        }
    } else {
        module.items.push(Item {
            span,
            kind: ItemKind::Type {
                public: provider,
                name: "Permission".into(),
                generic_parameters: vec![],
                bounds: vec![],
                definition: TypeDefinition::Struct(vec![]),
                base: Some(scalar("Error")),
            },
        });
        module.items.push(function(
            &format!("Permission::{}", service.unwrap_or("console")),
            "bool",
            false,
            core_body(span, query()),
        ));
    }
    for item in &module.items[..original] {
        if matches!(&item.kind, ItemKind::Function{external:true,name,..} if name=="console_granted")
        {
            return Err(crate::error(
                4,
                "console_granted is internal; use Permission::console()".into(),
                Some(item.span),
            ));
        }
    }
    if optional {
        // Do not expose a half-rewritten module to diagnostic recovery.
        let mut wrappers = Vec::new();
        let mut seen = std::collections::BTreeSet::new();
        for (index, item) in module.items[..original].iter().enumerate() {
            if !matches!(item.kind, ItemKind::Function { external: true, .. }) {
                continue;
            }
            let mut raw = item.clone();
            let ItemKind::Function {
                name,
                parameters,
                result,
                ..
            } = &item.kind
            else {
                continue;
            };
            if !seen.insert(name.clone()) {
                return Err(crate::error(
                    4,
                    format!("duplicate console declaration '{name}'"),
                    Some(item.span),
                ));
            }
            let invalid = || {
                crate::error(4,format!("optional console function '{name}' must return its usual result followed by '! Permission'"),Some(item.span))
            };
            let outcome = result
                .as_ref()
                .filter(|ty| ty.path == ["!"])
                .ok_or_else(invalid)?;
            let [TypeArgument::Type(value), TypeArgument::Type(error)] =
                outcome.arguments.as_slice()
            else {
                return Err(invalid());
            };
            if error.path != ["Permission"]
                || !error.arguments.is_empty()
                || (service.is_none() && parameters.len() > 1)
            {
                return Err(invalid());
            }
            let unit = value.path == ["\0tuple"] && value.arguments.is_empty();
            let ItemKind::Function {
                public,
                name: raw_name,
                result: raw_result,
                ..
            } = &mut raw.kind
            else {
                unreachable!()
            };
            *public = false;
            *raw_name = format!("{RAW_CONSOLE}{name}");
            *raw_result = (!unit).then(|| value.clone());
            let arg = parameters
                .iter()
                .map(|p| (p.name.as_str(), p.access == Access::Share));
            let checked = core_body(item.span, checked_call(raw_name, arg, unit));
            wrappers.push((index, checked, raw));
        }
        for (index, checked, raw) in wrappers {
            let ItemKind::Function { body, external, .. } = &mut module.items[index].kind else {
                unreachable!()
            };
            *body = checked;
            *external = false;
            module.items.push(raw);
        }
    }
    Ok(())
}

/// Construct typed declarations directly from the same signatures as the ABI checker.
pub(crate) fn provider_module(
    service: &memobits_core::host::Provider,
    id: SourceId,
    alloc: bool,
    host: Option<&memobits_project::Host>,
    optional: bool,
) -> (String, memobits_syntax::ParseResult) {
    use memobits_core::host::HostValueType::*;
    use memobits_syntax::Parameter;
    let mut text = std::string::String::new();
    let mut items = Vec::new();
    for (name, params, output) in service
        .api(alloc)
        .chain(host.into_iter().flat_map(|h| h.custom_api(service)))
    {
        let start = text.len();
        text.push_str(name);
        let span = memobits_diagnostics::Span {
            source: id,
            start,
            end: text.len(),
        };
        text.push('\n');
        let ty = |name: &str, args: Vec<Type>| Type {
            span,
            path: vec![name.into()],
            arguments: args.into_iter().map(TypeArgument::Type).collect(),
        };
        let scalar = |name| ty(name, vec![]);
        let parameters = params
            .iter()
            .enumerate()
            .map(|(index, param)| Parameter {
                span,
                mutable: false,
                name: if params.len() == 1 {
                    "value".into()
                } else {
                    format!("value{index}")
                },
                default: None,
                access: if *param == String {
                    Access::Borrow
                } else {
                    Access::Owned
                },
                ty: scalar(match param {
                    I32 => "i32",
                    I64 => "i64",
                    F32 => "f32",
                    F64 => "f64",
                    U32 => "u32",
                    String => "string",
                    _ => unreachable!(),
                }),
            })
            .collect();
        let result = match output {
            Unit => None,
            I32 => Some(scalar("i32")),
            F32 => Some(scalar("f32")),
            F64 => Some(scalar("f64")),
            U32 => Some(scalar("u32")),
            I64 => Some(scalar("i64")),
            OptionString => Some(ty("?", vec![scalar("string")])),
            _ => unreachable!(),
        };
        let result = if optional {
            Some(ty(
                "!",
                vec![
                    result.unwrap_or_else(|| scalar("\0tuple")),
                    scalar("Permission"),
                ],
            ))
        } else {
            result
        };
        items.push(Item {
            span,
            kind: ItemKind::Function {
                public: true,
                constant: false,
                external: true,
                test: false,
                name: name.into(),
                generic_parameters: vec![],
                bounds: vec![],
                parameters,
                result,
                return_source: None,
                default_result: None,
                body: Block {
                    span,
                    statements: vec![],
                    tail: None,
                },
            },
        });
    }
    if service.capability == "console" {
        let mut source = std::string::String::new();
        for signature in memobits_core::host::CONSOLE
            .iter()
            .filter(|s| s.operation.is_buffer_io())
        {
            let access = if signature.operation.is_sized_read() {
                "share"
            } else {
                "borrow"
            };
            let result = if signature.result == I32 {
                "i32"
            } else {
                "u32"
            };
            let error = if optional { " ! Permission" } else { "" };
            source.push_str(&format!(
                "pub fn {}<const N: u32>(buffer: {access} array<u8, N>) -> {result}{error} {{}}\n",
                signature.name
            ));
        }
        let mut parsed = memobits_syntax::parse(id, &source);
        assert!(parsed.diagnostics.is_empty(), "invalid buffer signatures");
        for item in &mut parsed.module.items {
            if let ItemKind::Function { external, .. } = &mut item.kind {
                *external = true;
            }
        }
        items.extend(parsed.module.items);
        text.push_str(&source);
    }
    let mut module = Module { items };
    let mut diagnostics = vec![];
    if let Err(d) = install(id, &mut module, optional, Some(service.capability)) {
        diagnostics.push(d);
    }
    (
        text,
        memobits_syntax::ParseResult {
            module,
            diagnostics,
            warnings: vec![],
            loop_labels: vec![],
        },
    )
}

pub(crate) fn cli_source(module: &str, host: &memobits_project::Host, alloc: bool) -> String {
    use std::fmt::Write;
    let mut text = String::new();
    for service in crate::PROVIDERS
        .iter()
        .filter(|p| p.cli_module() == module && host.requests(p.capability))
    {
        let path = service.path;
        let permission = permission_type(service.capability);
        writeln!(text, "pub use {path}::Permission as {permission};").unwrap();
        writeln!(
            text,
            "pub fn check_{}() -> bool {{ {path}::Permission::{}() }}",
            service.capability, service.capability
        )
        .unwrap();
        for (name, _, _) in service.api(alloc).chain(host.custom_api(service)) {
            let alias = if service.capability == "fs_read" && name == "get" {
                "read"
            } else {
                name
            };
            writeln!(text, "pub use {path}::{name} as {alias};").unwrap();
        }
        if service.capability == "console" {
            text.push_str("pub use host::console::{read_into, read_line_into, write_bytes};\n");
            text.push_str("pub use host::console::write_str as write;\npub use host::console::write_str as print;\n");
            text.push_str(memobits_core::host::cli_io_helpers(
                host.permissions.optional.iter().any(|s| s == "console"),
            ));
        }
    }
    text
}

pub(crate) fn permission_type(service: &str) -> &'static str {
    match service {
        "fs_read" => "ReadPermission",
        "fs_write" => "WritePermission",
        "wall" => "WallPermission",
        "monotonic" => "MonotonicPermission",
        _ => "Permission",
    }
}
