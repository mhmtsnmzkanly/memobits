//! Adapt optional console declarations before name and type checking.
//! Only the generated wrapper can name the private raw import. The backend
//! still checks the raw signature against the same table as a required import.
use memobits_diagnostics::{Diagnostic, SourceId};
use memobits_syntax::{Access, ExprKind, ItemKind, Module, StatementKind, TypeArgument};

pub const RAW_CONSOLE: &str = "\0console:";

const QUERY: &str = "\0console:console_granted";

fn bind_call(call: &mut memobits_syntax::Expr, name: &str) {
    let ExprKind::Call { callee, .. } = &mut call.kind else {
        unreachable!("permission template call")
    };
    callee.kind = ExprKind::Path(vec![name.to_owned()]);
}

fn bind_query(condition: &mut memobits_syntax::Expr) {
    let ExprKind::Binary { left, .. } = &mut condition.kind else {
        unreachable!("permission template comparison")
    };
    bind_call(left, QUERY);
}

pub(crate) fn install(id: SourceId, module: &mut Module, optional: bool) -> Result<(), Diagnostic> {
    let mut api = memobits_syntax::parse(
        id,
        "
        extern fn console_granted() -> u32;
        type Permission: Error {} extend {
            fn console() -> bool { console_granted() == 1 }
        }
    ",
    );
    debug_assert!(api.diagnostics.is_empty(), "{:?}", api.diagnostics);
    for item in &mut api.module.items {
        if let ItemKind::Function {
            name,
            external,
            body,
            ..
        } = &mut item.kind
        {
            if *external {
                *name = QUERY.to_owned();
            } else {
                bind_query(body.tail.as_mut().expect("Permission::console body"));
            }
        }
    }
    // Keep the Permission type in scope even when an extern is malformed.
    let original = module.items.len();
    module.items.extend(api.module.items);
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
            if error.path != ["Permission"] || !error.arguments.is_empty() || parameters.len() > 1 {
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
            let arg = parameters.first().map_or(String::new(), |param| {
                if param.access == Access::Share {
                    format!("{}.share()", param.name)
                } else {
                    param.name.clone()
                }
            });
            let call = if unit {
                format!("invoke({arg}); Ok(())")
            } else {
                format!("let answer := invoke({arg}); Ok(answer)")
            };
            let mut wrapper = memobits_syntax::parse(
                id,
                &format!(
                    "fn wrapper() {{
                if console_granted() == 0 {{ return Err(Permission {{ code: 1 }}); }}
                {call}
            }}"
                ),
            );
            if !wrapper.diagnostics.is_empty() {
                return Err(invalid());
            }
            let ItemKind::Function {
                body: mut checked, ..
            } = wrapper.module.items.remove(0).kind
            else {
                unreachable!()
            };
            let call = match &mut checked.statements[1].kind {
                StatementKind::Expression(call) | StatementKind::Binding { value: call, .. } => {
                    call
                }
                _ => unreachable!(),
            };
            bind_call(call, raw_name);
            bind_call(
                checked.tail.as_mut().expect("permission success"),
                "\0prelude:Ok",
            );
            let StatementKind::Expression(guard) = &mut checked.statements[0].kind else {
                unreachable!()
            };
            let ExprKind::If {
                condition,
                then_branch,
                ..
            } = &mut guard.kind
            else {
                unreachable!()
            };
            bind_query(condition);
            let StatementKind::Return(Some(err)) = &mut then_branch.statements[0].kind else {
                unreachable!()
            };
            bind_call(err, "\0prelude:Err");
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
