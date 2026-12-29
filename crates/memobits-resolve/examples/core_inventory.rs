//! Print source-derived API signatures for the maintained Core inventory.
use memobits_core::{library, CoreRegistry};
use memobits_diagnostics::SourceId;
use memobits_syntax::{
    core_module, parse, Access, GenericParameter, GenericParameterKind, InterfaceMethod, ItemKind,
    Module, Type, TypeArgument, TypeDefinition,
};
use std::{env, fs, path::Path};

fn ty(t: &Type) -> String {
    let args: Vec<_> = t
        .arguments
        .iter()
        .map(|a| match a {
            TypeArgument::Type(t) => ty(t),
            TypeArgument::TupleField { label, ty: t } => match label {
                Some(l) => format!("{l}: {}", ty(t)),
                None => ty(t),
            },
            TypeArgument::Const(s) => s.clone(),
            TypeArgument::Integer(n) => n.raw.clone(),
            TypeArgument::Reference {
                access, referent, ..
            } => format!("{}{}", mode(*access), ty(referent)),
        })
        .collect();
    let path = t.path.join("::");
    if path == "\0unit" {
        return "Unit".into();
    }
    if path == "\0tuple" {
        return format!("({})", args.join(", "));
    }
    if path == "\0fn" && !args.is_empty() {
        let (result, params) = args.split_last().unwrap();
        return format!("fn({}) -> {result}", params.join(", "));
    }
    if path == "!" && args.len() == 2 {
        return format!("{} ! {}", args[0], args[1]);
    }
    if args.is_empty() {
        return path;
    }
    if path == "?" {
        return format!("{}?", args[0]);
    }
    format!("{path}<{}>", args.join(", "))
}

fn mode(a: Access) -> &'static str {
    match a {
        Access::Owned => "",
        Access::Borrow => "borrow ",
        Access::Share => "share ",
    }
}
fn generics(g: &[GenericParameter]) -> String {
    let p: Vec<_> = g
        .iter()
        .map(|x| match &x.kind {
            GenericParameterKind::Type => x.name.clone(),
            GenericParameterKind::Const(t) => format!("const {}: {}", x.name, ty(t)),
        })
        .collect();
    if p.is_empty() {
        String::new()
    } else {
        format!("<{}>", p.join(", "))
    }
}
fn method(m: &InterfaceMethod) -> String {
    let mut p = Vec::new();
    if !m.associated {
        p.push(format!("{}self", mode(m.receiver)));
    }
    p.extend(
        m.parameters
            .iter()
            .map(|p| format!("{}: {}{}", p.name, mode(p.access), ty(&p.ty))),
    );
    let result = m
        .result
        .as_ref()
        .map(|t| format!(" -> {}", ty(t)))
        .unwrap_or_default();
    format!(
        "{}{}({}){result}",
        m.name,
        generics(&m.generic_parameters),
        p.join(", ")
    )
}
fn type_signature(
    name: &str,
    parameters: &[GenericParameter],
    base: &str,
    definition: &str,
    bounds: &str,
) -> String {
    format!(
        "type {name}{}{base}{bounds}{definition}",
        generics(parameters)
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn type_bounds_precede_the_body() {
        let source = "type Entry<T> where T: KeyEquality { }";
        let parsed = parse(SourceId(0), source);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let ItemKind::Type {
            name,
            generic_parameters,
            ..
        } = &parsed.module.items[0].kind
        else {
            panic!("expected type");
        };
        let signature = type_signature(
            name,
            generic_parameters,
            "",
            " { }",
            " where T: KeyEquality",
        );
        assert_eq!(signature, source);
        let reparsed = parse(SourceId(0), &signature);
        assert!(
            reparsed.diagnostics.is_empty(),
            "{:?}",
            reparsed.diagnostics
        );
    }
}

fn emit(group: &str, name: &str, sig: &str) {
    println!("{group}\t{name}\t{sig}");
}
fn items(group: &str, module: Module, exports: Option<&[String]>) {
    for item in module.items {
        match item.kind {
            ItemKind::Function {
                public: true,
                name,
                generic_parameters,
                parameters,
                result,
                return_source,
                bounds,
                ..
            } => {
                if exports.is_some_and(|e| !e.contains(&name)) {
                    continue;
                }
                let p: Vec<_> = parameters
                    .iter()
                    .map(|p| format!("{}: {}{}", p.name, mode(p.access), ty(&p.ty)))
                    .collect();
                let r = result
                    .as_ref()
                    .map(|t| format!(" -> {}", ty(t)))
                    .unwrap_or_default();
                let s = return_source
                    .map(|n| format!(" from {n}"))
                    .unwrap_or_default();
                let w = bounds
                    .iter()
                    .map(|b| format!("{}: {}", b.parameter, ty(&b.interface)))
                    .collect::<Vec<_>>();
                let w = if w.is_empty() {
                    String::new()
                } else {
                    format!(" where {}", w.join(", "))
                };
                emit(
                    group,
                    &name,
                    &format!(
                        "{name}{}({}){r}{s}{w}",
                        generics(&generic_parameters),
                        p.join(", ")
                    ),
                );
            }
            ItemKind::Type {
                public: true,
                name,
                generic_parameters,
                definition,
                base,
                bounds,
                ..
            } => {
                if exports.is_some_and(|e| !e.contains(&name)) {
                    continue;
                }
                let d = match definition {
                    TypeDefinition::Alias(t) => format!(" = {}", ty(&t)),
                    TypeDefinition::Struct(f) => format!(
                        " {{ {} }}",
                        f.iter()
                            .filter(|f| f.public)
                            .map(|f| format!("{}: {}", f.name, ty(&f.ty)))
                            .collect::<Vec<_>>()
                            .join(", ")
                    ),
                    TypeDefinition::Enum(v) => format!(
                        " [ {} ]",
                        v.iter()
                            .map(|v| format!(
                                "{}({})",
                                v.name,
                                v.payload.iter().map(ty).collect::<Vec<_>>().join(", ")
                            ))
                            .collect::<Vec<_>>()
                            .join(", ")
                    ),
                    TypeDefinition::Bodyless => String::new(),
                };
                let b = base
                    .as_ref()
                    .map(|t| format!(": {}", ty(t)))
                    .unwrap_or_default();
                let w = bounds
                    .iter()
                    .map(|b| format!("{}: {}", b.parameter, ty(&b.interface)))
                    .collect::<Vec<_>>();
                let w = if w.is_empty() {
                    String::new()
                } else {
                    format!(" where {}", w.join(", "))
                };
                emit(
                    group,
                    &name,
                    &type_signature(&name, &generic_parameters, &b, &d, &w),
                );
            }
            ItemKind::Interface {
                public: true,
                name,
                methods,
                generic_parameters,
                associated_types,
                ..
            } => {
                if exports.is_some_and(|e| !e.contains(&name)) {
                    continue;
                }
                let a = if associated_types.is_empty() {
                    String::new()
                } else {
                    format!(" {{ types: {} }}", associated_types.join(", "))
                };
                emit(
                    group,
                    &name,
                    &format!("interface {name}{}{a}", generics(&generic_parameters)),
                );
                for m in methods {
                    emit(group, &format!("{name}::{}", m.name), &method(&m));
                }
            }
            ItemKind::Extension {
                public: true,
                target,
                interface,
                methods,
                ..
            } => {
                let target = ty(&target);
                let interface = ty(&interface);
                if exports.is_some_and(|e| !e.contains(&target)) {
                    continue;
                }
                for m in methods {
                    emit(
                        group,
                        &format!("{target} as {interface}::{}", m.name),
                        &method(&m),
                    );
                }
            }
            ItemKind::InherentExtension {
                public,
                target,
                methods,
                ..
            } => {
                let target = ty(&target);
                if !public && exports.is_some() {
                    continue;
                }
                for m in methods.iter().filter(|m| m.public) {
                    let base = target.split('<').next().unwrap();
                    if exports.is_some_and(|e| !e.iter().any(|n| n == base)) {
                        continue;
                    }
                    emit(group, &format!("{target}::{}", m.name), &method(m));
                }
            }
            _ => {}
        }
    }
}
fn resolver_names(source: &str, end: &str) -> Vec<String> {
    let body = source
        .split("pub fn resolve(")
        .nth(1)
        .unwrap()
        .split(end)
        .next()
        .unwrap();
    body.split('"')
        .skip(1)
        .step_by(2)
        .map(str::to_owned)
        .collect()
}
fn main() {
    let root = env::args().nth(1).expect("repository root");
    let root = Path::new(&root);
    for &(name, method) in CoreRegistry::METHODS {
        let s = method.signature();
        emit(
            "builtin/integer",
            name,
            &format!(
                "{:?} -> {:?}; signed_only={}; alloc={}",
                s.parameter, s.result, s.signed_only, s.requires_allocation
            ),
        );
    }
    for s in memobits_core::intrinsics::INTRINSICS {
        let signature = match s.name {
            "assert" => "assert(condition: bool) -> Unit",
            "drop" => "drop(value: T) -> Unit",
            "replace" => "replace(place: share T, value: T) -> T",
            "swap" => "swap(a: share T, b: share T) -> Unit",
            "unbox" => "unbox(value: Box<T>) -> T",
            "Box" => "Box(value: T) -> Box<T>",
            "char::from_u32" => "char::from_u32(value: u32) -> char?",
            _ => panic!("Review new intrinsic {}", s.name),
        };
        emit(
            "builtin/intrinsics",
            s.name,
            &format!(
                "{signature}; alloc_flag={}; may_trap={}",
                s.requires_alloc, s.may_trap
            ),
        );
    }
    use memobits_core::{float::FloatOperation, string::StringMethod};
    for n in resolver_names(
        include_str!("../../memobits-core/src/float.rs"),
        "pub fn predicate",
    ) {
        let n = n.as_str();
        let op = FloatOperation::resolve(n).unwrap();
        emit(
            "builtin/float",
            n,
            &format!(
                "borrow float -> {}",
                if op.predicate() { "bool" } else { "float" }
            ),
        );
    }
    for n in resolver_names(
        include_str!("../../memobits-core/src/string.rs"),
        "pub fn arity",
    ) {
        let n = n.as_str();
        let op = StringMethod::resolve(n).unwrap();
        let signature = match n {
            "len" => "len(borrow self) -> u32",
            "is_char_boundary" => "is_char_boundary(borrow self, offset: u32) -> bool",
            "byte_at" => "byte_at(borrow self, offset: u32) -> u8?",
            "scalar_at" => "scalar_at(borrow self, offset: u32) -> u32?",
            "next_scalar" => "next_scalar(borrow self, offset: u32) -> (u32, u32)?",
            "slice" => "slice(borrow self, start: u32, end: u32) -> string?",
            "concat" => "concat(borrow self, suffix: borrow string) -> string",
            "starts_with" => "starts_with(borrow self, needle: borrow string) -> bool",
            "ends_with" => "ends_with(borrow self, needle: borrow string) -> bool",
            "find" => "find(borrow self, needle: borrow string) -> u32?",
            "split_next" => {
                "split_next(borrow self, delimiter: borrow string, start: u32) -> (u32, u32, bool)?"
            }
            "view" => "view(borrow self, start: u32, end: u32) -> (borrow string)?",
            _ => panic!("Review new string method {n}"),
        };
        emit(
            "builtin/string",
            n,
            &format!("{signature}; alloc={}", op.allocates()),
        );
    }
    for module in &library::MODULES {
        let (_, parsed) = core_module(SourceId(0), module);
        assert!(parsed.diagnostics.is_empty());
        items(module.path, parsed.module, None);
    }
    for package in ["portable", "unicode"] {
        let dir = root.join("crates/memobits-core").join(package);
        let manifest = fs::read_to_string(dir.join("project.toml")).unwrap();
        let mut exports = std::collections::BTreeMap::<String, Vec<String>>::new();
        for line in manifest.lines() {
            if let Some((_, rhs)) = line.split_once('=') {
                let rhs = rhs.trim().trim_matches('"');
                if let Some((module, name)) = rhs.split_once("::") {
                    exports
                        .entry(module.to_owned())
                        .or_default()
                        .push(name.to_owned());
                }
            }
        }
        for (module, names) in exports {
            let path = dir.join("src").join(format!("{module}.mb"));
            let source = fs::read_to_string(path).unwrap();
            let parsed = parse(SourceId(0), &source);
            assert!(
                parsed.diagnostics.is_empty(),
                "{module}: {:?}",
                parsed.diagnostics
            );
            items(&format!("{package}/{module}"), parsed.module, Some(&names));
        }
    }
}
