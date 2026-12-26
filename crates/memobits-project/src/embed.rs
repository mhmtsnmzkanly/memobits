//! Expand compile-time resources in file-backed application modules.
use memobits_diagnostics::{Category, Diagnostic, DiagnosticCode, Severity};
use memobits_syntax::{
    Block, Expr, ExprKind, ItemKind, Module, Pattern, PatternKind, StatementKind, TupleBinding,
    TypeDefinition,
};
use std::collections::BTreeMap;
use std::io::Read;
use std::path::{Component, Path};
use std::sync::Arc;

const MAX_RESOURCE_BYTES: u64 = 64 * 1024 * 1024;

// Scope snapshots only track names that can mask these two intrinsics.
#[derive(Clone, Copy, Default)]
struct Shadows {
    bytes: bool,
    text: bool,
}

impl Shadows {
    fn insert(&mut self, name: &str) {
        match name {
            "embed_bytes" => self.bytes = true,
            "embed_text" => self.text = true,
            _ => {}
        }
    }

    fn recognizes(self, name: &str) -> bool {
        match name {
            "embed_bytes" => !self.bytes,
            "embed_text" => !self.text,
            _ => false,
        }
    }
}

/// Resolve static file calls in a parsed, file-backed module. The root must
/// be the canonical directory captured at package discovery.
pub fn expand(
    module: &mut Module,
    root: &Path,
    prelude: &BTreeMap<String, String>,
    errors: &mut Vec<Diagnostic>,
) {
    visit(module, root, prelude, errors, None);
}

pub(crate) fn visit(
    module: &mut Module,
    root: &Path,
    prelude: &BTreeMap<String, String>,
    errors: &mut Vec<Diagnostic>,
    digest: Option<&mut sha2::Sha256>,
) {
    let mut names = Shadows::default();
    for name in prelude.keys() {
        names.insert(name);
    }
    for item in &module.items {
        match &item.kind {
            ItemKind::Function { name, .. }
            | ItemKind::Const { name, .. }
            | ItemKind::Type { name, .. }
            | ItemKind::Interface { name, .. } => {
                names.insert(name);
            }
            ItemKind::Use {
                path, alias, group, ..
            } => {
                if group.is_empty() {
                    if let Some(name) = alias.as_ref().or(path.last()) {
                        names.insert(name);
                    }
                } else {
                    for member in group {
                        names.insert(member.alias.as_ref().unwrap_or(&member.name));
                    }
                }
            }
            _ => {}
        }
    }
    let mut visitor = Embed {
        root,
        errors,
        names,
        binaries: BTreeMap::new(),
        digest,
    };
    for item in &mut module.items {
        match &mut item.kind {
            ItemKind::Function {
                parameters,
                default_result,
                body,
                ..
            } => {
                let outer = visitor.names;
                for p in parameters.iter() {
                    visitor.names.insert(&p.name);
                }
                for p in parameters {
                    if let Some(value) = &mut p.default {
                        visitor.expr(value);
                    }
                }
                if let Some(value) = default_result {
                    visitor.expr(value);
                }
                visitor.block(body);
                visitor.names = outer;
            }
            ItemKind::Const { value, .. } => visitor.expr(value),
            ItemKind::Extension { methods, .. }
            | ItemKind::InherentExtension { methods, .. }
            | ItemKind::Interface { methods, .. } => {
                for method in methods {
                    let outer = visitor.names;
                    for p in method.parameters.iter() {
                        visitor.names.insert(&p.name);
                    }
                    for p in &mut method.parameters {
                        if let Some(value) = &mut p.default {
                            visitor.expr(value);
                        }
                    }
                    if let Some(value) = &mut method.default_result {
                        visitor.expr(value);
                    }
                    if let Some(body) = &mut method.body {
                        visitor.block(body);
                    }
                    visitor.names = outer;
                }
            }
            ItemKind::Type {
                definition: TypeDefinition::Struct(fields),
                ..
            } => {
                for field in fields {
                    if let Some(value) = &mut field.default {
                        visitor.expr(value);
                    }
                }
            }
            ItemKind::Use { .. } | ItemKind::Type { .. } => {}
        }
    }
}
struct Embed<'a> {
    root: &'a Path,
    errors: &'a mut Vec<Diagnostic>,
    names: Shadows,
    binaries: BTreeMap<String, Arc<[u8]>>,
    digest: Option<&'a mut sha2::Sha256>,
}
impl Embed<'_> {
    fn block(&mut self, block: &mut Block) {
        let outer = self.names;
        for statement in &mut block.statements {
            match &mut statement.kind {
                StatementKind::Binding { name, value, .. } => {
                    self.expr(value);
                    self.names.insert(name);
                }
                StatementKind::Destructure { fields, value, .. } => {
                    self.expr(value);
                    for f in fields.iter() {
                        self.names.insert(&f.binding);
                    }
                }
                StatementKind::TupleDestructure {
                    elements, value, ..
                } => {
                    self.expr(value);
                    for element in elements {
                        self.tuple_binding(element);
                    }
                }
                StatementKind::Expression(value) | StatementKind::Return(Some(value)) => {
                    self.expr(value)
                }
                StatementKind::Assign { target, value, .. } => {
                    self.expr(target);
                    self.expr(value);
                }
                StatementKind::Loop(body) | StatementKind::MultipleAssign(body) => self.block(body),
                StatementKind::LoopIf { condition, body } => {
                    self.expr(condition);
                    self.block(body);
                }
                StatementKind::ForEach {
                    binding,
                    index,
                    items,
                    step,
                    body,
                    ..
                } => {
                    self.expr(items);
                    if let Some(step) = step {
                        self.expr(step);
                    }
                    let outer = self.names;
                    self.names.insert(binding);
                    if let Some((name, _)) = index {
                        self.names.insert(name);
                    }
                    self.block(body);
                    self.names = outer;
                }
                StatementKind::RangeLoop {
                    binding,
                    start,
                    end,
                    step,
                    body,
                    ..
                } => {
                    self.expr(start);
                    self.expr(end);
                    if let Some(step) = step {
                        self.expr(step);
                    }
                    let outer = self.names;
                    self.names.insert(binding);
                    self.block(body);
                    self.names = outer;
                }
                StatementKind::Return(None)
                | StatementKind::Break(_)
                | StatementKind::Continue(_) => {}
            }
        }
        if let Some(tail) = &mut block.tail {
            self.expr(tail);
        }
        self.names = outer;
    }
    fn tuple_binding(&mut self, binding: &TupleBinding) {
        if let Some(nested) = &binding.nested {
            for element in nested {
                self.tuple_binding(element);
            }
        } else {
            self.names.insert(&binding.binding);
        }
    }
    fn pattern(&mut self, pattern: &Pattern) {
        match &pattern.kind {
            PatternKind::Binding(name) => {
                self.names.insert(name);
            }
            PatternKind::At { binding, pattern } => {
                self.names.insert(binding);
                self.pattern(pattern);
            }
            PatternKind::Variant { slots, .. }
            | PatternKind::Tuple(slots)
            | PatternKind::Or(slots) => {
                for slot in slots {
                    self.pattern(slot);
                }
            }
            PatternKind::Struct { fields, .. } => {
                for field in fields {
                    self.pattern(&field.pattern);
                }
            }
            _ => {}
        }
    }
    fn expr(&mut self, expr: &mut Expr) {
        if let ExprKind::Call {
            callee,
            arguments,
            type_arguments,
            argument_names,
            ..
        } = &expr.kind
        {
            if let ExprKind::Path(path) = &callee.kind {
                if path.len() == 1 && self.names.recognizes(&path[0]) {
                    let result = if type_arguments.is_empty()
                        && argument_names.is_empty()
                        && arguments.len() == 1
                    {
                        match &arguments[0].kind {
                            ExprKind::StringLiteral(path_value) => {
                                if path[0] == "embed_text" {
                                    self.read(path_value, true)
                                } else if let Some(data) = self.binaries.get(path_value) {
                                    Ok(ExprKind::EmbeddedBytes(data.clone()))
                                } else {
                                    let value = self.read(path_value, false);
                                    if let Ok(ExprKind::EmbeddedBytes(data)) = &value {
                                        self.binaries.insert(path_value.clone(), data.clone());
                                    }
                                    value
                                }
                            }
                            _ => Err("embedded resource path must be a string literal".into()),
                        }
                    } else {
                        Err("embedding requires one string literal path".into())
                    };
                    match result {
                        Ok(kind) => {
                            if let Some(hasher) = self.digest.as_deref_mut() {
                                let data = match &kind {
                                    ExprKind::EmbeddedBytes(bytes) => &bytes[..],
                                    ExprKind::StringLiteral(text) => text.as_bytes(),
                                    _ => unreachable!("resource read only produces literal data"),
                                };
                                crate::lock::hash_bytes(hasher, b"embedded-resource");
                                crate::lock::hash_bytes(hasher, data);
                            }
                            expr.kind = kind;
                        }
                        Err(message) => {
                            let mut diagnostic = Diagnostic::new(
                                DiagnosticCode::new(Category::Module, 4).unwrap(),
                                Severity::Error,
                                message,
                            );
                            diagnostic.span = Some(expr.span);
                            self.errors.push(diagnostic);
                            expr.kind = ExprKind::StringLiteral(String::new());
                        }
                    }
                    return;
                }
            }
        }
        match &mut expr.kind {
            ExprKind::Array(items) => items.iter_mut().for_each(|e| self.expr(e)),
            ExprKind::Tuple(items) => items.iter_mut().for_each(|e| self.expr(&mut e.value)),
            ExprKind::RepeatArray { value, .. }
            | ExprKind::ConstArray(value)
            | ExprKind::Unary { operand: value, .. }
            | ExprKind::Cast { value, .. }
            | ExprKind::Propagate(value) => self.expr(value),
            ExprKind::Index { base, index } => {
                self.expr(base);
                self.expr(index);
            }
            ExprKind::Binary { left, right, .. } => {
                self.expr(left);
                self.expr(right);
            }
            ExprKind::Call {
                callee, arguments, ..
            } => {
                self.expr(callee);
                arguments.iter_mut().for_each(|e| self.expr(e));
            }
            ExprKind::Field { base, .. } | ExprKind::OptionalField { base, .. } => self.expr(base),
            ExprKind::Struct { fields, .. } => {
                fields.iter_mut().for_each(|f| self.expr(&mut f.value))
            }
            ExprKind::Block(block) => self.block(block),
            ExprKind::Function(f) => {
                let outer = self.names;
                for p in f.parameters.iter() {
                    self.names.insert(&p.name);
                }
                if let Some(value) = &mut f.default_result {
                    self.expr(value);
                }
                self.block(&mut f.body);
                self.names = outer;
            }
            ExprKind::If {
                condition,
                then_branch,
                else_branch,
            } => {
                self.expr(condition);
                self.block(then_branch);
                if let Some(other) = else_branch {
                    self.expr(other);
                }
            }
            ExprKind::Match { scrutinee, arms } => {
                self.expr(scrutinee);
                for arm in arms {
                    let outer = self.names;
                    self.pattern(&arm.pattern);
                    if let Some(guard) = &mut arm.guard {
                        self.expr(guard);
                    }
                    self.expr(&mut arm.body);
                    self.names = outer;
                }
            }
            ExprKind::Interpolation(parts) => {
                for part in parts {
                    if let Some(value) = part.value_mut() {
                        self.expr(value);
                    }
                }
            }
            _ => {}
        }
    }
    fn read(&self, name: &str, text: bool) -> Result<ExprKind, String> {
        let path = Path::new(name);
        if name.contains(['\\', ':', '\0']) {
            return Err("embedded resource path must use portable relative components".into());
        }
        if name.is_empty()
            || path
                .components()
                .any(|c| !matches!(c, Component::Normal(_)))
        {
            return Err(
                "embedded resource path must be relative and contain no parent components".into(),
            );
        }
        // The manifest path was canonicalized when the project was loaded.
        // Do not follow a replacement of the package directory here.
        let root = self.root;
        let resolved = root
            .join(path)
            .canonicalize()
            .map_err(|_| format!("embedded resource '{name}' cannot be found or accessed"))?;
        if !resolved.starts_with(root) {
            return Err("embedded resource resolves outside the project root".into());
        }
        if !resolved.is_file() {
            return Err(format!("embedded resource '{name}' is not a regular file"));
        }
        let file = std::fs::File::open(&resolved)
            .map_err(|_| format!("embedded resource '{name}' cannot be read"))?;
        let metadata = file
            .metadata()
            .map_err(|_| format!("embedded resource '{name}' cannot be inspected"))?;
        if !metadata.is_file() || metadata.len() > MAX_RESOURCE_BYTES {
            return Err(format!(
                "embedded resource '{name}' exceeds the 64 MiB limit or is not a regular file"
            ));
        }
        // Check the opened file itself, so a symlink swap between
        // canonicalization and open cannot escape the package.
        let actual = opened_path(&file)?;
        if !actual.starts_with(root) {
            return Err("embedded resource resolves outside the project root".into());
        }
        // A lock cannot contain a digest of its own serialized contents.
        if actual.parent() == Some(root)
            && actual
                .file_name()
                .and_then(|name| name.to_str())
                .is_some_and(|name| name.eq_ignore_ascii_case("memobits.lock"))
        {
            return Err("the package lockfile cannot be an embedded resource".into());
        }
        let mut bytes = Vec::new();
        file.take(MAX_RESOURCE_BYTES + 1)
            .read_to_end(&mut bytes)
            .map_err(|_| format!("embedded resource '{name}' cannot be read"))?;
        if bytes.len() as u64 > MAX_RESOURCE_BYTES {
            return Err(format!(
                "embedded resource '{name}' exceeds the 64 MiB limit"
            ));
        }
        if text {
            String::from_utf8(bytes)
                .map(ExprKind::StringLiteral)
                .map_err(|_| format!("embedded resource '{name}' is not valid UTF-8"))
        } else {
            Ok(ExprKind::EmbeddedBytes(bytes.into()))
        }
    }
}

#[cfg(target_os = "linux")]
fn opened_path(file: &std::fs::File) -> Result<std::path::PathBuf, String> {
    use std::os::fd::AsRawFd;
    // Read the kernel's name for the opened object without following any
    // replacement of that name in the filesystem.
    std::fs::read_link(format!("/proc/self/fd/{}", file.as_raw_fd()))
        .map_err(|_| "cannot verify embedded resource handle".into())
}

#[cfg(target_os = "macos")]
fn opened_path(file: &std::fs::File) -> Result<std::path::PathBuf, String> {
    use std::ffi::{CStr, OsStr};
    use std::os::fd::AsRawFd;
    use std::os::unix::ffi::OsStrExt;
    unsafe extern "C" {
        fn fcntl(fd: std::ffi::c_int, command: std::ffi::c_int, ...) -> std::ffi::c_int;
    }
    // Darwin F_GETPATH writes a NUL-terminated path into a MAXPATHLEN buffer.
    let mut buffer = [0u8; 1024];
    // SAFETY: the borrowed file stays open and the buffer has MAXPATHLEN bytes.
    let result = unsafe { fcntl(file.as_raw_fd(), 50, buffer.as_mut_ptr()) };
    if result == -1 || !buffer.contains(&0) {
        return Err("cannot verify embedded resource handle".into());
    }
    let path = CStr::from_bytes_until_nul(&buffer)
        .map_err(|_| "cannot verify embedded resource handle")?;
    Ok(std::path::PathBuf::from(OsStr::from_bytes(path.to_bytes())))
}

#[cfg(windows)]
fn opened_path(file: &std::fs::File) -> Result<std::path::PathBuf, String> {
    use std::ffi::OsString;
    use std::os::windows::{ffi::OsStringExt, io::AsRawHandle};
    #[link(name = "kernel32")]
    unsafe extern "system" {
        fn GetFinalPathNameByHandleW(
            handle: *mut std::ffi::c_void,
            path: *mut u16,
            length: u32,
            flags: u32,
        ) -> u32;
    }
    let mut buffer = vec![0u16; 32768];
    // SAFETY: the file stays open and the capacity is in writable UTF-16 units.
    let length = unsafe {
        GetFinalPathNameByHandleW(
            file.as_raw_handle(),
            buffer.as_mut_ptr(),
            buffer.len() as u32,
            0,
        )
    } as usize;
    if length == 0 || length >= buffer.len() {
        return Err("cannot verify embedded resource handle".into());
    }
    Ok(std::path::PathBuf::from(OsString::from_wide(
        &buffer[..length],
    )))
}

#[cfg(not(any(target_os = "linux", target_os = "macos", windows)))]
fn opened_path(_: &std::fs::File) -> Result<std::path::PathBuf, String> {
    Err("embedded resources are unavailable on this compiler host".into())
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::atomic::{AtomicUsize, Ordering};

    struct Temp(std::path::PathBuf);
    impl Temp {
        fn new() -> Self {
            static NEXT: AtomicUsize = AtomicUsize::new(0);
            let path = std::env::temp_dir().join(format!(
                "memobits-embed-{}-{}",
                std::process::id(),
                NEXT.fetch_add(1, Ordering::Relaxed)
            ));
            std::fs::create_dir(&path).unwrap();
            Self(path.canonicalize().unwrap())
        }
    }
    impl Drop for Temp {
        fn drop(&mut self) {
            let _ = std::fs::remove_dir_all(&self.0);
        }
    }

    #[test]
    fn respects_bindings_and_expands_field_defaults() {
        let root = Temp::new();
        std::fs::write(root.0.join("config"), "hello").unwrap();
        let source = r#"
type Config { text: string = embed_text("config") }
fn embed_bytes(path: string) -> i32 { 42 }
fn main() -> i32 {
    let embed_text := fn(path: string) -> i32 { 42 };
    embed_bytes("missing") + embed_text("missing")
}
"#;
        let parsed = memobits_syntax::parse(memobits_diagnostics::SourceId(0), source);
        assert!(parsed.diagnostics.is_empty());
        let mut module = parsed.module;
        let mut errors = Vec::new();
        expand(&mut module, &root.0, &Default::default(), &mut errors);
        assert!(errors.is_empty());
        let ItemKind::Type {
            definition: TypeDefinition::Struct(fields),
            ..
        } = &module.items[0].kind
        else {
            panic!("expected struct");
        };
        assert!(
            matches!(&fields[0].default.as_ref().unwrap().kind, ExprKind::StringLiteral(s) if s == "hello")
        );
    }

    #[test]
    fn respects_imports_and_prelude() {
        let root = Temp::new();
        let source = r#"
use other::thing as embed_bytes;
fn main() -> i32 { embed_bytes("missing") + embed_text("missing") }
"#;
        let parsed = memobits_syntax::parse(memobits_diagnostics::SourceId(0), source);
        assert!(parsed.diagnostics.is_empty());
        let mut module = parsed.module;
        let mut errors = Vec::new();
        let prelude = [("embed_text".into(), "other::text".into())]
            .into_iter()
            .collect();
        expand(&mut module, &root.0, &prelude, &mut errors);
        assert!(errors.is_empty());
    }

    #[test]
    fn reads_exact_bytes_and_validates_text() {
        let root = Temp::new();
        let mut errors = Vec::new();
        let embed = Embed {
            root: &root.0,
            errors: &mut errors,
            names: Shadows::default(),
            binaries: BTreeMap::new(),
            digest: None,
        };
        std::fs::write(root.0.join("empty"), []).unwrap();
        std::fs::write(root.0.join("binary"), [0, 255, 42]).unwrap();
        std::fs::write(root.0.join("text"), "héllo").unwrap();
        assert_eq!(
            embed.read("empty", false).unwrap(),
            ExprKind::EmbeddedBytes(vec![].into())
        );
        assert_eq!(
            embed.read("binary", false).unwrap(),
            ExprKind::EmbeddedBytes(vec![0, 255, 42].into())
        );
        assert!(embed.read("binary", true).is_err());
        assert_eq!(
            embed.read("text", true).unwrap(),
            ExprKind::StringLiteral("héllo".into())
        );
        assert!(embed.read("missing", false).is_err());
        let large = vec![173; 2 * 1024 * 1024];
        std::fs::write(root.0.join("large"), &large).unwrap();
        assert_eq!(
            embed.read("large", false).unwrap(),
            ExprKind::EmbeddedBytes(large.into())
        );
        std::fs::write(root.0.join("binary"), [7]).unwrap();
        assert_eq!(
            embed.read("binary", false).unwrap(),
            ExprKind::EmbeddedBytes(vec![7].into())
        );
    }

    #[test]
    fn rejects_oversized_resources() {
        let root = Temp::new();
        let file = std::fs::File::create(root.0.join("large")).unwrap();
        file.set_len(MAX_RESOURCE_BYTES + 1).unwrap();
        let mut errors = Vec::new();
        let embed = Embed {
            root: &root.0,
            errors: &mut errors,
            names: Shadows::default(),
            binaries: BTreeMap::new(),
            digest: None,
        };
        assert!(embed.read("large", false).unwrap_err().contains("64 MiB"));
    }

    #[cfg(unix)]
    #[test]
    fn rejects_replaced_package_directory() {
        let root = Temp::new();
        let outside = Temp::new();
        let package = root.0.join("package");
        std::fs::create_dir(&package).unwrap();
        std::fs::write(outside.0.join("secret"), "secret").unwrap();
        std::fs::remove_dir(&package).unwrap();
        std::os::unix::fs::symlink(&outside.0, &package).unwrap();
        let mut errors = Vec::new();
        let embed = Embed {
            root: &package,
            errors: &mut errors,
            names: Shadows::default(),
            binaries: BTreeMap::new(),
            digest: None,
        };
        assert!(embed.read("secret", false).is_err());
    }

    #[test]
    fn rejects_paths_outside_root() {
        let root = Temp::new();
        let outside = Temp::new();
        std::fs::write(outside.0.join("secret"), b"secret").unwrap();
        let mut errors = Vec::new();
        let embed = Embed {
            root: &root.0,
            errors: &mut errors,
            names: Shadows::default(),
            binaries: BTreeMap::new(),
            digest: None,
        };
        std::fs::write(root.0.join("memobits.lock"), b"lock").unwrap();
        assert!(embed
            .read("memobits.lock", true)
            .unwrap_err()
            .contains("lockfile"));
        #[cfg(unix)]
        {
            std::os::unix::fs::symlink("memobits.lock", root.0.join("alias")).unwrap();
            assert!(embed.read("alias", false).unwrap_err().contains("lockfile"));
        }
        assert!(embed.read("../secret", false).is_err());
        assert!(embed
            .read(outside.0.join("secret").to_str().unwrap(), false)
            .is_err());
        #[cfg(unix)]
        {
            std::os::unix::fs::symlink(outside.0.join("secret"), root.0.join("link")).unwrap();
            assert!(embed.read("link", false).is_err());
        }
    }
}
