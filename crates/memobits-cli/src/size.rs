//! Measure original Wasm encodings without re-encoding or instantiating them.
use super::{
    errors::{CliError, CliResult},
    outcome::CommandOutcome,
};
use serde::Serialize;
use std::{
    cmp::Reverse,
    collections::{BTreeMap, BTreeSet},
    ffi::OsString,
    fmt::Write,
    fs,
    io::Read,
    path::Path,
};
use wasmparser::{
    BinaryReader, Chunk, ExternalKind, KnownCustom, MemoryType, Name, Parser, Payload, TypeRef,
    Validator,
};

const HELP: &str = "Usage: mb size FILE.wasm [--json]\n";
const MAX_BYTES: u64 = 128 * 1024 * 1024;
type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

pub(super) fn command(args: Vec<OsString>) -> CliResult<CommandOutcome> {
    let json = match args.as_slice() {
        [flag] if flag == "--help" || flag == "-h" => {
            return Ok(CommandOutcome::success(HELP.into()))
        }
        [_] => false,
        [_, flag] if flag == "--json" => true,
        _ => return Err(CliError::usage(HELP)),
    };
    let path = Path::new(&args[0]);
    if args[0].is_empty() || args[0].as_encoded_bytes().starts_with(b"-") {
        return Err(CliError::usage(HELP));
    }
    let file_error = |e| CliError::file(path.display(), e);
    let metadata = fs::metadata(path).map_err(file_error)?;
    if !metadata.is_file() || metadata.len() > MAX_BYTES {
        return Err(CliError::export(
            "size requires a regular Wasm file of at most 128 MiB",
        ));
    }
    let mut bytes = Vec::new();
    fs::File::open(path)
        .map_err(file_error)?
        .take(MAX_BYTES + 1)
        .read_to_end(&mut bytes)
        .map_err(file_error)?;
    if bytes.len() as u64 > MAX_BYTES {
        return Err(CliError::export("size input exceeds 128 MiB"));
    }
    let mut budget = 250_000;
    let report = measure(&bytes, 0, true, &mut budget)
        .map_err(|e| CliError::export(format!("cannot measure Wasm: {e}")))?;
    let stdout = if json {
        serde_json::to_string(&report).map_err(|e| CliError::export(e.to_string()))? + "\n"
    } else {
        let mut out = String::new();
        report.render(&mut out, 0);
        out.push_str(
            "Nested bytes are included in their parent section. Separate files are excluded.\n",
        );
        out
    };
    Ok(CommandOutcome::success(stdout))
}

#[derive(Serialize)]
struct Report<'a> {
    encoding: &'static str,
    total_bytes: usize,
    header_bytes: usize,
    sections: Vec<Section<'a>>,
    memories: Vec<Memory>,
    imported_functions: u32,
    functions: Vec<Function<'a>>,
}

#[derive(Serialize)]
struct Section<'a> {
    kind: &'static str,
    offset: usize,
    total_bytes: usize,
    framing_bytes: usize,
    payload_bytes: usize,
    #[serde(skip_serializing_if = "Option::is_none")]
    custom_name: Option<&'a str>,
    #[serde(skip_serializing_if = "Option::is_none")]
    custom_data_bytes: Option<usize>,
    #[serde(skip_serializing_if = "Option::is_none")]
    package: Option<&'a str>,
    #[serde(skip_serializing_if = "Option::is_none")]
    nested: Option<Report<'a>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    function_count_bytes: Option<usize>,
}

#[derive(Serialize)]
struct Function<'a> {
    index: u32,
    name: Option<&'a str>,
    exports: Vec<&'a str>,
    body_bytes: usize,
    length_prefix_bytes: usize,
}

#[derive(Serialize)]
struct Memory {
    imported: bool,
    minimum_pages: u64,
    maximum_pages: Option<u64>,
    page_bytes: u32,
}

impl Memory {
    fn new(ty: MemoryType, imported: bool) -> Self {
        Self {
            imported,
            minimum_pages: ty.initial,
            maximum_pages: ty.maximum,
            page_bytes: ty.page_size(),
        }
    }
}

fn charge(budget: &mut usize) -> Result<()> {
    *budget = budget
        .checked_sub(1)
        .ok_or("size report exceeds 250000 records")?;
    Ok(())
}

// Read the v1 package envelope as borrowed ranges. No package linking,
// execution or allocation from a declared export count is necessary.
fn bundle(data: &[u8]) -> Result<(&str, &[u8])> {
    let mut reader = BinaryReader::new(data, 0);
    if reader.read_bytes(2)? != [1, 0] {
        return Err("unsupported bundled dependency version".into());
    }
    let module = reader.read_string()?;
    if module
        .strip_prefix("memobits:package:")
        .is_none_or(|s| s.trim().is_empty())
    {
        return Err("invalid bundled dependency name".into());
    }
    let mut previous = None;
    for _ in 0..reader.read_var_u32()? {
        let alias = reader.read_string()?;
        let mut chars = alias.chars();
        if !chars
            .next()
            .is_some_and(|c| c.is_ascii_alphabetic() || c == '_')
            || !chars.all(|c| c.is_ascii_alphanumeric() || c == '_')
            || previous.is_some_and(|p| p >= alias)
        {
            return Err("invalid bundled export list".into());
        }
        previous = Some(alias);
    }
    let len = reader.read_var_u32()? as usize;
    let child = reader.read_bytes(len)?;
    if !reader.eof() || !Parser::is_core_wasm(child) {
        return Err("invalid bundled Core module".into());
    }
    Ok((module, child))
}

fn section_kind(component: bool, id: u8) -> Result<&'static str> {
    let kinds: &[&str] = if component {
        &[
            "custom",
            "core-module",
            "core-instance",
            "core-type",
            "component",
            "instance",
            "alias",
            "type",
            "canonical",
            "start",
            "import",
            "export",
        ]
    } else {
        &[
            "custom",
            "type",
            "import",
            "function",
            "table",
            "memory",
            "global",
            "export",
            "start",
            "element",
            "code",
            "data",
            "data-count",
            "tag",
        ]
    };
    kinds
        .get(id as usize)
        .copied()
        .ok_or_else(|| "unknown section".into())
}

fn measure<'a>(
    bytes: &'a [u8],
    depth: usize,
    validate: bool,
    budget: &mut usize,
) -> Result<Report<'a>> {
    if depth > 16 {
        return Err("size nesting exceeds 16 levels".into());
    }
    // Component validation already includes its child modules. Bundled
    // packages live inside opaque custom sections and need separate checks.
    if validate {
        Validator::new().validate_all(bytes)?;
    }
    let component = Parser::is_component(bytes);
    let mut report = Report {
        encoding: if component { "component" } else { "core" },
        total_bytes: bytes.len(),
        header_bytes: 8,
        sections: Vec::new(),
        memories: Vec::new(),
        imported_functions: 0,
        functions: Vec::new(),
    };
    let mut names = BTreeMap::new();
    let mut exports = BTreeMap::<u32, Vec<&str>>::new();
    let mut packages = BTreeSet::new();
    let mut parser = Parser::new(0);
    let mut offset = 0;
    loop {
        let start = offset;
        let Chunk::Parsed { payload, consumed } = parser.parse(&bytes[offset..], true)? else {
            return Err("incomplete Wasm".into());
        };
        offset += consumed;
        let Some((id, range)) = payload.as_section() else {
            match payload {
                Payload::End(_) => break,
                Payload::CodeSectionEntry(body) => {
                    charge(budget)?;
                    let body_bytes = body.as_bytes().len();
                    report.functions.push(Function {
                        index: report.imported_functions + report.functions.len() as u32,
                        name: None,
                        exports: Vec::new(),
                        body_bytes,
                        length_prefix_bytes: consumed
                            .checked_sub(body_bytes)
                            .ok_or("invalid function body")?,
                    });
                }
                Payload::Version { .. } => (),
                _ => return Err("unexpected Wasm payload".into()),
            }
            continue;
        };
        charge(budget)?;
        if range.start < start as u64 || range.end > bytes.len() as u64 || range.end < range.start {
            return Err("invalid section bounds".into());
        }
        let mut section = Section {
            kind: section_kind(component, id)?,
            offset: start,
            total_bytes: range.end as usize - start,
            framing_bytes: range.start as usize - start,
            payload_bytes: (range.end - range.start) as usize,
            custom_name: None,
            custom_data_bytes: None,
            package: None,
            nested: None,
            function_count_bytes: None,
        };
        match payload {
            Payload::ModuleSection { .. } | Payload::ComponentSection { .. } => {
                offset = range.end as usize;
                section.nested = Some(measure(
                    &bytes[range.start as usize..offset],
                    depth + 1,
                    false,
                    budget,
                )?);
            }
            Payload::CustomSection(custom) => {
                section.custom_name = Some(custom.name());
                section.custom_data_bytes = Some(custom.data().len());
                if custom.name() == memobits_package_abi::BUNDLED_DEPENDENCY_SECTION {
                    let (module, child) = bundle(custom.data())?;
                    if !packages.insert(module) {
                        return Err("duplicate bundled dependency".into());
                    }
                    section.package = Some(module);
                    section.nested = Some(measure(child, depth + 1, true, budget)?);
                } else if !component {
                    if let KnownCustom::Name(reader) = custom.as_known() {
                        for subsection in reader {
                            if let Name::Function(map) = subsection? {
                                for item in map {
                                    charge(budget)?;
                                    let item = item?;
                                    if names.insert(item.index, item.name).is_some() {
                                        return Err("duplicate function name index".into());
                                    }
                                }
                            }
                        }
                    }
                }
            }
            Payload::CodeSectionStart { size, .. } => {
                section.function_count_bytes = Some(
                    section
                        .payload_bytes
                        .checked_sub(size as usize)
                        .ok_or("invalid code section")?,
                );
            }
            Payload::ImportSection(imports) => {
                for item in imports.into_imports() {
                    charge(budget)?;
                    match item?.ty {
                        TypeRef::Func(_) | TypeRef::FuncExact(_) => report.imported_functions += 1,
                        TypeRef::Memory(ty) => report.memories.push(Memory::new(ty, true)),
                        _ => (),
                    }
                }
            }
            Payload::MemorySection(memories) => {
                for ty in memories {
                    charge(budget)?;
                    report.memories.push(Memory::new(ty?, false));
                }
            }
            Payload::ExportSection(items) => {
                for item in items {
                    let item = item?;
                    if item.kind == ExternalKind::Func {
                        charge(budget)?;
                        exports.entry(item.index).or_default().push(item.name);
                    }
                }
            }
            _ => (),
        }
        report.sections.push(section);
    }
    if report.header_bytes + report.sections.iter().map(|s| s.total_bytes).sum::<usize>()
        != bytes.len()
    {
        return Err("section sizes do not cover the artifact".into());
    }
    if names
        .keys()
        .any(|&i| i >= report.imported_functions + report.functions.len() as u32)
    {
        return Err("out-of-range function name index".into());
    }
    for function in &mut report.functions {
        function.name = names
            .remove(&function.index)
            .filter(|name| !name.is_empty());
        function.exports = exports.remove(&function.index).unwrap_or_default();
    }
    report
        .functions
        .sort_by_key(|f| (Reverse(f.body_bytes), f.index));
    Ok(report)
}

impl Report<'_> {
    fn render(&self, out: &mut String, depth: usize) {
        let indent = "  ".repeat(depth);
        writeln!(
            out,
            "{indent}{}  {} bytes ({} header)",
            self.encoding, self.total_bytes, self.header_bytes
        )
        .unwrap();
        for s in &self.sections {
            write!(
                out,
                "{indent}  {:>9}  {} ({} framing + {} payload)",
                s.total_bytes, s.kind, s.framing_bytes, s.payload_bytes
            )
            .unwrap();
            if let Some(name) = s.custom_name {
                write!(out, " {name:?}").unwrap();
            }
            if let Some(package) = s.package {
                write!(out, " {package:?}").unwrap();
            }
            if let Some(n) = s.function_count_bytes {
                write!(out, " including {n} function count bytes").unwrap();
            }
            out.push('\n');
            if let Some(child) = &s.nested {
                child.render(out, depth + 2);
            }
        }
        for (index, m) in self.memories.iter().enumerate() {
            let maximum = m
                .maximum_pages
                .map_or_else(|| "unspecified".to_owned(), |n| n.to_string());
            let origin = if m.imported { "imported" } else { "defined" };
            writeln!(
                out,
                "{indent}  memory #{index} {origin} min {} max {maximum} pages ({} bytes/page)",
                m.minimum_pages, m.page_bytes
            )
            .unwrap();
        }
        for f in &self.functions {
            write!(
                out,
                "{indent}  function #{}  {} body bytes + {} length bytes",
                f.index, f.body_bytes, f.length_prefix_bytes
            )
            .unwrap();
            if let Some(name) = f.name {
                write!(out, " {name:?}").unwrap();
            }
            if !f.exports.is_empty() {
                write!(out, " exports {:?}", f.exports).unwrap();
            } else if f.name.is_none() {
                out.push_str(" <private name unavailable>");
            }
            out.push('\n');
        }
    }
}
