//! Revision-local indexes over the editor snapshot. Always emit client URIs
//! and UTF-16 coordinates, including edits to unsaved documents.
use super::*;
pub(super) const LEGEND: &[&str] = &[
    "keyword",
    "type",
    "function",
    "variable",
    "number",
    "string",
    "property",
    "interface",
];

#[derive(Default)]
pub(super) struct LocalIndex {
    pub(super) declarations: Vec<LocalSymbol>,
    pub(super) restricted: BTreeSet<usize>,
    pub(super) uses: Vec<(String, Span)>,
}
impl LocalIndex {
    pub(super) fn normalize_uses(&mut self, text: &str) {
        for (name, span) in &mut self.uses {
            if name.starts_with('\0') {
                continue;
            }
            if let Some(exact) = word_span(text, *span, name) {
                *span = exact;
            }
        }
    }
    pub(super) fn push(&mut self, symbol: LocalSymbol) {
        self.declarations.push(symbol);
    }
    fn binding(&self, name: &str, offset: usize) -> Option<Span> {
        self.declarations
            .iter()
            .filter(|d| {
                d.name == name
                    && (d.span.start <= offset && offset < d.span.end
                        || d.scope_start <= offset
                            && offset < d.scope_end
                            && d.visible_from <= offset)
            })
            .max_by_key(|d| d.span.start)
            .map(|d| d.span)
    }
}

fn keyword(name: &str) -> bool {
    matches!(
        name,
        "pub"
            | "fn"
            | "use"
            | "as"
            | "type"
            | "let"
            | "var"
            | "borrow"
            | "share"
            | "return"
            | "loop"
            | "loop_counter"
            | "break"
            | "continue"
            | "if"
            | "else"
            | "true"
            | "false"
            | "while"
            | "struct"
            | "enum"
            | "import"
            | "export"
            | "match"
            | "try"
            | "const"
            | "interface"
            | "extend"
            | "extern"
            | "test"
            | "in"
            | "where"
    )
}

fn semantic(text: &str, canceled: &AtomicBool) -> Value {
    let tokens = memobits_syntax::lex(SourceId(0), text).tokens;
    let mut data = Vec::new();
    let (mut line, mut col, mut last_line, mut last_col, mut cursor) =
        (0usize, 0usize, 0usize, 0usize, 0usize);
    for (i, t) in tokens.iter().enumerate() {
        if canceled.load(Ordering::Relaxed) {
            return Value::Null;
        }
        let previous = i
            .checked_sub(1)
            .and_then(|j| tokens.get(j))
            .map(|t| &text[t.span.start..t.span.end]);
        let next = tokens.get(i + 1).map(|t| &text[t.span.start..t.span.end]);
        let kind = match &t.kind {
            TokenKind::Number(_) => 4,
            TokenKind::StringLiteral(_)
            | TokenKind::RawStringLiteral(_)
            | TokenKind::CharLiteral(_) => 5,
            TokenKind::Word(w) => match previous {
                Some("fn") => 2,
                Some("type") => 1,
                Some("interface") => 7,
                Some("." | "?.") if next != Some("(") => 6,
                _ if keyword(w) => 0,
                _ if matches!(
                    w.as_str(),
                    "i8" | "i16"
                        | "i32"
                        | "i64"
                        | "u8"
                        | "u16"
                        | "u32"
                        | "u64"
                        | "f32"
                        | "f64"
                        | "bool"
                        | "string"
                        | "char"
                ) =>
                {
                    1
                }
                _ if next == Some("(") => 2,
                _ => 3,
            },
            _ => continue,
        };
        for ch in text[cursor..t.span.start].chars() {
            if ch == '\n' {
                line += 1;
                col = 0;
            } else {
                col += ch.len_utf16();
            }
        }
        cursor = t.span.start;
        let value = &text[t.span.start..t.span.end];
        if value.contains(['\r', '\n']) || value.is_empty() {
            continue;
        }
        data.extend([
            line - last_line,
            if line == last_line {
                col - last_col
            } else {
                col
            },
            value.encode_utf16().count(),
            kind,
            0,
        ]);
        last_line = line;
        last_col = col;
    }
    json!({"data":data})
}

// A path can include parentheses or appear inside an interpolation. Use
// the lexed identifier only, without adjacent comments or punctuation.
fn word_span(text: &str, span: Span, name: &str) -> Option<Span> {
    let fragment = text.get(span.start..span.end)?;
    if fragment == name {
        return Some(span);
    }
    if !fragment.contains(name) {
        return None;
    }
    let token = memobits_syntax::lex(span.source, fragment)
        .tokens
        .into_iter()
        .rfind(|t| matches!(&t.kind,TokenKind::Word(n) if n==name))?;
    Some(Span {
        source: span.source,
        start: span.start + token.span.start,
        end: span.start + token.span.end,
    })
}

struct Occurrence {
    uri: String,
    span: Span,
    declaration: bool,
    edit: bool,
}

impl Server {
    pub(super) fn language_feature(
        &self,
        method: &str,
        params: &Value,
        canceled: &AtomicBool,
    ) -> Value {
        let Some(uri) = params.pointer("/textDocument/uri").and_then(Value::as_str) else {
            return Value::Null;
        };
        let Some(doc) = self.documents.get(uri) else {
            return Value::Null;
        };
        if method == "textDocument/codeAction" {
            return Value::Array(
                self.quick_fix(uri, doc, params, canceled)
                    .into_iter()
                    .collect(),
            );
        }
        if method == "textDocument/semanticTokens/full" {
            return semantic(&doc.text, canceled);
        }
        let rename = method == "textDocument/rename";
        let Some(offset) = params
            .get("position")
            .and_then(|p| position_offset(&doc.text, p))
        else {
            return Value::Null;
        };
        let Some(mut uses) = self.occurrences(uri, doc, offset, rename, canceled) else {
            return if rename { Value::Null } else { json!([]) };
        };
        uses.sort_by(|a, b| (&a.uri, a.span.start).cmp(&(&b.uri, b.span.start)));
        uses.dedup_by(|a, b| a.uri == b.uri && a.span == b.span);
        if rename {
            let Some(new) = params
                .get("newName")
                .and_then(Value::as_str)
                .filter(|s| identifier(s) && !keyword(s) && *s != "_")
            else {
                return Value::Null;
            };
            let mut edits: BTreeMap<&str, Vec<Value>> = BTreeMap::new();
            for site in &uses {
                if !site.edit {
                    continue;
                }
                let doc = &self.documents[&site.uri];
                let client = self.client_uri(&site.uri);
                if !edits.contains_key(client)
                    && doc
                        .text
                        .split(|c: char| !c.is_ascii_alphanumeric() && c != '_')
                        .any(|w| w == new)
                {
                    return Value::Null;
                }
                edits
                    .entry(client)
                    .or_default()
                    .push(json!({"range":range_json(&doc.text,site.span),"newText":new}));
            }
            if !self.check_rename(uri, &uses, new, canceled) {
                return Value::Null;
            }
            return json!({"changes":edits});
        }
        let include = params.pointer("/context/includeDeclaration") == Some(&Value::Bool(true));
        Value::Array(uses.iter().filter(|o|include||!o.declaration).map(|site|json!({"uri":self.client_uri(&site.uri),"range":range_json(&self.documents[&site.uri].text,site.span)})).collect())
    }

    // Only a single, explicit parser expectation can authorize an insertion.
    // Derive both the diagnostic and replacement from the captured revision.
    fn quick_fix(
        &self,
        uri: &str,
        doc: &Document,
        params: &Value,
        canceled: &AtomicBool,
    ) -> Option<Value> {
        const MAX_BYTES: usize = 256 * 1024;
        let version = doc.version?;
        let client = self.open_documents.get(uri)?;
        if !self.quick_fixes
            || !doc.version_trusted
            || !doc.edit_session.load(Ordering::Relaxed)
            || doc.text.len() > MAX_BYTES
            || canceled.load(Ordering::Relaxed)
            || !uri.ends_with(".mb")
            || sdk_document(uri)
        {
            return None;
        }
        if let Some(only) = params.pointer("/context/only") {
            if !only.as_array()?.iter().any(|kind| kind == "quickfix") {
                return None;
            }
        }
        let coordinate = |key: &str| {
            let position = params.get("range")?.get(key)?;
            let (offset, exact) = position_with_accuracy(&doc.text, position)?;
            exact.then_some(offset)
        };
        let start = coordinate("start")?;
        let end = coordinate("end")?;
        let [error] = doc.parsed().diagnostics.as_slice() else {
            return None;
        };
        let span = error.span?;
        if start > end || start > span.end || end < span.start || error.code.to_string() != "SE002"
        {
            return None;
        }
        let punctuation = match error.message.as_str() {
            "expected ';'" => ";",
            "expected ':'" => ":",
            "expected ','" => ",",
            _ => return None,
        };
        let diagnostic = diagnostic_json(error, &doc.text);
        let supplied = params.pointer("/context/diagnostics")?.as_array()?;
        if supplied.len() > 64
            || !supplied.is_empty()
                && !supplied.iter().any(|d| {
                    ["source", "code", "range", "message"]
                        .iter()
                        .all(|&key| d[key] == diagnostic[key])
                })
        {
            return None;
        }
        // Insert before comments and whitespace. A nested interpolation
        // diagnostic has no matching outer token and cannot authorize edits.
        let tokens = doc.tokens();
        let index = tokens.iter().position(|token| token.span == span)?;
        let at = tokens.get(index.checked_sub(1)?)?.span.end;
        if at > span.start || !doc.text.is_char_boundary(at) || canceled.load(Ordering::Relaxed) {
            return None;
        }
        let mut edited = doc.text.clone();
        edited.insert_str(at, punctuation);
        if !memobits_syntax::parse(SourceId(0), &edited)
            .diagnostics
            .is_empty()
        {
            return None;
        }
        let pos = offset_position(&doc.text, at);
        Some(json!({
            "title":format!("Insert missing '{punctuation}'"),
            "kind":"quickfix", "diagnostics":[diagnostic],
            "edit":{"documentChanges":[{
                "textDocument":{"uri":client,"version":version},
                "edits":[{"range":{"start":pos,"end":pos},"newText":punctuation}]
            }]}
        }))
    }

    fn check_rename(
        &self,
        uri: &str,
        sites: &[Occurrence],
        new: &str,
        canceled: &AtomicBool,
    ) -> bool {
        let Some(path) = uri_to_path(uri) else {
            return false;
        };
        let Some(root) = self.workspace_for_file(&path) else {
            return false;
        };
        let Ok(mut project) = crate::web_project::load(root, None, None) else {
            return false;
        };
        let mut overrides = self.source_overrides();
        // Edits are sorted by document and byte position. Work backwards so
        // replacing a name never shifts any remaining span in that document.
        for site in sites.iter().rev().filter(|s| s.edit) {
            if canceled.load(Ordering::Relaxed) {
                return false;
            }
            let Some(path) = uri_to_path(&site.uri).and_then(|p| canonicalize_file_path(&p)) else {
                return false;
            };
            let Some(source) = overrides.get_mut(&path) else {
                return false;
            };
            if source.get(site.span.start..site.span.end).is_none() {
                return false;
            }
            source.replace_range(site.span.start..site.span.end, new);
        }
        self.add_open_modules(&mut project, &overrides);
        let allowed = project
            .modules
            .iter()
            .filter(|m| m.path.starts_with(&project.source_root))
            .filter_map(|m| path_to_uri(&m.path).ok())
            .collect::<BTreeSet<_>>();
        if sites
            .iter()
            .any(|site| site.edit && !allowed.contains(&site.uri))
        {
            return false;
        }
        let Ok(graph) = self.declared_graph(root, project, overrides.clone()) else {
            return false;
        };
        let compilation = graph.compilation();
        let resolution = memobits_compiler::Request {
            compilation: &compilation,
            target: Target::Test,
            sources: &overrides,
        }
        .resolve();
        resolution.diagnostics.is_empty()
            && !canceled.load(Ordering::Relaxed)
            && memobits_analysis::check_resolved_types(&compilation.project, &resolution).is_empty()
    }

    fn occurrences(
        &self,
        uri: &str,
        doc: &Document,
        offset: usize,
        rename: bool,
        canceled: &AtomicBool,
    ) -> Option<Vec<Occurrence>> {
        let index = self.local_index(doc);
        let located = index
            .uses
            .iter()
            .find(|(_, span)| span.start <= offset && offset < span.end)
            .map(|(name, _)| name)
            .or_else(|| {
                index
                    .declarations
                    .iter()
                    .find(|d| d.span.start <= offset && offset < d.span.end)
                    .map(|d| &d.name)
            });
        if let Some((name, decl)) = located.and_then(|n| index.binding(n, offset).map(|d| (n, d))) {
            if rename && index.restricted.contains(&decl.start) {
                return None;
            }
            let mut sites = vec![Occurrence {
                uri: uri.into(),
                span: decl,
                declaration: true,
                edit: true,
            }];
            for (other, span) in &index.uses {
                if canceled.load(Ordering::Relaxed) {
                    return None;
                }
                if other == name && index.binding(name, span.start) == Some(decl) {
                    if doc.text.get(span.start..span.end) != Some(name) {
                        return None;
                    }
                    sites.push(Occurrence {
                        uri: uri.into(),
                        span: *span,
                        declaration: false,
                        edit: true,
                    });
                }
            }
            return Some(sites);
        }
        self.project_occurrences(uri, offset, rename, canceled)
    }
}

impl Server {
    fn project_occurrences(
        &self,
        uri: &str,
        offset: usize,
        rename: bool,
        canceled: &AtomicBool,
    ) -> Option<Vec<Occurrence>> {
        let path = uri_to_path(uri)?;
        let root = self.workspace_for_file(&path)?;
        let mut project = crate::web_project::load(root, None, None).ok()?;
        let overrides = self.source_overrides();
        self.add_open_modules(&mut project, &overrides);
        let graph = self.declared_graph(root, project, overrides.clone()).ok()?;
        let compilation = graph.compilation();
        let resolution = memobits_compiler::Request {
            compilation: &compilation,
            target: Target::Test,
            sources: &overrides,
        }
        .resolve();
        if canceled.load(Ordering::Relaxed) || (rename && !resolution.diagnostics.is_empty()) {
            return None;
        }
        let table = &resolution.symbols;
        let mut all: BTreeMap<memobits_resolve::SymbolId, Vec<Occurrence>> = BTreeMap::new();
        let mut selected = None;
        for (source_module, source) in &resolution.modules {
            if canceled.load(Ordering::Relaxed) {
                return None;
            }
            let Ok(key) = path_to_uri(&source.path) else {
                continue;
            };
            if !self.documents.contains_key(&key) {
                continue;
            }
            let (parsed, tokens) = memobits_syntax::parse_with_tokens(source.id, &source.text);
            let mut record = |id, span: Span, declaration, edit| {
                if key == uri && span.start <= offset && offset < span.end {
                    selected = Some(id);
                }
                all.entry(id).or_default().push(Occurrence {
                    uri: key.clone(),
                    span,
                    declaration,
                    edit,
                });
            };
            for sym in table
                .symbols()
                .iter()
                .filter(|s| s.span.source == source.id && !s.name.contains('\0'))
            {
                if let Some(span) = declaration_span(&tokens, &sym.name, sym.span) {
                    record(sym.id, span, true, true);
                }
            }
            // The resolver indexes value/type uses. Import declarations are
            // separate occurrences, including members of grouped imports.
            for item in parsed.module.items {
                let ItemKind::Use { path, .. } = item.kind else {
                    continue;
                };
                let Some(name) = path.last() else {
                    continue;
                };
                let expanded =
                    memobits_resolve::expand_package_path(source_module, &path, &compilation);
                let Some((resolved_name, parts)) = expanded.split_last() else {
                    continue;
                };
                let module = parts.join("::");
                let target = table.lookup(&module, resolved_name).or_else(|| {
                    resolution
                        .resolve_reexport(&module, resolved_name)
                        .and_then(|(module, target)| table.lookup(&module, &target))
                });
                let Some(target) = target else { continue };
                let first = tokens.partition_point(|t| t.span.end <= item.span.start);
                for (i, t) in tokens
                    .iter()
                    .enumerate()
                    .skip(first)
                    .take_while(|(_, t)| t.span.start < item.span.end)
                {
                    if matches!(&t.kind,TokenKind::Word(w) if w==name)
                        && i > 0
                        && !matches!(&tokens[i-1].kind,TokenKind::Word(w) if w=="as")
                        && !matches!(tokens.get(i+1).map(|t|&t.kind),Some(TokenKind::Symbol(s)) if s=="::")
                    {
                        record(target, t.span, false, table.get(target)?.name == *name);
                    }
                }
            }
            for site in table
                .references()
                .iter()
                .filter(|r| r.span.source == source.id)
            {
                let sym = table.get(site.target)?;
                if let Some(exact) = word_span(&source.text, site.span, &sym.name) {
                    record(site.target, exact, false, true);
                } else if let Some(fragment) = source.text.get(site.span.start..site.span.end) {
                    if let Some(alias) = memobits_syntax::lex(source.id, fragment)
                        .tokens
                        .into_iter()
                        .rfind(|t| matches!(t.kind, TokenKind::Word(_)))
                    {
                        let span = Span {
                            source: source.id,
                            start: site.span.start + alias.span.start,
                            end: site.span.start + alias.span.end,
                        };
                        record(site.target, span, false, false);
                    }
                }
            }
        }
        let id = selected?;
        let symbol = table.get(id)?;
        if rename {
            // A source edit cannot update a manifest entry, exported package
            // contract, host binding or references in another package.
            let manifest = &graph.root.project.manifest;
            let full = format!("{}::{}", symbol.module, symbol.name);
            let input = crate::web_project::manifest_text(&graph.root.project)?;
            if memobits_project::Manifest::names_definition(&input, &full).ok()?
                || compilation
                    .namespace_for_module
                    .get(&symbol.module)
                    .is_none_or(|ns| !ns.is_empty())
                || manifest.package.entry.as_ref() == Some(&full)
                || manifest
                    .export
                    .values()
                    .chain(manifest.prelude.values())
                    .any(|p| p == &full)
                || matches!(symbol.kind, memobits_resolve::SymbolKind::ExternFunction)
            {
                return None;
            }
        }
        let uses = all.remove(&id)?;
        uses.iter().any(|u| u.declaration).then_some(uses)
    }
}
