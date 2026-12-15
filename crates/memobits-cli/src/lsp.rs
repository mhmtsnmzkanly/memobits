use super::external_sources::ExternalSourceBuilds;
#[path = "file_uri.rs"]
mod file_uri;
use file_uri::{path_to_uri, uri_to_path};
use memobits_diagnostics::{Diagnostic, Severity, SourceId, Span};
use memobits_project::{discover_modules, Module as ProjectModule, PackageGraph, Project};
use memobits_resolve::{resolve_packages_with_source_overrides, Target};
use memobits_syntax::{Expr, ExprKind, ItemKind, Pattern, PatternKind, StatementKind, TokenKind};
use serde_json::{json, Value};
use std::{
    collections::{BTreeMap, BTreeSet},
    ffi::OsString,
    fs,
    io::{self, BufRead, BufReader, Write},
    panic::{self, AssertUnwindSafe},
    path::{Path, PathBuf},
    sync::{
        atomic::{AtomicBool, Ordering},
        mpsc, Arc, Mutex,
    },
    thread,
};

#[derive(Clone)]
struct Document {
    text: String,
    version: Option<i64>,
}

#[derive(Clone)]
struct Symbol {
    name: String,
    module: Option<String>,
    uri: String,
    range: Value,
    kind: u32,
}

#[derive(Clone)]
struct LocalSymbol {
    name: String,
    span: Span,
    visible_from: usize,
    scope_start: usize,
    scope_end: usize,
}

#[derive(Clone)]
struct Server {
    roots: BTreeMap<String, PathBuf>,
    documents: BTreeMap<String, Document>,
    open_documents: BTreeSet<String>,
    shutdown: bool,
}

enum LoopEvent {
    Message(Value),
    Eof,
    ReadError(String),
    RequestFinished {
        id: Value,
        method: String,
        /// `Err` carries the message of a panic in the request handler.
        result: Result<Value, String>,
        canceled: Arc<AtomicBool>,
    },
}

#[derive(Default)]
struct CancellationState {
    pending: BTreeMap<String, Arc<AtomicBool>>,
    requested: BTreeSet<String>,
}

#[derive(Clone, Default)]
struct CancellationRegistry(Arc<Mutex<CancellationState>>);

impl CancellationRegistry {
    fn register(&self, id: &Value) -> Arc<AtomicBool> {
        let key = request_key(id);
        let mut state = self.0.lock().expect("LSP cancellation registry poisoned");
        let canceled = state.requested.remove(&key);
        let token = Arc::new(AtomicBool::new(canceled));
        state.pending.insert(key, token.clone());
        token
    }

    fn cancel(&self, id: &Value) {
        let key = request_key(id);
        let mut state = self.0.lock().expect("LSP cancellation registry poisoned");
        if let Some(token) = state.pending.get(&key) {
            token.store(true, Ordering::Relaxed);
        } else {
            state.requested.insert(key);
        }
    }

    fn finish(&self, id: &Value) {
        self.0
            .lock()
            .expect("LSP cancellation registry poisoned")
            .pending
            .remove(&request_key(id));
    }
}

pub(super) fn run(arguments: Vec<OsString>) -> Result<(), String> {
    if !arguments.is_empty() {
        return Err("usage: mb lsp (communicates over stdin/stdout)".into());
    }
    let stdout = io::stdout();
    let mut output = stdout.lock();
    let (sender, receiver) = mpsc::channel();
    let reader_sender = sender.clone();
    let cancellations = CancellationRegistry::default();
    let reader_cancellations = cancellations.clone();
    thread::spawn(move || {
        let stdin = io::stdin();
        let mut input = BufReader::new(stdin.lock());
        loop {
            match read_message(&mut input) {
                Ok(Some(message)) => {
                    if message.get("method").and_then(Value::as_str) == Some("$/cancelRequest") {
                        if let Some(id) = message.pointer("/params/id") {
                            reader_cancellations.cancel(id);
                        }
                    }
                    if reader_sender.send(LoopEvent::Message(message)).is_err() {
                        break;
                    }
                }
                Ok(None) => {
                    let _ = reader_sender.send(LoopEvent::Eof);
                    break;
                }
                Err(error) => {
                    let _ = reader_sender.send(LoopEvent::ReadError(error.to_string()));
                    break;
                }
            }
        }
    });
    let mut server = Server {
        roots: BTreeMap::new(),
        documents: BTreeMap::new(),
        open_documents: BTreeSet::new(),
        shutdown: false,
    };
    let mut active_requests = 0usize;
    let mut exit_requested = false;
    let mut input_eof = false;
    loop {
        let event = receiver.recv().map_err(|error| error.to_string())?;
        let message = match event {
            LoopEvent::Eof => {
                input_eof = true;
                if active_requests == 0 {
                    return Ok(());
                }
                continue;
            }
            LoopEvent::ReadError(error) => return Err(error),
            LoopEvent::RequestFinished {
                id,
                method,
                result,
                canceled,
            } => {
                active_requests = active_requests.saturating_sub(1);
                cancellations.finish(&id);
                let response = match result {
                    _ if canceled.load(Ordering::Relaxed) => {
                        json!({ "jsonrpc": "2.0", "id": id,
                            "error": { "code": -32800, "message": "Request cancelled" } })
                    }
                    Err(message) => json!({ "jsonrpc": "2.0", "id": id,
                        "error": { "code": -32603, "message": message } }),
                    Ok(result) if method == "textDocument/completion" => {
                        json!({ "jsonrpc": "2.0", "id": id,
                            "result": { "isIncomplete": false, "items": result } })
                    }
                    Ok(result) => json!({ "jsonrpc": "2.0", "id": id, "result": result }),
                };
                write_message(&mut output, &response).map_err(|error| error.to_string())?;
                if (exit_requested || input_eof) && active_requests == 0 {
                    return Ok(());
                }
                continue;
            }
            LoopEvent::Message(message) => message,
        };
        let Some(method) = message.get("method").and_then(Value::as_str) else {
            continue;
        };
        let params = message.get("params").cloned().unwrap_or(Value::Null);
        let id = message.get("id").cloned();
        match method {
            "$/cancelRequest" => {
                // The reader thread signals the token immediately, including
                // while this loop is busy publishing diagnostics.
            }
            "initialize" => {
                server.initialize(&params);
                if let Some(id) = id {
                    write_message(
                        &mut output,
                        &json!({
                            "jsonrpc": "2.0",
                            "id": id,
                            "result": {
                                "capabilities": {
                                    "textDocumentSync": { "openClose": true, "change": 2 },
                                    "definitionProvider": true,
                                    "documentFormattingProvider": true,
                                    "completionProvider": { "triggerCharacters": [":"] },
                                    "workspace": { "workspaceFolders": { "supported": true, "changeNotifications": true } }
                                },
                                "serverInfo": { "name": "memobits-lsp", "version": env!("CARGO_PKG_VERSION") }
                            }
                        }),
                    )
                    .map_err(|error| error.to_string())?;
                }
            }
            "initialized" => {}
            "shutdown" => {
                server.shutdown = true;
                if let Some(id) = id {
                    write_message(
                        &mut output,
                        &json!({ "jsonrpc": "2.0", "id": id, "result": null }),
                    )
                    .map_err(|error| error.to_string())?;
                }
            }
            "exit" => {
                if !server.shutdown {
                    return Err("exit received before shutdown".into());
                }
                if active_requests == 0 {
                    return Ok(());
                }
                exit_requested = true;
            }
            "textDocument/didOpen" => {
                server.did_open(&params);
                server
                    .publish_all(&mut output)
                    .map_err(|error| error.to_string())?;
            }
            "textDocument/didChange" => {
                server.did_change(&params);
                server
                    .publish_all(&mut output)
                    .map_err(|error| error.to_string())?;
            }
            "textDocument/didSave" => {
                server.did_save(&params);
                server
                    .publish_all(&mut output)
                    .map_err(|error| error.to_string())?;
            }
            "textDocument/didClose" => {
                if let Some(uri) = params.pointer("/textDocument/uri").and_then(Value::as_str) {
                    server.documents.remove(uri);
                    server.open_documents.remove(uri);
                    if let Some(path) = uri_to_path(uri) {
                        server.load_path(&path);
                    }
                    write_message(
                        &mut output,
                        &json!({
                            "jsonrpc": "2.0",
                            "method": "textDocument/publishDiagnostics",
                            "params": { "uri": uri, "diagnostics": [] }
                        }),
                    )
                    .map_err(|error| error.to_string())?;
                }
            }
            "workspace/didChangeWorkspaceFolders" => {
                server
                    .did_change_workspace_folders(&params, &mut output)
                    .map_err(|error| error.to_string())?;
            }
            "textDocument/definition" => {
                if let Some(id) = id {
                    active_requests += 1;
                    let canceled = cancellations.register(&id);
                    spawn_request(
                        &server,
                        &sender,
                        id,
                        "textDocument/definition",
                        params,
                        canceled,
                        |server, params, canceled| server.definition(params, canceled),
                    );
                }
            }
            "textDocument/completion" => {
                if let Some(id) = id {
                    active_requests += 1;
                    let canceled = cancellations.register(&id);
                    spawn_request(
                        &server,
                        &sender,
                        id,
                        "textDocument/completion",
                        params,
                        canceled,
                        |server, params, canceled| {
                            Value::Array(server.completion(params, canceled))
                        },
                    );
                }
            }
            "textDocument/formatting" => {
                if let Some(id) = id {
                    active_requests += 1;
                    let canceled = cancellations.register(&id);
                    spawn_request(
                        &server,
                        &sender,
                        id,
                        "textDocument/formatting",
                        params,
                        canceled,
                        |server, params, canceled| {
                            Value::Array(server.formatting(params, canceled))
                        },
                    );
                }
            }
            _ if id.is_some() => {
                write_message(
                    &mut output,
                    &json!({
                        "jsonrpc": "2.0",
                        "id": id,
                        "error": { "code": -32601, "message": format!("method not found: {method}") }
                    }),
                )
                .map_err(|error| error.to_string())?;
            }
            _ => {}
        }
    }
}

impl Server {
    fn initialize(&mut self, params: &Value) {
        let mut roots = params
            .get("workspaceFolders")
            .and_then(Value::as_array)
            .into_iter()
            .flatten()
            .filter_map(|folder| folder.get("uri").and_then(Value::as_str))
            .filter_map(|uri| uri_to_path(uri).map(|path| (uri.to_owned(), path)))
            .collect::<BTreeMap<_, _>>();
        if roots.is_empty() {
            if let Some(uri) = params.get("rootUri").and_then(Value::as_str) {
                if let Some(path) = uri_to_path(uri) {
                    roots.insert(uri.to_owned(), path);
                }
            }
        }
        self.set_workspace_roots(roots);
    }

    fn set_workspace_roots(&mut self, roots: BTreeMap<String, PathBuf>) {
        self.roots = roots;
        let roots = self.roots.values().cloned().collect::<Vec<_>>();
        let open_documents = self.open_documents.clone();
        self.documents.retain(|uri, _| {
            open_documents.contains(uri)
                || uri_to_path(uri)
                    .is_some_and(|path| roots.iter().any(|root| path.starts_with(root)))
        });
        let mut paths = Vec::new();
        for root in &roots {
            if let Ok(project) = Project::load(root, None) {
                if let Ok(graph) = PackageGraph::load(project) {
                    paths.extend(
                        graph
                            .compilation()
                            .project
                            .modules
                            .into_iter()
                            .map(|module| module.path),
                    );
                } else if let Ok(project) = Project::load(root, None) {
                    paths.extend(project.modules.into_iter().map(|module| module.path));
                }
            } else if let Ok(modules) = discover_modules(root) {
                paths.extend(modules.into_iter().map(|module| module.path));
            }
        }
        for path in paths {
            self.load_path(&path);
        }
    }

    fn workspace_root_for(&self, path: &Path) -> Option<&Path> {
        let path = canonical_path(path);
        self.roots
            .values()
            .filter(|root| path.starts_with(canonical_path(root)))
            .max_by_key(|root| canonical_path(root).components().count())
            .map(PathBuf::as_path)
    }

    fn did_change_workspace_folders(
        &mut self,
        params: &Value,
        output: &mut impl Write,
    ) -> io::Result<()> {
        let old_uris = self.documents.keys().cloned().collect::<BTreeSet<_>>();
        if let Some(removed) = params.pointer("/event/removed").and_then(Value::as_array) {
            for folder in removed {
                if let Some(uri) = folder.get("uri").and_then(Value::as_str) {
                    self.roots.remove(uri);
                }
            }
        }
        if let Some(added) = params.pointer("/event/added").and_then(Value::as_array) {
            for folder in added {
                if let Some(uri) = folder.get("uri").and_then(Value::as_str) {
                    if let Some(path) = uri_to_path(uri) {
                        self.roots.insert(uri.to_owned(), path);
                    }
                }
            }
        }
        self.set_workspace_roots(self.roots.clone());
        let current_uris = self.documents.keys().cloned().collect::<BTreeSet<_>>();
        for uri in old_uris.difference(&current_uris) {
            write_message(
                output,
                &json!({
                    "jsonrpc": "2.0",
                    "method": "textDocument/publishDiagnostics",
                    "params": { "uri": uri, "diagnostics": [] }
                }),
            )?;
        }
        self.publish_all(output)
    }

    fn load_path(&mut self, path: &Path) {
        if let (Ok(uri), Ok(text)) = (path_to_uri(path), fs::read_to_string(path)) {
            if self.open_documents.contains(&uri) {
                return;
            }
            self.documents.insert(
                uri,
                Document {
                    text,
                    version: None,
                },
            );
        }
    }

    fn did_open(&mut self, params: &Value) {
        let Some(document) = params.get("textDocument") else {
            return;
        };
        let (Some(uri), Some(text)) = (
            document.get("uri").and_then(Value::as_str),
            document.get("text").and_then(Value::as_str),
        ) else {
            return;
        };
        self.open_documents.insert(uri.to_owned());
        self.documents.insert(
            uri.to_owned(),
            Document {
                text: text.to_owned(),
                version: document.get("version").and_then(Value::as_i64),
            },
        );
    }

    fn did_change(&mut self, params: &Value) {
        let Some(uri) = params.pointer("/textDocument/uri").and_then(Value::as_str) else {
            return;
        };
        let Some(changes) = params.get("contentChanges").and_then(Value::as_array) else {
            return;
        };
        if let Some(document) = self.documents.get_mut(uri) {
            for change in changes {
                let Some(text) = change.get("text").and_then(Value::as_str) else {
                    continue;
                };
                let Some(range) = change.get("range") else {
                    document.text = text.to_owned();
                    continue;
                };
                let Some(start) = range
                    .get("start")
                    .and_then(|position| position_offset(&document.text, position))
                else {
                    continue;
                };
                let Some(end) = range
                    .get("end")
                    .and_then(|position| position_offset(&document.text, position))
                else {
                    continue;
                };
                if start <= end
                    && document.text.is_char_boundary(start)
                    && document.text.is_char_boundary(end)
                {
                    document.text.replace_range(start..end, text);
                }
            }
            document.version = params
                .pointer("/textDocument/version")
                .and_then(Value::as_i64);
        }
    }

    fn did_save(&mut self, params: &Value) {
        let Some(uri) = params.pointer("/textDocument/uri").and_then(Value::as_str) else {
            return;
        };
        let Some(path) = uri_to_path(uri) else {
            return;
        };
        if let Ok(text) = fs::read_to_string(path) {
            if let Some(document) = self.documents.get_mut(uri) {
                document.text = text;
            }
        }
    }

    fn publish_all(&self, output: &mut impl Write) -> io::Result<()> {
        // An internal compiler error must not take the server down: keep the
        // syntax diagnostics and report the failure on stderr (the client log).
        let mut semantic = panic::catch_unwind(AssertUnwindSafe(|| self.semantic_diagnostics()))
            .unwrap_or_else(|payload| {
                eprintln!(
                    "mb lsp: {}",
                    internal_error("semantic diagnostics", payload.as_ref())
                );
                BTreeMap::new()
            });
        for (uri, document) in &self.documents {
            let parsed = memobits_syntax::parse(SourceId(0), &document.text);
            let mut diagnostics = parsed
                .diagnostics
                .iter()
                .map(|diagnostic| diagnostic_json(diagnostic, &document.text))
                .collect::<Vec<_>>();
            diagnostics.extend(
                parsed
                    .warnings
                    .iter()
                    .map(|diagnostic| diagnostic_json(diagnostic, &document.text)),
            );
            diagnostics.extend(semantic.remove(uri).unwrap_or_default());
            let mut params = json!({ "uri": uri, "diagnostics": diagnostics });
            if let Some(version) = document.version {
                params["version"] = json!(version);
            }
            write_message(
                output,
                &json!({ "jsonrpc": "2.0", "method": "textDocument/publishDiagnostics", "params": params }),
            )?;
        }
        Ok(())
    }

    fn semantic_diagnostics(&self) -> BTreeMap<String, Vec<Value>> {
        let mut all = BTreeMap::<String, Vec<Value>>::new();
        for root in self.roots.values() {
            for (uri, diagnostics) in self.semantic_diagnostics_for_root(root) {
                all.entry(uri).or_default().extend(diagnostics);
            }
        }
        all
    }

    fn semantic_diagnostics_for_root(&self, root: &Path) -> BTreeMap<String, Vec<Value>> {
        let Ok(mut project) = Project::load(root, None) else {
            return BTreeMap::new();
        };
        let source_overrides = self.source_overrides();
        self.add_open_modules(&mut project, &source_overrides);
        let Ok(external_source_builds) =
            ExternalSourceBuilds::prepare_with_source_overrides(&project, source_overrides.clone())
        else {
            return BTreeMap::new();
        };
        let Ok(graph) = PackageGraph::load_with_source_overrides_and_external_artifacts(
            project,
            source_overrides.clone(),
            external_source_builds.artifacts(),
        ) else {
            return BTreeMap::new();
        };
        let compilation = graph.compilation();
        let project = &compilation.project;
        let resolution = resolve_packages_with_source_overrides(
            &compilation,
            Target::Application,
            &source_overrides,
        );
        let mut diagnostics = resolution.diagnostics.clone();
        if diagnostics.is_empty() {
            diagnostics.extend(memobits_analysis::check_resolved_types(
                project,
                &resolution,
            ));
            if diagnostics.is_empty() {
                match memobits_analysis::lower_resolved(project, &resolution) {
                    Ok(program) => {
                        diagnostics.extend(memobits_ownership::check_ownership(&program))
                    }
                    Err(lowering_diagnostics) => diagnostics.extend(lowering_diagnostics),
                }
            } else if let Err(recovered) = memobits_analysis::lower_resolved_for_check(
                project,
                &resolution,
                memobits_ownership::check_ownership,
            ) {
                // Keep the original type diagnostics and add only ownership
                // findings from validated diagnostic IR, avoiding duplicates.
                diagnostics.extend(recovered.into_iter().filter(|diagnostic| {
                    diagnostic.code.category() == memobits_diagnostics::Category::Borrow
                }));
            }
        }
        let mut by_uri = BTreeMap::<String, Vec<Value>>::new();
        for diagnostic in diagnostics {
            let Some(span) = diagnostic.span else {
                continue;
            };
            let Some(source) = resolution
                .modules
                .values()
                .find(|source| source.id == span.source)
            else {
                continue;
            };
            let Ok(uri) = path_to_uri(&source.path) else {
                continue;
            };
            by_uri
                .entry(uri)
                .or_default()
                .push(diagnostic_json(&diagnostic, &source.text));
        }
        for warning in &resolution.warnings {
            let Some(span) = warning.span else {
                continue;
            };
            let Some(source) = resolution
                .modules
                .values()
                .find(|source| source.id == span.source)
            else {
                continue;
            };
            if let Ok(uri) = path_to_uri(&source.path) {
                by_uri
                    .entry(uri)
                    .or_default()
                    .push(diagnostic_json(warning, &source.text));
            }
        }
        by_uri
    }

    fn source_overrides(&self) -> BTreeMap<PathBuf, String> {
        self.documents
            .iter()
            .filter_map(|(uri, document)| {
                let path = uri_to_path(uri)?;
                let path = canonicalize_file_path(&path)?;
                Some((path, document.text.clone()))
            })
            .collect()
    }

    fn add_open_modules(
        &self,
        project: &mut Project,
        source_overrides: &BTreeMap<PathBuf, String>,
    ) {
        for path in source_overrides.keys() {
            if !path.starts_with(&project.source_root)
                || path.extension().is_none_or(|ext| ext != "mb")
            {
                continue;
            }
            let Ok(relative) = path.strip_prefix(&project.source_root) else {
                continue;
            };
            let mut parts = relative
                .components()
                .filter_map(|component| component.as_os_str().to_str())
                .map(str::to_owned)
                .collect::<Vec<_>>();
            let Some(filename) = parts.pop() else {
                continue;
            };
            let Some(stem) = Path::new(&filename)
                .file_stem()
                .and_then(|stem| stem.to_str())
            else {
                continue;
            };
            if parts.iter().any(|part| !identifier(part)) || !identifier(stem) {
                continue;
            }
            parts.push(stem.to_owned());
            let name = parts.join("::");
            if !project.modules.iter().any(|module| module.name == name) {
                project.modules.push(ProjectModule {
                    name,
                    path: path.clone(),
                });
            }
        }
        project
            .modules
            .sort_by(|left, right| left.name.cmp(&right.name));
    }

    fn collect_symbols(&self, canceled: Option<&AtomicBool>) -> Option<Vec<Symbol>> {
        let mut symbols = Vec::new();
        for (uri, document) in &self.documents {
            if canceled.is_some_and(|canceled| canceled.load(Ordering::Relaxed)) {
                return None;
            }
            let parsed = memobits_syntax::parse(SourceId(0), &document.text);
            let tokens = memobits_syntax::lex(SourceId(0), &document.text).tokens;
            for item in &parsed.module.items {
                if canceled.is_some_and(|canceled| canceled.load(Ordering::Relaxed)) {
                    return None;
                }
                let (name, kind) = match &item.kind {
                    ItemKind::Function { name, .. } => (name, 12),
                    ItemKind::Type { name, .. } => (name, 5),
                    ItemKind::Const { name, .. } => (name, 21),
                    ItemKind::Interface { name, .. } => (name, 8),
                    _ => continue,
                };
                let Some(token) = tokens.iter().find(|token| {
                    token.span.start >= item.span.start
                        && token.span.end <= item.span.end
                        && matches!(&token.kind, TokenKind::Word(found) if found == name)
                }) else {
                    continue;
                };
                symbols.push(Symbol {
                    name: name.clone(),
                    module: uri_to_path(uri).and_then(|path| self.module_name(&path)),
                    uri: uri.clone(),
                    range: range_json(
                        &document.text,
                        Span {
                            source: token.span.source,
                            start: token.span.start,
                            end: token.span.end,
                        },
                    ),
                    kind,
                });
            }
        }
        symbols.sort_by(|left, right| (&left.name, &left.uri).cmp(&(&right.name, &right.uri)));
        Some(symbols)
    }

    fn symbols_in_workspace(&self, root: &Path, canceled: &AtomicBool) -> Option<Vec<Symbol>> {
        Some(
            self.collect_symbols(Some(canceled))?
                .into_iter()
                .filter(|symbol| {
                    uri_to_path(&symbol.uri)
                        .is_some_and(|path| self.workspace_contains_path(root, &path))
                })
                .collect(),
        )
    }

    fn workspace_for_file(&self, path: &Path) -> Option<&Path> {
        self.workspace_root_for(path).or_else(|| {
            self.roots
                .values()
                .find(|root| self.workspace_contains_path(root, path))
                .map(PathBuf::as_path)
        })
    }

    fn workspace_contains_path(&self, root: &Path, path: &Path) -> bool {
        let path = canonical_path(path);
        let root_path = canonical_path(root);
        if path.starts_with(&root_path) {
            return true;
        }
        Project::load(root, None)
            .ok()
            .and_then(|project| PackageGraph::load(project).ok())
            .is_some_and(|graph| {
                graph
                    .compilation()
                    .project
                    .modules
                    .iter()
                    .any(|module| canonical_path(&module.path) == path)
            })
    }

    fn formatting(&self, params: &Value, canceled: &AtomicBool) -> Vec<Value> {
        if canceled.load(Ordering::Relaxed) {
            return Vec::new();
        }
        let Some(uri) = params.pointer("/textDocument/uri").and_then(Value::as_str) else {
            return Vec::new();
        };
        let text = if let Some(document) = self.documents.get(uri) {
            document.text.clone()
        } else if let Some(path) = uri_to_path(uri) {
            match fs::read_to_string(path) {
                Ok(text) => text,
                Err(_) => return Vec::new(),
            }
        } else {
            return Vec::new();
        };
        let Ok(formatted) = memobits_syntax::format::format_source(SourceId(0), &text) else {
            return Vec::new();
        };
        if formatted == text {
            return Vec::new();
        }
        let (end_line, end_char) = text
            .split('\n')
            .enumerate()
            .last()
            .map_or((0, 0), |(line, rest)| (line, rest.encode_utf16().count()));
        vec![json!({
            "range": {
                "start": { "line": 0, "character": 0 },
                "end": { "line": end_line, "character": end_char }
            },
            "newText": formatted
        })]
    }

    fn definition(&self, params: &Value, canceled: &AtomicBool) -> Value {
        if canceled.load(Ordering::Relaxed) {
            return Value::Null;
        }
        let Some(uri) = params.pointer("/textDocument/uri").and_then(Value::as_str) else {
            return Value::Null;
        };
        let Some(document) = self.documents.get(uri) else {
            return Value::Null;
        };
        let Some(position) = params.get("position") else {
            return Value::Null;
        };
        let Some(offset) = position_offset(&document.text, position) else {
            return Value::Null;
        };
        let parsed = memobits_syntax::parse(SourceId(0), &document.text);
        if let Some((_, declaration)) = parsed
            .loop_labels
            .iter()
            .find(|(span, _)| span.start <= offset && offset <= span.end)
        {
            return declaration.map_or(
                Value::Null,
                |span| json!({ "uri": uri, "range": range_json(&document.text, span) }),
            );
        }
        let token = memobits_syntax::lex(SourceId(0), &document.text)
            .tokens
            .into_iter()
            .find(|token| token.span.start <= offset && offset <= token.span.end);
        let Some(token) = token else {
            return Value::Null;
        };
        let TokenKind::Word(name) = token.kind else {
            return Value::Null;
        };
        if let Some(local) = self
            .local_symbols(document)
            .into_iter()
            .filter(|local| {
                local.name == name
                    && ((local.scope_start <= offset
                        && offset <= local.scope_end
                        && offset >= local.visible_from)
                        || local.span.start <= offset && offset <= local.span.end)
            })
            .max_by_key(|local| local.span.start)
        {
            return json!({ "uri": uri, "range": range_json(&document.text, local.span) });
        }
        if canceled.load(Ordering::Relaxed) {
            return Value::Null;
        }
        let path = uri_to_path(uri);
        let workspace_root = path
            .as_deref()
            .and_then(|path| self.workspace_for_file(path));
        let symbols = workspace_root
            .and_then(|root| self.symbols_in_workspace(root, canceled))
            .unwrap_or_default();
        let module = path.as_deref().and_then(|path| self.module_name(path));
        let declaration = parsed.module.items.iter().any(|item| {
            item.span.start <= token.span.start
                && token.span.end <= item.span.end
                && matches!(
                    &item.kind,
                    ItemKind::Function { name: declared, .. }
                        | ItemKind::Type { name: declared, .. }
                        | ItemKind::Const { name: declared, .. }
                        | ItemKind::Interface { name: declared, .. }
                        if declared == &name
                )
        });
        let qualified_target = qualified_path_at(
            &memobits_syntax::lex(SourceId(0), &document.text).tokens,
            token.span,
        )
        .filter(|path| path.len() > 1 && path.last() == Some(&name))
        .and_then(|path| self.qualified_import_target(&parsed.module, &path, workspace_root));
        let target_module = if declaration {
            module.clone()
        } else {
            qualified_target
                .as_ref()
                .map(|(target, _)| target.clone())
                .or_else(|| {
                    self.imported_symbol(&parsed.module, &name, workspace_root)
                        .map(|(target, _)| target)
                })
                .or(module)
        };
        let target_name = if declaration {
            name.clone()
        } else {
            qualified_target
                .map(|(_, target)| target)
                .or_else(|| {
                    self.imported_symbol(&parsed.module, &name, workspace_root)
                        .map(|(_, target)| target)
                })
                .unwrap_or_else(|| name.clone())
        };
        symbols
            .into_iter()
            .find(|symbol| symbol.name == target_name && symbol.module == target_module)
            .map(|symbol| json!({ "uri": symbol.uri, "range": symbol.range }))
            .unwrap_or(Value::Null)
    }

    fn completion(&self, params: &Value, canceled: &AtomicBool) -> Vec<Value> {
        if canceled.load(Ordering::Relaxed) {
            return Vec::new();
        }
        const KEYWORDS: &[&str] = &[
            "fn",
            "pub",
            "use",
            "type",
            "enum",
            "struct",
            "extend",
            "interface",
            "let",
            "var",
            "if",
            "else",
            "match",
            "loop",
            "for",
            "in",
            "return",
            "break",
            "continue",
            "true",
            "false",
            "None",
            "Some",
            "Ok",
            "Err",
        ];
        let mut items = KEYWORDS
            .iter()
            .map(|label| json!({ "label": label, "kind": 14 }))
            .collect::<Vec<_>>();
        let uri = params.pointer("/textDocument/uri").and_then(Value::as_str);
        if canceled.load(Ordering::Relaxed) {
            return Vec::new();
        }
        let imported = uri
            .and_then(|uri| self.documents.get(uri).map(|document| (uri, document)))
            .map(|(uri, document)| {
                let parsed = memobits_syntax::parse(SourceId(0), &document.text);
                let workspace_root =
                    uri_to_path(uri).and_then(|path| self.workspace_for_file(&path));
                let current = uri_to_path(uri).and_then(|path| self.module_name(&path));
                let mut names = current
                    .into_iter()
                    .collect::<std::collections::BTreeSet<_>>();
                let mut aliases = BTreeMap::new();
                for item in parsed.module.items {
                    if canceled.load(Ordering::Relaxed) {
                        return (names, aliases);
                    }
                    if let ItemKind::Use {
                        path, alias, group, ..
                    } = item.kind
                    {
                        if !group.is_empty() {
                            for member in group {
                                let mut target = path.clone();
                                target.push(member.name.clone());
                                if let Some((module, name)) =
                                    self.import_target(&target, workspace_root)
                                {
                                    names.insert(module.clone());
                                    aliases.insert(
                                        (module, name),
                                        member.alias.unwrap_or(member.name),
                                    );
                                }
                            }
                        } else if path.len() > 1 {
                            if let Some((module, name)) = self.import_target(&path, workspace_root)
                            {
                                names.insert(module.clone());
                                aliases.insert(
                                    (module, name),
                                    alias.unwrap_or_else(|| path.last().unwrap().clone()),
                                );
                            }
                        } else if !path.is_empty() {
                            names.extend(self.imported_module_names(&path, workspace_root));
                        }
                    }
                }
                (names, aliases)
            })
            .unwrap_or_default();
        let symbols = uri
            .and_then(uri_to_path)
            .and_then(|path| self.workspace_for_file(&path))
            .and_then(|root| self.symbols_in_workspace(root, canceled))
            .unwrap_or_default();
        for symbol in symbols {
            if canceled.load(Ordering::Relaxed) {
                return Vec::new();
            }
            let Some(module) = symbol.module.as_ref() else {
                continue;
            };
            if !imported.0.contains(module) {
                continue;
            }
            let label = imported
                .1
                .get(&(module.clone(), symbol.name.clone()))
                .unwrap_or(&symbol.name);
            items.push(json!({ "label": label, "kind": symbol.kind }));
        }
        if let Some((document, offset)) =
            uri.and_then(|uri| self.documents.get(uri))
                .and_then(|document| {
                    params
                        .get("position")
                        .and_then(|position| position_offset(&document.text, position))
                        .map(|offset| (document, offset))
                })
        {
            for local in self.local_symbols(document) {
                if canceled.load(Ordering::Relaxed) {
                    return Vec::new();
                }
                if local.visible_from <= offset
                    && local.scope_start <= offset
                    && offset <= local.scope_end
                {
                    items.push(json!({ "label": local.name, "kind": 6 }));
                }
            }
        }
        items
    }

    fn local_symbols(&self, document: &Document) -> Vec<LocalSymbol> {
        let parsed = memobits_syntax::parse(SourceId(0), &document.text);
        let tokens = memobits_syntax::lex(SourceId(0), &document.text).tokens;
        let mut locals = Vec::new();
        for item in &parsed.module.items {
            let ItemKind::Function {
                parameters, body, ..
            } = &item.kind
            else {
                continue;
            };
            for parameter in parameters {
                if let Some(span) = declaration_span(&tokens, &parameter.name, parameter.span) {
                    locals.push(LocalSymbol {
                        name: parameter.name.clone(),
                        span,
                        visible_from: body.span.start,
                        scope_start: body.span.start,
                        scope_end: body.span.end,
                    });
                }
            }
            collect_block_locals(body, &tokens, &mut locals);
        }
        locals
    }

    fn module_name(&self, path: &Path) -> Option<String> {
        let canonical_path = canonicalize_file_path(path)?;
        for root in self.roots.values() {
            let Ok(project) = Project::load(root, None) else {
                continue;
            };
            let source_root = project.source_root.clone();
            if let Ok(graph) = PackageGraph::load(project) {
                if let Some(module) =
                    graph
                        .compilation()
                        .project
                        .modules
                        .into_iter()
                        .find(|module| {
                            canonicalize_file_path(&module.path).as_ref() == Some(&canonical_path)
                        })
                {
                    return Some(module.name);
                }
            }
            if let Ok(relative) = path.strip_prefix(&source_root) {
                let parts = relative
                    .with_extension("")
                    .components()
                    .filter_map(|component| component.as_os_str().to_str())
                    .map(str::to_owned)
                    .collect::<Vec<_>>();
                if !parts.is_empty() {
                    return Some(parts.join("::"));
                }
            }
        }
        None
    }

    fn imported_symbol(
        &self,
        module: &memobits_syntax::Module,
        local_name: &str,
        workspace_root: Option<&Path>,
    ) -> Option<(String, String)> {
        module.items.iter().find_map(|item| {
            let ItemKind::Use {
                path, alias, group, ..
            } = &item.kind
            else {
                return None;
            };
            if !group.is_empty() {
                return group.iter().find_map(|member| {
                    (member.alias.as_deref().unwrap_or(&member.name) == local_name).then(|| {
                        let mut target = path.clone();
                        target.push(member.name.clone());
                        self.import_target(&target, workspace_root)
                    })?
                });
            }
            if path.len() <= 1
                || alias.as_deref().unwrap_or_else(|| path.last().unwrap()) != local_name
            {
                return None;
            }
            self.import_target(path, workspace_root)
        })
    }

    fn import_target(
        &self,
        path: &[String],
        workspace_root: Option<&Path>,
    ) -> Option<(String, String)> {
        let raw = path.join("::");
        let roots = workspace_root
            .map(|root| vec![root.to_path_buf()])
            .unwrap_or_else(|| self.roots.values().cloned().collect());
        let target = roots
            .iter()
            .find_map(|root| {
                Project::load(root, None)
                    .ok()
                    .and_then(|project| PackageGraph::load(project).ok())
                    .and_then(|graph| graph.compilation().exports.get(&raw).cloned())
            })
            .unwrap_or(raw);
        let (module, name) = target.rsplit_once("::")?;
        Some((module.to_owned(), name.to_owned()))
    }

    fn imported_module_names(&self, path: &[String], workspace_root: Option<&Path>) -> Vec<String> {
        let name = path.join("::");
        let roots = workspace_root
            .map(|root| vec![root.to_path_buf()])
            .unwrap_or_else(|| self.roots.values().cloned().collect());
        let mut modules = roots
            .iter()
            .find_map(|root| {
                Project::load(root, None)
                    .ok()
                    .and_then(|project| PackageGraph::load(project).ok())
            })
            .map(|graph| {
                graph
                    .compilation()
                    .project
                    .modules
                    .into_iter()
                    .filter(|module| {
                        module.name == name || module.name.starts_with(&format!("{name}::"))
                    })
                    .map(|module| module.name)
                    .collect::<Vec<_>>()
            })
            .unwrap_or_default();
        if modules.is_empty() {
            modules.push(name);
        }
        modules
    }

    fn qualified_import_target(
        &self,
        module: &memobits_syntax::Module,
        path: &[String],
        workspace_root: Option<&Path>,
    ) -> Option<(String, String)> {
        module.items.iter().find_map(|item| {
            let ItemKind::Use {
                path: imported,
                alias,
                group,
                ..
            } = &item.kind
            else {
                return None;
            };
            if !group.is_empty()
                || imported.len() != 1
                || alias.as_deref().unwrap_or(&imported[0]) != path[0]
            {
                return None;
            }
            let mut target = imported.clone();
            target.extend_from_slice(&path[1..]);
            self.import_target(&target, workspace_root)
        })
    }
}

fn qualified_path_at(tokens: &[memobits_syntax::Token], span: Span) -> Option<Vec<String>> {
    let mut start = tokens.iter().position(|token| token.span == span)?;
    let mut end = start;
    while start >= 2
        && matches!(&tokens[start - 1].kind, TokenKind::Symbol(symbol) if symbol == "::")
        && matches!(tokens[start - 2].kind, TokenKind::Word(_))
    {
        start -= 2;
    }
    while end + 2 < tokens.len()
        && matches!(&tokens[end + 1].kind, TokenKind::Symbol(symbol) if symbol == "::")
        && matches!(tokens[end + 2].kind, TokenKind::Word(_))
    {
        end += 2;
    }
    tokens[start..=end]
        .iter()
        .step_by(2)
        .map(|token| match &token.kind {
            TokenKind::Word(name) => Some(name.clone()),
            _ => None,
        })
        .collect()
}

fn declaration_span(tokens: &[memobits_syntax::Token], name: &str, within: Span) -> Option<Span> {
    tokens
        .iter()
        .find(|token| {
            token.span.start >= within.start
                && token.span.end <= within.end
                && matches!(&token.kind, TokenKind::Word(found) if found == name)
        })
        .map(|token| token.span)
}

fn loop_binding_span(tokens: &[memobits_syntax::Token], name: &str, within: Span) -> Option<Span> {
    tokens.windows(2).find_map(|pair| {
        let span = pair[0].span;
        (span.start >= within.start
            && span.end <= within.end
            && matches!(&pair[0].kind, TokenKind::Word(word) if word == name)
            && matches!(&pair[1].kind, TokenKind::Word(word) if word == "in"))
        .then_some(span)
    })
}

fn collect_block_locals(
    block: &memobits_syntax::Block,
    tokens: &[memobits_syntax::Token],
    output: &mut Vec<LocalSymbol>,
) {
    for statement in &block.statements {
        match &statement.kind {
            StatementKind::Binding { name, value, .. } => {
                if let Some(span) = declaration_span(tokens, name, statement.span) {
                    output.push(LocalSymbol {
                        name: name.clone(),
                        span,
                        visible_from: statement.span.end,
                        scope_start: block.span.start,
                        scope_end: block.span.end,
                    });
                }
                collect_expr_locals(value, tokens, output);
            }
            StatementKind::Destructure { fields, value, .. } => {
                for field in fields {
                    if let Some(span) = declaration_span(tokens, &field.binding, field.span) {
                        output.push(LocalSymbol {
                            name: field.binding.clone(),
                            span,
                            visible_from: statement.span.end,
                            scope_start: block.span.start,
                            scope_end: block.span.end,
                        });
                    }
                }
                collect_expr_locals(value, tokens, output);
            }
            StatementKind::TupleDestructure {
                elements, value, ..
            } => {
                collect_tuple_binding_locals(
                    elements,
                    statement.span.end,
                    block.span,
                    tokens,
                    output,
                );
                collect_expr_locals(value, tokens, output);
            }
            StatementKind::MultipleAssign(body) | StatementKind::Loop(body) => {
                collect_block_locals(body, tokens, output)
            }
            StatementKind::LoopIf { condition, body } => {
                collect_expr_locals(condition, tokens, output);
                collect_block_locals(body, tokens, output);
            }
            StatementKind::ForEach {
                binding,
                items,
                step,
                body,
                ..
            } => {
                if let Some(span) = loop_binding_span(tokens, binding, statement.span) {
                    output.push(LocalSymbol {
                        name: binding.clone(),
                        span,
                        visible_from: body.span.start,
                        scope_start: body.span.start,
                        scope_end: body.span.end,
                    });
                }
                collect_expr_locals(items, tokens, output);
                if let Some(step) = step {
                    collect_expr_locals(step, tokens, output);
                }
                collect_block_locals(body, tokens, output);
            }
            StatementKind::RangeLoop {
                binding,
                start,
                end,
                step,
                body,
                ..
            } => {
                if let Some(span) = loop_binding_span(tokens, binding, statement.span) {
                    output.push(LocalSymbol {
                        name: binding.clone(),
                        span,
                        visible_from: body.span.start,
                        scope_start: body.span.start,
                        scope_end: body.span.end,
                    });
                }
                collect_expr_locals(start, tokens, output);
                collect_expr_locals(end, tokens, output);
                if let Some(step) = step {
                    collect_expr_locals(step, tokens, output);
                }
                collect_block_locals(body, tokens, output);
            }
            StatementKind::Assign { target, value, .. } => {
                collect_expr_locals(target, tokens, output);
                collect_expr_locals(value, tokens, output);
            }
            StatementKind::Expression(expression) => {
                collect_expr_locals(expression, tokens, output)
            }
            StatementKind::Return(expression) => {
                if let Some(expression) = expression {
                    collect_expr_locals(expression, tokens, output);
                }
            }
            StatementKind::Break(_) | StatementKind::Continue(_) => {}
        }
    }
}

fn collect_expr_locals(
    expression: &Expr,
    tokens: &[memobits_syntax::Token],
    output: &mut Vec<LocalSymbol>,
) {
    match &expression.kind {
        ExprKind::Array(values) => {
            for value in values {
                collect_expr_locals(value, tokens, output);
            }
        }
        ExprKind::Tuple(values) => {
            for value in values {
                collect_expr_locals(&value.value, tokens, output);
            }
        }
        ExprKind::RepeatArray { value, .. }
        | ExprKind::ConstArray(value)
        | ExprKind::Unary { operand: value, .. }
        | ExprKind::Cast { value, .. }
        | ExprKind::Propagate(value)
        | ExprKind::Field { base: value, .. }
        | ExprKind::OptionalField { base: value, .. } => collect_expr_locals(value, tokens, output),
        ExprKind::Index { base, index }
        | ExprKind::Binary {
            left: base,
            right: index,
            ..
        } => {
            collect_expr_locals(base, tokens, output);
            collect_expr_locals(index, tokens, output);
        }
        ExprKind::Interpolation(parts) => {
            for part in parts {
                if let memobits_syntax::InterpolationPart::Value(value)
                | memobits_syntax::InterpolationPart::FormattedValue(value, _) = part
                {
                    collect_expr_locals(value, tokens, output);
                }
            }
        }
        ExprKind::Call {
            callee, arguments, ..
        } => {
            collect_expr_locals(callee, tokens, output);
            for argument in arguments {
                collect_expr_locals(argument, tokens, output);
            }
        }
        ExprKind::Struct { fields, .. } => {
            for field in fields {
                collect_expr_locals(&field.value, tokens, output);
            }
        }
        ExprKind::Block(block) => collect_block_locals(block, tokens, output),
        ExprKind::If {
            condition,
            then_branch,
            else_branch,
        } => {
            collect_expr_locals(condition, tokens, output);
            collect_block_locals(then_branch, tokens, output);
            if let Some(branch) = else_branch {
                collect_expr_locals(branch, tokens, output);
            }
        }
        ExprKind::Match { scrutinee, arms } => {
            collect_expr_locals(scrutinee, tokens, output);
            for arm in arms {
                let scope_start = arm.pattern.span.start;
                let scope_end = arm.body.span.end;
                collect_pattern_locals(&arm.pattern, scope_start, scope_end, tokens, output);
                if let Some(guard) = &arm.guard {
                    collect_expr_locals(guard, tokens, output);
                }
                collect_expr_locals(&arm.body, tokens, output);
            }
        }
        ExprKind::Function(function) => {
            for parameter in &function.parameters {
                if let Some(span) = declaration_span(tokens, &parameter.name, parameter.span) {
                    output.push(LocalSymbol {
                        name: parameter.name.clone(),
                        span,
                        visible_from: function.body.span.start,
                        scope_start: function.body.span.start,
                        scope_end: function.body.span.end,
                    });
                }
            }
            collect_block_locals(&function.body, tokens, output);
        }
        ExprKind::Number(_)
        | ExprKind::TypedNumber { .. }
        | ExprKind::StringLiteral(_)
        | ExprKind::CharLiteral(_)
        | ExprKind::Bool(_)
        | ExprKind::Path(_) => {}
    }
}

fn collect_pattern_locals(
    pattern: &Pattern,
    scope_start: usize,
    scope_end: usize,
    tokens: &[memobits_syntax::Token],
    output: &mut Vec<LocalSymbol>,
) {
    match &pattern.kind {
        PatternKind::Binding(name) => {
            if let Some(span) = declaration_span(tokens, name, pattern.span) {
                output.push(LocalSymbol {
                    name: name.clone(),
                    span,
                    visible_from: pattern.span.end,
                    scope_start,
                    scope_end,
                });
            }
        }
        PatternKind::At {
            binding,
            pattern: nested,
        } => {
            if let Some(span) = declaration_span(tokens, binding, pattern.span) {
                output.push(LocalSymbol {
                    name: binding.clone(),
                    span,
                    visible_from: pattern.span.end,
                    scope_start,
                    scope_end,
                });
            }
            collect_pattern_locals(nested, scope_start, scope_end, tokens, output);
        }
        PatternKind::Variant { slots, .. } | PatternKind::Tuple(slots) | PatternKind::Or(slots) => {
            for slot in slots {
                collect_pattern_locals(slot, scope_start, scope_end, tokens, output);
            }
        }
        PatternKind::Struct { fields, .. } => {
            for field in fields {
                collect_pattern_locals(&field.pattern, scope_start, scope_end, tokens, output);
            }
        }
        PatternKind::Wildcard
        | PatternKind::Literal(_)
        | PatternKind::Constant { .. }
        | PatternKind::Range { .. } => {}
    }
}

fn collect_tuple_binding_locals(
    bindings: &[memobits_syntax::TupleBinding],
    visible_from: usize,
    scope: Span,
    tokens: &[memobits_syntax::Token],
    output: &mut Vec<LocalSymbol>,
) {
    for binding in bindings {
        if !binding.binding.is_empty() {
            if let Some(span) = declaration_span(tokens, &binding.binding, binding.span) {
                output.push(LocalSymbol {
                    name: binding.binding.clone(),
                    span,
                    visible_from,
                    scope_start: scope.start,
                    scope_end: scope.end,
                });
            }
        }
        if let Some(nested) = &binding.nested {
            collect_tuple_binding_locals(nested, visible_from, scope, tokens, output);
        }
    }
}

/// Largest accepted JSON-RPC message body (64 MiB).
const MAX_MESSAGE_BYTES: usize = 64 << 20;

/// Answer a request on its own thread. A panic in the handler becomes a
/// JSON-RPC internal error response instead of a request that never ends.
fn spawn_request(
    server: &Server,
    sender: &mpsc::Sender<LoopEvent>,
    id: Value,
    method: &'static str,
    params: Value,
    canceled: Arc<AtomicBool>,
    handler: impl FnOnce(&Server, &Value, &AtomicBool) -> Value + Send + 'static,
) {
    let snapshot = server.clone();
    let request_sender = sender.clone();
    let failure_id = id.clone();
    let spawned = thread::Builder::new()
        .stack_size(super::COMPILER_STACK_SIZE)
        .spawn(move || {
            let result = if canceled.load(Ordering::Relaxed) {
                Ok(Value::Null)
            } else {
                panic::catch_unwind(AssertUnwindSafe(|| handler(&snapshot, &params, &canceled)))
                    .map_err(|payload| internal_error(method, payload.as_ref()))
            };
            let _ = request_sender.send(LoopEvent::RequestFinished {
                id,
                method: method.into(),
                result,
                canceled,
            });
        });
    if let Err(error) = spawned {
        let _ = sender.send(LoopEvent::RequestFinished {
            id: failure_id,
            method: method.into(),
            result: Err(format!("{method}: cannot start a request thread: {error}")),
            canceled: Arc::new(AtomicBool::new(false)),
        });
    }
}

fn internal_error(context: &str, payload: &(dyn std::any::Any + Send)) -> String {
    let message = payload
        .downcast_ref::<&str>()
        .map(|text| (*text).to_owned())
        .or_else(|| payload.downcast_ref::<String>().cloned())
        .unwrap_or_else(|| "unknown panic".into());
    format!("internal compiler error in {context}: {message}")
}

fn read_message(input: &mut impl BufRead) -> io::Result<Option<Value>> {
    let mut length = None;
    loop {
        let mut line = String::new();
        if input.read_line(&mut line)? == 0 {
            return Ok(None);
        }
        if line == "\r\n" || line == "\n" {
            break;
        }
        if let Some(value) = line.strip_prefix("Content-Length:") {
            length = value.trim().parse::<usize>().ok();
        }
    }
    let Some(length) = length else {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            "missing Content-Length",
        ));
    };
    // The header comes from the client: refuse sizes that cannot be a
    // reasonable message instead of aborting on allocation.
    if length > MAX_MESSAGE_BYTES {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            format!("Content-Length {length} exceeds the {MAX_MESSAGE_BYTES}-byte message limit"),
        ));
    }
    let mut body = vec![0; length];
    input.read_exact(&mut body)?;
    serde_json::from_slice(&body)
        .map(Some)
        .map_err(|error| io::Error::new(io::ErrorKind::InvalidData, error))
}

fn request_key(id: &Value) -> String {
    serde_json::to_string(id).unwrap_or_else(|_| id.to_string())
}

fn write_message(output: &mut impl Write, value: &Value) -> io::Result<()> {
    let body = serde_json::to_vec(value).map_err(io::Error::other)?;
    write!(output, "Content-Length: {}\r\n\r\n", body.len())?;
    output.write_all(&body)?;
    output.flush()
}

fn diagnostic_json(diagnostic: &Diagnostic, text: &str) -> Value {
    let severity = match diagnostic.severity {
        Severity::Error => 1,
        Severity::Warning => 2,
        Severity::Note => 3,
    };
    let range = diagnostic
        .span
        .map(|span| range_json(text, span))
        .unwrap_or_else(|| json!({ "start": { "line": 0, "character": 0 }, "end": { "line": 0, "character": 1 } }));
    json!({
        "range": range,
        "severity": severity,
        "code": diagnostic.code.to_string(),
        "source": "memobits",
        "message": diagnostic.message
    })
}

fn range_json(text: &str, span: Span) -> Value {
    json!({ "start": offset_position(text, span.start), "end": offset_position(text, span.end) })
}

fn offset_position(text: &str, offset: usize) -> Value {
    let offset = offset.min(text.len());
    let offset = (0..=offset)
        .rev()
        .find(|index| text.is_char_boundary(*index))
        .unwrap_or(0);
    let before = &text[..offset];
    let line = before.bytes().filter(|byte| *byte == b'\n').count();
    let line_start = before.rfind('\n').map_or(0, |index| index + 1);
    let character = text[line_start..offset].encode_utf16().count();
    json!({ "line": line, "character": character })
}

fn position_offset(text: &str, position: &Value) -> Option<usize> {
    let target_line = position.get("line")?.as_u64()? as usize;
    let target_character = position.get("character")?.as_u64()? as usize;
    let mut start = 0;
    for _ in 0..target_line {
        let newline = text.get(start..)?.find('\n')?;
        start += newline + 1;
    }
    let line_end = text[start..]
        .find('\n')
        .map_or(text.len(), |relative| start + relative);
    let line_text = &text[start..line_end];
    let mut units = 0;
    for (relative, ch) in line_text.char_indices() {
        if units >= target_character {
            return Some(start + relative);
        }
        units += ch.len_utf16();
        if units > target_character {
            return Some(start + relative);
        }
    }
    Some(line_end)
}

fn canonicalize_file_path(path: &Path) -> Option<PathBuf> {
    if let Ok(path) = path.canonicalize() {
        return Some(path);
    }
    let parent = path.parent()?.canonicalize().ok()?;
    Some(parent.join(path.file_name()?))
}

fn canonical_path(path: &Path) -> PathBuf {
    path.canonicalize().unwrap_or_else(|_| path.to_path_buf())
}

fn identifier(value: &str) -> bool {
    let mut chars = value.chars();
    matches!(chars.next(), Some(ch) if ch.is_ascii_alphabetic() || ch == '_')
        && chars.all(|ch| ch.is_ascii_alphanumeric() || ch == '_')
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn oversized_content_length_is_a_read_error() {
        for length in [usize::MAX.to_string(), (1u64 << 40).to_string()] {
            let input = format!("Content-Length: {length}\r\n\r\n{{}}");
            let error = read_message(&mut input.as_bytes()).unwrap_err();
            assert_eq!(error.kind(), io::ErrorKind::InvalidData);
            assert!(error.to_string().contains("exceeds"), "{error}");
        }
    }

    #[test]
    fn truncated_body_is_a_read_error() {
        let error = read_message(&mut "Content-Length: 10\r\n\r\n{}".as_bytes()).unwrap_err();
        assert_eq!(error.kind(), io::ErrorKind::UnexpectedEof);
    }

    #[test]
    fn panicking_request_is_answered_with_an_internal_error() {
        let server = Server {
            roots: BTreeMap::new(),
            documents: BTreeMap::new(),
            open_documents: BTreeSet::new(),
            shutdown: false,
        };
        let (sender, receiver) = mpsc::channel();
        spawn_request(
            &server,
            &sender,
            json!(7),
            "textDocument/definition",
            Value::Null,
            Arc::new(AtomicBool::new(false)),
            |_, _, _| panic!("simulated internal compiler error"),
        );
        let event = receiver
            .recv_timeout(std::time::Duration::from_secs(60))
            .expect("the request finishes");
        let LoopEvent::RequestFinished { id, result, .. } = event else {
            panic!("expected a finished request");
        };
        assert_eq!(id, json!(7));
        let message = result.unwrap_err();
        assert!(
            message.contains("internal compiler error in textDocument/definition")
                && message.contains("simulated internal compiler error"),
            "{message}"
        );
    }
}
