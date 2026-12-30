use super::errors::CliError;
use super::external_sources::PreparedGraph;
#[path = "lsp_features.rs"]
mod features;
#[path = "file_uri.rs"]
mod file_uri;
use features::LocalIndex;
use file_uri::{path_to_uri, uri_to_path};
use memobits_diagnostics::{Diagnostic, Severity, SourceId, Span};
use memobits_project::{discover_modules, Module as ProjectModule, PackageGraph, Project};
use memobits_resolve::Target;
use memobits_syntax::{Expr, ExprKind, ItemKind, Pattern, PatternKind, StatementKind, TokenKind};
use serde_json::{json, Value};
use std::{
    collections::{BTreeMap, BTreeSet, VecDeque},
    ffi::OsString,
    fs,
    io::{self, BufRead, BufReader, Write},
    panic::{self, AssertUnwindSafe},
    path::{Path, PathBuf},
    sync::{
        atomic::{AtomicBool, Ordering},
        mpsc, Arc, Mutex, OnceLock, Weak,
    },
    thread,
};

// A request retains its exact revision even when a later edit arrives.
// Re-resolve the graph at publication. The per-root compiler session checks
// resolved inputs before it reuses semantic results.
struct Document {
    text: String,
    version: Option<i64>,
    version_trusted: bool,
    // All revisions in one continuous version sequence share this flag.
    // Closing or replacing a buffer can restart numbering at any version.
    edit_session: Arc<AtomicBool>,
    diagnostics: OnceLock<Vec<Value>>,
    declarations: OnceLock<Vec<Declaration>>,
    locals: OnceLock<LocalIndex>,
    syntax: OnceLock<(memobits_syntax::ParseResult, Vec<memobits_syntax::Token>)>,
}

struct Declaration {
    name: String,
    kind: u32,
    span: Span,
    selection: Span,
}

impl Document {
    fn new(text: String, version: Option<i64>) -> Arc<Self> {
        Self::revision(
            text,
            version,
            version.is_some(),
            Arc::new(AtomicBool::new(true)),
        )
    }

    fn revoke_edits(&self) {
        self.edit_session.store(false, Ordering::Relaxed);
    }

    fn revision(
        text: String,
        version: Option<i64>,
        trusted: bool,
        edit_session: Arc<AtomicBool>,
    ) -> Arc<Self> {
        Arc::new(Self {
            text,
            version,
            version_trusted: trusted,
            edit_session,
            diagnostics: OnceLock::new(),
            declarations: OnceLock::new(),
            locals: OnceLock::new(),
            syntax: OnceLock::new(),
        })
    }

    fn snapshot(&self) -> &(memobits_syntax::ParseResult, Vec<memobits_syntax::Token>) {
        self.syntax
            .get_or_init(|| memobits_syntax::parse_with_tokens(SourceId(0), &self.text))
    }

    fn parsed(&self) -> &memobits_syntax::ParseResult {
        &self.snapshot().0
    }

    // Keep only root-independent names and source spans. Closed files need
    // no retained parse tree, and cancellation cannot publish a partial index.
    fn top_level(&self, open: bool, canceled: Option<&AtomicBool>) -> Option<&[Declaration]> {
        if let Some(entries) = self.declarations.get() {
            return Some(entries);
        }
        let transient;
        let (parsed, tokens) = if open {
            self.snapshot()
        } else {
            transient = memobits_syntax::parse_with_tokens(SourceId(0), &self.text);
            &transient
        };
        let mut entries = Vec::new();
        for item in &parsed.module.items {
            if canceled.is_some_and(|c| c.load(Ordering::Relaxed)) {
                return None;
            }
            let (name, kind) = match &item.kind {
                ItemKind::Function { name, .. } => (name, 12),
                ItemKind::Type { name, .. } => (name, 5),
                ItemKind::Const { name, .. } => (name, 21),
                ItemKind::Interface { name, .. } => (name, 8),
                _ => continue,
            };
            let first = tokens.partition_point(|t| t.span.end <= item.span.start);
            if let Some(selection) = declaration_span(&tokens[first..], name, item.span) {
                entries.push(Declaration {
                    name: name.clone(),
                    kind,
                    span: item.span,
                    selection,
                });
            }
        }
        Some(self.declarations.get_or_init(|| entries))
    }

    fn tokens(&self) -> &[memobits_syntax::Token] {
        &self.snapshot().1
    }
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

#[derive(Default)]
struct RootSession {
    exports: memobits_project::ExportCache,
    compiler: memobits_compiler::incremental::Session,
}

#[derive(Clone)]
struct Server {
    roots: BTreeMap<String, PathBuf>,
    documents: BTreeMap<String, Arc<Document>>,
    // Key by file identity, reply with the spelling from didOpen.
    open_documents: BTreeMap<String, String>,
    published: BTreeMap<String, String>,
    sessions: Arc<Mutex<BTreeMap<PathBuf, RootSession>>>,
    document_changes: bool,
    hierarchical_symbols: bool,
    quick_fixes: bool,
    shutdown: bool,
}

type LoadedProjects = Vec<(PathBuf, Result<Project, memobits_project::Error>)>;

struct Incoming {
    credits: usize,
    value: Value,
    cancellation: Option<Arc<AtomicBool>>,
    #[cfg(feature = "editor-timings")]
    queued: std::time::Instant,
}

enum EditTrust {
    Session(Arc<AtomicBool>),
    Rename(BTreeMap<String, Weak<Document>>),
}

impl EditTrust {
    // Revisions are immutable. Weak references distinguish even a close and
    // reopen at the same version without retaining a document's syntax tree.
    fn current(&self, server: &Server) -> bool {
        match self {
            Self::Session(active) => active.load(Ordering::Relaxed),
            Self::Rename(revisions) => revisions.iter().all(|(uri, prior)| {
                server
                    .documents
                    .get(uri)
                    .is_some_and(|doc| prior.ptr_eq(&Arc::downgrade(doc)))
            }),
        }
    }
}

enum LoopEvent {
    Message(Incoming),
    Eof,
    ReadError(String),
    RequestFinished {
        id: Value,
        method: String,
        /// `Err` carries the message of a panic in the request handler.
        result: Result<Value, String>,
        edit_trust: Option<EditTrust>,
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
        } else if state.requested.len() < INPUT_WINDOW && key.len() <= 1024 {
            // Preserve a bounded number of cancellations sent before the request.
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

const MAX_ACTIVE_REQUESTS: usize = 4;
const INPUT_WINDOW: usize = 16;

// A single reader can acquire credits incrementally. Even the largest
// permitted frame fits once all earlier frames have reached dispatch.
fn input_credits(bytes: usize) -> usize {
    bytes.div_ceil(MAX_MESSAGE_BYTES / INPUT_WINDOW).max(1)
}

fn asynchronous(method: &str) -> bool {
    matches!(
        method,
        "textDocument/references"
            | "textDocument/codeAction"
            | "textDocument/rename"
            | "textDocument/prepareRename"
            | "textDocument/documentSymbol"
            | "textDocument/semanticTokens/full"
            | "textDocument/definition"
            | "textDocument/completion"
            | "textDocument/formatting"
    )
}

pub(super) fn run(arguments: Vec<OsString>) -> Result<(), String> {
    if !arguments.is_empty() {
        return Err("usage: mb lsp (communicates over stdin/stdout)".into());
    }
    let stdout = io::stdout();
    let mut output = stdout.lock();
    let (sender, receiver) = mpsc::channel();
    // Only input consumes credits. Finished workers must always be able to
    // wake the event loop even when input is saturated.
    let (credits, permits) = mpsc::sync_channel(INPUT_WINDOW);
    for _ in 0..INPUT_WINDOW {
        credits.send(()).unwrap();
    }
    let reader_sender = sender.clone();
    let cancellations = CancellationRegistry::default();
    let reader_cancellations = cancellations.clone();
    thread::spawn(move || {
        let stdin = io::stdin();
        let mut input = BufReader::new(stdin.lock());
        loop {
            match read_message(&mut input) {
                Ok(Some((message, bytes))) => {
                    let method = message.get("method").and_then(Value::as_str).unwrap_or("");
                    if method == "$/cancelRequest" {
                        if let Some(id) = message.pointer("/params/id") {
                            reader_cancellations.cancel(id);
                        }
                        continue;
                    }
                    #[cfg(feature = "editor-timings")]
                    let queued = std::time::Instant::now();
                    let credits = input_credits(bytes);
                    for _ in 0..credits {
                        if permits.recv().is_err() {
                            return;
                        }
                    }
                    let cancellation = message
                        .get("id")
                        .filter(|_| asynchronous(method))
                        .map(|id| reader_cancellations.register(id));
                    let incoming = Incoming {
                        credits,
                        value: message,
                        cancellation,
                        #[cfg(feature = "editor-timings")]
                        queued,
                    };
                    if reader_sender.send(LoopEvent::Message(incoming)).is_err() {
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
        open_documents: BTreeMap::new(),
        published: BTreeMap::new(),
        sessions: Default::default(),
        document_changes: false,
        hierarchical_symbols: false,
        quick_fixes: false,
        shutdown: false,
    };
    let mut active_requests = 0usize;
    let mut exit_requested = false;
    let mut input_eof = false;
    let mut deferred = VecDeque::new();
    loop {
        // Preserve all input ordering, including edits and EOF. Only completed
        // requests may overtake a deferred message. Clone snapshots at dispatch.
        let event = if active_requests < MAX_ACTIVE_REQUESTS && !deferred.is_empty() {
            deferred.pop_front().unwrap()
        } else {
            receiver.recv().map_err(|error| error.to_string())?
        };
        if active_requests == MAX_ACTIVE_REQUESTS
            && !matches!(event, LoopEvent::RequestFinished { .. })
        {
            deferred.push_back(event);
            continue;
        }
        let incoming = match event {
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
                edit_trust,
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
                    Ok(_)
                        if edit_trust
                            .as_ref()
                            .is_some_and(|trust| !trust.current(&server)) =>
                    {
                        let empty = if method == "textDocument/codeAction" {
                            json!([])
                        } else {
                            Value::Null
                        };
                        json!({ "jsonrpc": "2.0", "id": id, "result": empty })
                    }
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
            LoopEvent::Message(message) => {
                for _ in 0..message.credits {
                    let _ = credits.send(());
                }
                message
            }
        };
        #[cfg(feature = "editor-timings")]
        let queued = incoming.queued.elapsed();
        let message = incoming.value;
        let Some(method) = message.get("method").and_then(Value::as_str) else {
            continue;
        };
        #[cfg(feature = "editor-timings")]
        if incoming.cancellation.is_some() && std::env::var_os("MEMOBITS_REQUEST_TIMINGS").is_some()
        {
            eprintln!(
                "mb-request {}",
                json!({
                    "queue_ns": queued.as_nanos(), "active": active_requests + 1,
                    "deferred": deferred.len(), "method": method,
                })
            );
        }
        let mut params = message.get("params").cloned().unwrap_or(Value::Null);
        if method != "textDocument/didOpen" {
            if let Some(Value::String(uri)) = params.pointer_mut("/textDocument/uri") {
                *uri = document_key(uri);
            }
        }
        let id = message.get("id").cloned();
        // Usually initialized performs the first scan. Some clients skip it
        // and immediately query or edit a closed file or replace a folder.
        if server.documents.is_empty()
            && (asynchronous(method)
                || matches!(
                    method,
                    "textDocument/didChange" | "workspace/didChangeWorkspaceFolders"
                ))
        {
            server.refresh_inventory();
        }
        match method {
            "initialize" => {
                server.initialize(&params);
                if let Some(id) = id {
                    let rename_provider = if params
                        .pointer("/capabilities/textDocument/rename/prepareSupport")
                        == Some(&Value::Bool(true))
                    {
                        json!({"prepareProvider":true})
                    } else {
                        Value::Bool(true)
                    };
                    write_message(
                        &mut output,
                        &json!({
                            "jsonrpc": "2.0",
                            "id": id,
                            "result": {
                                "capabilities": {
                                    "textDocumentSync": { "openClose": true, "change": 2, "save": true },
                                    "definitionProvider": true,
                                    "referencesProvider":true,
                                    "renameProvider":rename_provider,
                                    "documentSymbolProvider":true,
                                    "codeActionProvider":server.quick_fixes,
                                    "semanticTokensProvider":{"full":true,"legend":{"tokenTypes":features::LEGEND,"tokenModifiers":[]}},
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
            // Check the workspace even when the client opens no source file.
            // Watch notifications invalidate the inventory as a batch. Reload
            // only configured roots and their dependencies, never event paths.
            "initialized" | "workspace/didChangeWatchedFiles" => {
                server
                    .publish_diagnostics(&mut output, method == "initialized")
                    .map_err(|e| e.to_string())?;
            }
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
                #[cfg(feature = "editor-timings")]
                let started = std::time::Instant::now();
                if !server.did_change(&params) {
                    continue;
                }
                server
                    .publish_all(&mut output)
                    .map_err(|error| error.to_string())?;
                #[cfg(feature = "editor-timings")]
                if std::env::var_os("MEMOBITS_EDITOR_TIMINGS").is_some() {
                    eprintln!(
                        "mb-edit {}",
                        json!({
                            "version": params.pointer("/textDocument/version"),
                            "queue_ns": queued.as_nanos(), "handler_ns": started.elapsed().as_nanos(),
                        })
                    );
                }
            }
            "textDocument/didSave" => {
                server.did_save(&params);
                server
                    .publish_all(&mut output)
                    .map_err(|error| error.to_string())?;
            }
            "textDocument/didClose" => {
                if let Some(uri) = params.pointer("/textDocument/uri").and_then(Value::as_str) {
                    let client = server.did_close(uri);
                    write_message(
                        &mut output,
                        &json!({
                            "jsonrpc": "2.0",
                            "method": "textDocument/publishDiagnostics",
                            "params": { "uri": client, "diagnostics": [] }
                        }),
                    )
                    .map_err(|error| error.to_string())?;
                }
                server.publish_all(&mut output).map_err(|e| e.to_string())?;
            }
            "workspace/didChangeWorkspaceFolders" => {
                server
                    .did_change_workspace_folders(&params, &mut output)
                    .map_err(|error| error.to_string())?;
            }
            "textDocument/references"
            | "textDocument/codeAction"
            | "textDocument/rename"
            | "textDocument/prepareRename"
            | "textDocument/documentSymbol"
            | "textDocument/semanticTokens/full" => {
                if let Some(id) = id {
                    active_requests += 1;
                    let canceled = incoming.cancellation.expect("registered async request");
                    let method = match method {
                        "textDocument/references" => "textDocument/references",
                        "textDocument/codeAction" => "textDocument/codeAction",
                        "textDocument/rename" => "textDocument/rename",
                        "textDocument/prepareRename" => "textDocument/prepareRename",
                        "textDocument/documentSymbol" => "textDocument/documentSymbol",
                        _ => "textDocument/semanticTokens/full",
                    };
                    spawn_request(
                        &server,
                        &sender,
                        id,
                        method,
                        params,
                        canceled,
                        move |server, params, canceled, trust| {
                            server.language_feature(method, params, canceled, trust)
                        },
                    );
                }
            }
            "textDocument/definition" => {
                if let Some(id) = id {
                    active_requests += 1;
                    let canceled = incoming.cancellation.expect("registered async request");
                    spawn_request(
                        &server,
                        &sender,
                        id,
                        "textDocument/definition",
                        params,
                        canceled,
                        |server, params, canceled, _| server.definition(params, canceled),
                    );
                }
            }
            "textDocument/completion" => {
                if let Some(id) = id {
                    active_requests += 1;
                    let canceled = incoming.cancellation.expect("registered async request");
                    spawn_request(
                        &server,
                        &sender,
                        id,
                        "textDocument/completion",
                        params,
                        canceled,
                        |server, params, canceled, _| {
                            Value::Array(server.completion(params, canceled))
                        },
                    );
                }
            }
            "textDocument/formatting" => {
                if let Some(id) = id {
                    active_requests += 1;
                    let canceled = incoming.cancellation.expect("registered async request");
                    spawn_request(
                        &server,
                        &sender,
                        id,
                        "textDocument/formatting",
                        params,
                        canceled,
                        |server, params, canceled, _| {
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

fn sdk_document(uri: &str) -> bool {
    uri_to_path(uri)
        .and_then(|p| canonicalize_file_path(&p))
        .is_some_and(|path| {
            crate::web_project::sdk()
                .ok()
                .and_then(|p| p.canonicalize().ok())
                .is_some_and(|sdk| path.parent() == Some(sdk.as_path()))
        })
}

fn project_input(uri: &str) -> bool {
    uri.ends_with("/project.toml") || uri.ends_with("/policy.json")
}

// A project's diagnostic belongs to the name the loader selected. Resolve
// aliases of its directory, but keep the last component even for a symlink.
fn project_input_uri(path: &Path) -> Option<String> {
    let name = path.file_name()?.to_str()?;
    if !matches!(name, "project.toml" | "policy.json") {
        return None;
    }
    let parent = path_to_uri(path.parent()?).ok()?;
    let directory = parent.strip_suffix('/').unwrap_or(&parent);
    Some(format!("{directory}/{name}"))
}

fn document_key(uri: &str) -> String {
    uri_to_path(uri)
        .and_then(|path| project_input_uri(&path).or_else(|| path_to_uri(&path).ok()))
        .unwrap_or_else(|| uri.to_owned())
}

impl Server {
    fn client_uri<'a>(&'a self, key: &'a str) -> &'a str {
        self.open_documents.get(key).map_or(key, String::as_str)
    }

    fn initialize(&mut self, params: &Value) {
        self.hierarchical_symbols = params
            .pointer("/capabilities/textDocument/documentSymbol/hierarchicalDocumentSymbolSupport")
            == Some(&Value::Bool(true));
        // Returning a literal edit with its source version avoids applying a
        // delayed fix to a buffer that has advanced since request dispatch.
        self.document_changes = params
            .pointer("/capabilities/workspace/workspaceEdit/documentChanges")
            == Some(&Value::Bool(true));
        self.quick_fixes = self.document_changes && params
                .pointer("/capabilities/textDocument/codeAction/codeActionLiteralSupport/codeActionKind/valueSet")
                .and_then(Value::as_array)
                .is_some_and(|kinds| kinds.iter().any(|k| k == "quickfix"));
        let mut roots = params
            .get("workspaceFolders")
            .and_then(Value::as_array)
            .into_iter()
            .flatten()
            .filter_map(|folder| folder.get("uri").and_then(Value::as_str))
            .filter_map(|uri| {
                uri_to_path(uri).map(|path| (document_key(uri), canonical_path(&path)))
            })
            .collect::<BTreeMap<_, _>>();
        if roots.is_empty() {
            if let Some(uri) = params.get("rootUri").and_then(Value::as_str) {
                if let Some(path) = uri_to_path(uri) {
                    roots.insert(document_key(uri), canonical_path(&path));
                }
            }
        }
        self.roots = roots;
    }

    // A worker may still be checking an earlier revision. Never wait for
    // that worker, or hold the session lock during graph I/O. Concurrent
    // requests may miss the cache, but always validate their own inputs.
    fn declared_graph(
        &self,
        root: &Path,
        project: Project,
        overrides: BTreeMap<PathBuf, String>,
    ) -> Result<PackageGraph, memobits_project::Error> {
        let mut exports = match self.sessions.try_lock() {
            Ok(mut sessions) => {
                std::mem::take(&mut sessions.entry(root.to_owned()).or_default().exports)
            }
            Err(_) => return PackageGraph::declared_with_overrides(project, overrides),
        };
        let result = PackageGraph::declared_cached(project, overrides, &mut exports);
        if let Ok(mut sessions) = self.sessions.try_lock() {
            if let Some(session) = sessions.get_mut(root) {
                session.exports = exports;
            }
        }
        result
    }

    // Only open buffers override disk. Re-read closed files even if their
    // metadata is identical, retaining the analysis only for identical bytes.
    fn refresh_inventory(&mut self) -> (Vec<String>, LoadedProjects) {
        let mut previous = std::mem::take(&mut self.documents);
        for uri in self.open_documents.keys() {
            if let Some(doc) = previous.remove(uri) {
                self.documents.insert(uri.clone(), doc);
            }
        }
        let mut paths = Vec::new();
        let mut projects = Vec::new();
        for root in self.roots.values() {
            let loaded = crate::web_project::load(root, None, None);
            if let Ok(project) = &loaded {
                // The root inventory already contains every local module.
                // Only a source dependency can contribute other files.
                let graph = if project.manifest.dependencies.is_empty() {
                    None
                } else {
                    let overlays = self.source_overrides();
                    let fallback = !overlays.is_empty();
                    self.declared_graph(root, project.clone(), overlays)
                        .ok()
                        .or_else(|| {
                            if fallback {
                                self.declared_graph(root, project.clone(), BTreeMap::new())
                                    .ok()
                            } else {
                                None
                            }
                        })
                };
                if let Some(graph) = graph {
                    paths.extend(graph.source_modules().into_iter().map(|module| module.path));
                } else {
                    paths.extend(project.modules.iter().map(|module| module.path.clone()));
                }
            } else if let Ok(modules) = discover_modules(root) {
                paths.extend(modules.into_iter().map(|module| module.path));
            }
            projects.push((root.clone(), loaded));
        }
        for path in paths {
            let Ok(uri) = path_to_uri(&path) else {
                continue;
            };
            if self.documents.contains_key(&uri) {
                continue;
            }
            if let Ok(text) = fs::read_to_string(path) {
                let doc = previous
                    .remove(&uri)
                    .filter(|doc| doc.text == text)
                    .unwrap_or_else(|| Document::new(text, None));
                self.documents.insert(uri, doc);
            }
        }
        (previous.into_keys().collect(), projects)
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
        if let Some(removed) = params.pointer("/event/removed").and_then(Value::as_array) {
            for folder in removed {
                if let Some(uri) = folder.get("uri").and_then(Value::as_str) {
                    self.roots.remove(&document_key(uri));
                }
            }
        }
        if let Some(added) = params.pointer("/event/added").and_then(Value::as_array) {
            for folder in added {
                if let Some(uri) = folder.get("uri").and_then(Value::as_str) {
                    if let Some(path) = uri_to_path(uri) {
                        self.roots.insert(document_key(uri), canonical_path(&path));
                    }
                }
            }
        }
        self.publish_all(output)
    }

    fn did_close(&mut self, uri: &str) -> String {
        if let Some(document) = self.documents.remove(uri) {
            document.revoke_edits();
        }
        self.published.remove(uri);
        self.open_documents
            .remove(uri)
            .unwrap_or_else(|| uri.to_owned())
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
        let key = document_key(uri);
        self.open_documents.insert(key.clone(), uri.to_owned());
        // These inputs are loaded from disk by the project loader. Parsing
        // their drafts as Memobits would add unrelated syntax diagnostics.
        if project_input(&key) {
            return;
        }
        if let Some(previous) = self.documents.insert(
            key,
            Document::new(
                text.to_owned(),
                document.get("version").and_then(Value::as_i64),
            ),
        ) {
            previous.revoke_edits();
        }
    }

    fn did_change(&mut self, params: &Value) -> bool {
        let Some(uri) = params.pointer("/textDocument/uri").and_then(Value::as_str) else {
            return false;
        };
        let Some(changes) = params.get("contentChanges").and_then(Value::as_array) else {
            return false;
        };
        if let Some(document) = self.documents.get_mut(uri) {
            let version = params
                .pointer("/textDocument/version")
                .and_then(Value::as_i64);
            if version
                .zip(document.version)
                .is_some_and(|(next, prior)| next <= prior)
            {
                return false;
            }
            let edit_session = if version.is_none() {
                document.revoke_edits();
                Arc::new(AtomicBool::new(true))
            } else {
                document.edit_session.clone()
            };
            let mut trusted = document.version_trusted && !changes.is_empty();
            let mut updated = std::borrow::Cow::Borrowed(document.text.as_str());
            for change in changes {
                let Some(text) = change.get("text").and_then(Value::as_str) else {
                    trusted = false;
                    continue;
                };
                let Some(range) = change.get("range") else {
                    updated = std::borrow::Cow::Borrowed(text);
                    trusted = true;
                    continue;
                };
                let position = |key: &str| position_with_accuracy(&updated, range.get(key)?);
                let (Some((start, exact_start)), Some((end, exact_end))) =
                    (position("start"), position("end"))
                else {
                    trusted = false;
                    continue;
                };
                if start > end {
                    trusted = false;
                    continue;
                }
                trusted &= exact_start && exact_end;
                if let Some(length) = change.get("rangeLength") {
                    trusted &=
                        length.as_u64() == Some(updated[start..end].encode_utf16().count() as u64);
                }
                updated.to_mut().replace_range(start..end, text);
            }
            *document = Document::revision(
                updated.into_owned(),
                version,
                trusted && version.is_some(),
                edit_session,
            );
            // Clients may edit an inventoried file without a preceding didOpen.
            self.open_documents
                .entry(uri.to_owned())
                .or_insert_with(|| uri.to_owned());
            return true;
        }
        false
    }

    fn did_save(&mut self, params: &Value) {
        let Some(uri) = params.pointer("/textDocument/uri").and_then(Value::as_str) else {
            return;
        };
        if self.open_documents.contains_key(uri) {
            if let Some(text) = params.get("text").and_then(Value::as_str) {
                if let Some(document) = self.documents.get_mut(uri) {
                    if text != document.text {
                        document.revoke_edits();
                        *document = Document::revision(
                            text.to_owned(),
                            document.version,
                            false,
                            Arc::new(AtomicBool::new(true)),
                        );
                    }
                }
            }
        }
    }

    fn publish_all(&mut self, output: &mut impl Write) -> io::Result<()> {
        self.publish_diagnostics(output, false)
    }

    fn publish_diagnostics(&mut self, output: &mut impl Write, initial: bool) -> io::Result<()> {
        // An internal compiler error must not take the server down: keep the
        // syntax diagnostics and report the failure on stderr (the client log).
        #[cfg(feature = "editor-timings")]
        let started = {
            memobits_syntax::take_parse_timings();
            std::time::Instant::now()
        };
        let (removed, projects) = self.refresh_inventory();
        for uri in removed {
            let client = self.published.remove(&uri).unwrap_or(uri);
            write_message(
                output,
                &json!({
                    "jsonrpc":"2.0","method":"textDocument/publishDiagnostics",
                    "params":{"uri":client,"diagnostics":[]}
                }),
            )?;
        }
        let mut semantic =
            panic::catch_unwind(AssertUnwindSafe(|| self.semantic_diagnostics(projects)))
                .unwrap_or_else(|payload| {
                    eprintln!(
                        "mb lsp: {}",
                        internal_error("semantic diagnostics", payload.as_ref())
                    );
                    BTreeMap::new()
                });
        #[cfg(feature = "editor-timings")]
        let semantic_elapsed = started.elapsed();
        #[cfg(feature = "editor-timings")]
        let (checks, nested) = memobits_syntax::take_parse_timings();
        for (uri, document) in &self.documents {
            // Workspace inventories can contain thousands of closed files.
            // Keep their diagnostics but drop the tree after parsing.
            let mut diagnostics = document
                .diagnostics
                .get_or_init(|| {
                    let transient;
                    let parsed = if self.open_documents.contains_key(uri) {
                        document.parsed()
                    } else {
                        transient = memobits_syntax::parse(SourceId(0), &document.text);
                        &transient
                    };
                    parsed
                        .diagnostics
                        .iter()
                        .chain(&parsed.warnings)
                        .map(|d| diagnostic_json(d, &document.text))
                        .collect()
                })
                .clone();
            diagnostics.extend(semantic.remove(uri).unwrap_or_default());
            // At startup, a clean workspace can have thousands of closed
            // files and no earlier diagnostics that need clearing.
            if initial && diagnostics.is_empty() && !self.published.contains_key(uri) {
                continue;
            }
            let client = self.client_uri(uri).to_owned();
            let mut seen = BTreeSet::new();
            diagnostics.retain(|d| seen.insert(d.to_string()));
            publish_document(
                output,
                &mut self.published,
                uri,
                client,
                diagnostics,
                document.version,
            )?;
        }
        // Manifests are outside the source inventory. Clear errors even
        // when repairing an export or removing a root drops the entire key.
        let manifests = self
            .published
            .keys()
            .chain(semantic.keys())
            .filter(|uri| project_input(uri))
            .cloned()
            .collect::<BTreeSet<_>>();
        for uri in manifests {
            let diagnostics = semantic.remove(&uri).unwrap_or_default();
            let client = self.client_uri(&uri).to_owned();
            publish_document(output, &mut self.published, &uri, client, diagnostics, None)?;
        }
        #[cfg(feature = "editor-timings")]
        if std::env::var_os("MEMOBITS_EDITOR_TIMINGS").is_some() {
            let total = started.elapsed();
            let (extra, syntax) = memobits_syntax::take_parse_timings();
            eprintln!(
                "mb-publish {}",
                json!({
                    "parse_calls": checks + extra,
                    "parse_ns": (nested + syntax).as_nanos(),
                    "semantic_ns": semantic_elapsed.saturating_sub(nested).as_nanos(),
                    "publish_ns": total.saturating_sub(semantic_elapsed + syntax).as_nanos(),
                })
            );
        }
        Ok(())
    }

    fn semantic_diagnostics(&self, projects: LoadedProjects) -> BTreeMap<String, Vec<Value>> {
        let mut all = BTreeMap::<String, Vec<Value>>::new();
        self.sessions
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .retain(|key, _| projects.iter().any(|(root, _)| root == key));
        for (root, loaded) in projects {
            for (uri, diagnostics) in self.semantic_diagnostics_for_root(&root, loaded) {
                all.entry(uri).or_default().extend(diagnostics);
            }
        }
        all
    }

    fn semantic_diagnostics_for_root(
        &self,
        root: &Path,
        loaded: Result<Project, memobits_project::Error>,
    ) -> BTreeMap<String, Vec<Value>> {
        let mut project = match loaded {
            Ok(project) => project,
            Err(error)
                if root.join("project.toml").symlink_metadata().is_ok()
                    || root.join("policy.json").is_file() =>
            {
                return project_diagnostic(root, CliError::project(error));
            }
            Err(_) => return BTreeMap::new(),
        };
        let source_overrides = self.source_overrides();
        self.add_open_modules(&mut project, &source_overrides);
        let prepared = self
            .declared_graph(root, project, source_overrides.clone())
            .map_err(super::diagnostics::project_error)
            .and_then(|graph| PreparedGraph::for_editor(graph, &source_overrides));
        let graph = match prepared {
            Ok(graph) => graph,
            // Isolated packages are checked before the root session. Use
            // their own source IDs and the exact text that produced the spans.
            Err(CliError::Source(errors)) => {
                return self.render_diagnostics(errors.diagnostics(), |id| {
                    errors
                        .source(id)
                        .map(|file| (Path::new(file.name), file.text))
                });
            }
            Err(error) => return project_diagnostic(root, error),
        };
        let compilation = graph.compilation();
        let mut sessions = self.sessions.lock().unwrap_or_else(|e| e.into_inner());
        let checked = sessions.entry(root.to_owned()).or_default().compiler.check(
            memobits_compiler::Request {
                compilation: &compilation,
                target: Target::Application,
                sources: &source_overrides,
            },
        );
        let diagnostics = checked.editor_diagnostics();
        let resolution = checked.resolution();
        // The loader appends all parser diagnostics and warnings before
        // filtering tests or substituting resources. Only certify an empty
        // syntax list for an identical open buffer in this clean resolution.
        // Navigation still needs tokens and builds them lazily on demand.
        if resolution.diagnostics.is_empty() && resolution.warnings.is_empty() {
            for uri in self.open_documents.keys() {
                let Some(doc) = self.documents.get(uri) else {
                    continue;
                };
                if doc.diagnostics.get().is_some() {
                    continue;
                }
                let Some(path) = uri_to_path(uri) else {
                    continue;
                };
                // File URIs omit the verbatim prefix used in Windows module
                // paths. Use the same identity as the source override map.
                #[cfg(windows)]
                let Some(path) = canonicalize_file_path(&path) else {
                    continue;
                };
                if resolution
                    .modules
                    .values()
                    .any(|m| m.path == path && m.text == doc.text)
                {
                    doc.diagnostics.get_or_init(Vec::new);
                }
            }
        }
        let mut by_uri = self.render_diagnostics(&diagnostics, |id| {
            resolution
                .modules
                .values()
                .find(|source| source.id == id)
                .map(|source| (source.path.as_path(), source.text.as_str()))
        });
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
        #[cfg(feature = "editor-timings")]
        if std::env::var_os("MEMOBITS_EDITOR_TIMINGS").is_some() {
            let reuse = sessions[root].compiler.reuse;
            eprintln!(
                "mb-reuse {}",
                json!({
                    "modules": reuse.modules, "semantic": reuse.semantic,
                    "local_edit": reuse.local_edit, "body_edit": reuse.body_edit,
                    "typed_bodies": reuse.checked_bodies,
                    "structural_proofs": reuse.structural_functions,
                    "ownership_proofs": reuse.ownership_functions,
                })
            );
        }

        by_uri
    }

    fn render_diagnostics<'a>(
        &self,
        diagnostics: &[Diagnostic],
        source: impl Fn(SourceId) -> Option<(&'a Path, &'a str)>,
    ) -> BTreeMap<String, Vec<Value>> {
        let mut by_uri = BTreeMap::<String, Vec<Value>>::new();
        for diagnostic in diagnostics {
            let Some((path, text)) = diagnostic.span.and_then(|span| source(span.source)) else {
                continue;
            };
            let Ok(uri) = path_to_uri(path) else {
                continue;
            };
            let mut rendered = diagnostic_json(diagnostic, text);
            let related: Vec<_> = diagnostic.labels.iter().filter_map(|label| {
                let (owner, contents) = source(label.span.source)?;
                let file = path_to_uri(owner).ok()?;
                Some(json!({
                    "location":{"uri":self.client_uri(&file),"range":range_json(contents,label.span)},
                    "message":label.message
                }))
            }).collect();
            if !related.is_empty() {
                rendered["relatedInformation"] = Value::Array(related);
            }
            by_uri.entry(uri).or_default().push(rendered);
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

    fn collect_symbols(&self, root: &Path, canceled: Option<&AtomicBool>) -> Option<Vec<Symbol>> {
        let inventory = self.inventory(root);
        let mut symbols = Vec::new();
        for (uri, document) in &self.documents {
            if canceled.is_some_and(|canceled| canceled.load(Ordering::Relaxed)) {
                return None;
            }
            let Some(module) =
                uri_to_path(uri).and_then(|path| self.module_in(root, &path, &inventory))
            else {
                continue;
            };
            let entries = document.top_level(self.open_documents.contains_key(uri), canceled)?;
            let path = uri_to_path(uri).and_then(|p| canonicalize_file_path(&p));
            let variants = path
                .as_ref()
                .and_then(|p| inventory.get(p))
                .map(Vec::as_slice)
                .unwrap_or(std::slice::from_ref(&module));
            for entry in entries {
                if canceled.is_some_and(|c| c.load(Ordering::Relaxed)) {
                    return None;
                }
                for module in variants {
                    symbols.push(Symbol {
                        name: entry.name.clone(),
                        module: Some(module.clone()),
                        uri: uri.clone(),
                        range: range_json(&document.text, entry.selection),
                        kind: entry.kind,
                    });
                }
            }
        }
        symbols.sort_by(|left, right| (&left.name, &left.uri).cmp(&(&right.name, &right.uri)));
        Some(symbols)
    }

    fn symbols_in_workspace(&self, root: &Path, canceled: &AtomicBool) -> Option<Vec<Symbol>> {
        self.collect_symbols(root, Some(canceled))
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
        self.workspace_root_for(&path) == Some(root) || self.inventory(root).contains_key(&path)
    }

    fn formatting(&self, params: &Value, canceled: &AtomicBool) -> Vec<Value> {
        if canceled.load(Ordering::Relaxed) {
            return Vec::new();
        }
        let Some(uri) = params.pointer("/textDocument/uri").and_then(Value::as_str) else {
            return Vec::new();
        };
        if sdk_document(uri) {
            return Vec::new();
        }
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
        let parsed = document.parsed();
        if let Some((_, declaration)) = parsed
            .loop_labels
            .iter()
            .find(|(span, _)| span.start <= offset && offset <= span.end)
        {
            return declaration.map_or(
                Value::Null,
                |span| json!({ "uri": self.client_uri(uri), "range": range_json(&document.text, span) }),
            );
        }
        let token = document
            .tokens()
            .iter()
            .find(|token| token.span.start <= offset && offset <= token.span.end)
            .cloned();
        let Some(token) = token else {
            return Value::Null;
        };
        let TokenKind::Word(name) = token.kind else {
            return Value::Null;
        };
        if let Some(local) = self
            .local_symbols(document)
            .iter()
            .filter(|local| {
                local.name == name
                    && ((local.scope_start <= offset
                        && offset <= local.scope_end
                        && offset >= local.visible_from)
                        || local.span.start <= offset && offset <= local.span.end)
            })
            .max_by_key(|local| local.span.start)
        {
            return json!({ "uri": self.client_uri(uri), "range": range_json(&document.text, local.span) });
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
        let imports = ImportScope::new(self, workspace_root, module.as_deref());
        let qualified_target = qualified_path_at(document.tokens(), token.span)
            .filter(|path| path.len() > 1 && path.last() == Some(&name))
            .and_then(|path| imports.qualified_import_target(&parsed.module, &path));
        let target_module = if declaration {
            module.clone()
        } else {
            qualified_target
                .as_ref()
                .map(|(target, _)| target.clone())
                .or_else(|| {
                    imports
                        .imported_symbol(&parsed.module, &name)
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
                    imports
                        .imported_symbol(&parsed.module, &name)
                        .map(|(_, target)| target)
                })
                .unwrap_or_else(|| name.clone())
        };
        symbols
            .into_iter()
            .find(|symbol| symbol.name == target_name && symbol.module == target_module)
            .map(|symbol| json!({ "uri": self.client_uri(&symbol.uri), "range": symbol.range }))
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
            "loop_counter",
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
                let parsed = document.parsed();
                let workspace_root =
                    uri_to_path(uri).and_then(|path| self.workspace_for_file(&path));
                let current = uri_to_path(uri).and_then(|path| self.module_name(&path));
                let imports = ImportScope::new(self, workspace_root, current.as_deref());
                let mut names = current
                    .into_iter()
                    .collect::<std::collections::BTreeSet<_>>();
                let mut aliases = BTreeMap::<(String, String), BTreeSet<String>>::new();
                for item in &parsed.module.items {
                    if canceled.load(Ordering::Relaxed) {
                        return (names, aliases);
                    }
                    let ItemKind::Use {
                        path, alias, group, ..
                    } = &item.kind
                    else {
                        continue;
                    };
                    if !group.is_empty() {
                        for member in group {
                            let mut target = path.clone();
                            target.push(member.name.clone());
                            if let Some(key) = imports.import_target(&target) {
                                aliases.entry(key).or_default().insert(
                                    member.alias.clone().unwrap_or_else(|| member.name.clone()),
                                );
                            }
                        }
                    } else if path.len() > 1 {
                        if let Some(key) = imports.import_target(path) {
                            aliases.entry(key).or_default().insert(
                                alias
                                    .clone()
                                    .unwrap_or_else(|| path.last().unwrap().clone()),
                            );
                        }
                    } else if !path.is_empty() {
                        let namespace = imports.qualify(path);
                        if let Some(packages) = imports
                            .compilation
                            .as_ref()
                            .filter(|p| p.package_namespaces.contains(&namespace))
                        {
                            for (public, target) in &packages.exports {
                                if let (Some((owner, label)), Some((module, name))) =
                                    (public.rsplit_once("::"), target.rsplit_once("::"))
                                {
                                    if owner == namespace {
                                        aliases
                                            .entry((module.to_owned(), name.to_owned()))
                                            .or_default()
                                            .insert(label.to_owned());
                                    }
                                }
                            }
                        } else {
                            names.insert(namespace);
                        }
                    }
                }
                if let Some(compilation) = &imports.compilation {
                    let manifest = &compilation.project.manifest;
                    for provider in memobits_resolve::PROVIDERS.iter().filter(|p| {
                        manifest
                            .host
                            .as_ref()
                            .is_some_and(|h| h.requests(p.capability))
                    }) {
                        let namespace = aliases.get(&(
                            "host::cli".into(),
                            provider.cli_module().rsplit("::").next().unwrap().into(),
                        ));
                        for name in provider
                            .api(manifest.alloc())
                            .chain(manifest.host.iter().flat_map(|h| h.custom_api(provider)))
                            .map(|(name, _, _)| {
                                if provider.capability == "fs_read" && name == "get" {
                                    "read"
                                } else {
                                    name
                                }
                            })
                            .chain(
                                [
                                    "read_into",
                                    "read_line_into",
                                    "write_bytes",
                                    "write",
                                    "print",
                                    "println",
                                    "writeln",
                                    "write_owned",
                                ]
                                .into_iter()
                                .filter(|_| provider.capability == "console"),
                            )
                        {
                            if let Some(labels) = namespace {
                                for label in labels {
                                    items.push(
                                        json!({"label":format!("{label}::{}",name),"kind":3}),
                                    );
                                }
                            }
                            if let Some(labels) =
                                aliases.get(&(provider.cli_module().into(), name.into()))
                            {
                                for label in labels {
                                    items.push(json!({"label":label,"kind":3}));
                                }
                            }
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
            if let Some(labels) = imported.1.get(&(module.clone(), symbol.name.clone())) {
                for label in labels {
                    items.push(json!({ "label": label, "kind": symbol.kind }));
                }
            } else if imported.0.contains(module) {
                items.push(json!({ "label": symbol.name, "kind": symbol.kind }));
            }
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

    fn local_symbols<'a>(&self, document: &'a Document) -> &'a [LocalSymbol] {
        &self.local_index(document).declarations
    }

    fn local_index<'a>(&self, document: &'a Document) -> &'a LocalIndex {
        document.locals.get_or_init(|| {
            let parsed = document.parsed();
            let tokens = document.tokens();
            let mut locals = LocalIndex::default();
            for item in &parsed.module.items {
                let ItemKind::Function {
                    parameters, body, ..
                } = &item.kind
                else {
                    continue;
                };
                for parameter in parameters {
                    if let Some(span) = declaration_span(tokens, &parameter.name, parameter.span) {
                        locals.restricted.insert(span.start);
                        locals.push(LocalSymbol {
                            name: parameter.name.clone(),
                            span,
                            visible_from: body.span.start,
                            scope_start: body.span.start,
                            scope_end: body.span.end,
                        });
                    }
                }
                collect_block_locals(body, tokens, &mut locals);
            }
            locals.normalize_uses(&document.text);
            locals
        })
    }

    fn inventory(&self, root: &Path) -> BTreeMap<PathBuf, Vec<String>> {
        let mut result: BTreeMap<PathBuf, Vec<String>> = BTreeMap::new();
        let modules = match crate::web_project::load(root, None, None) {
            Ok(project) => {
                if let Ok(graph) =
                    self.declared_graph(root, project.clone(), self.source_overrides())
                {
                    for module in graph.source_modules() {
                        result.entry(module.path).or_default().push(module.name);
                    }
                    return result;
                }
                project.modules
            }
            Err(_) => discover_modules(root).unwrap_or_default(),
        };
        for module in modules {
            result.entry(module.path).or_default().push(module.name);
        }
        result
    }

    fn module_in(
        &self,
        root: &Path,
        path: &Path,
        inventory: &BTreeMap<PathBuf, Vec<String>>,
    ) -> Option<String> {
        let path = canonicalize_file_path(path)?;
        if let Some(module) = inventory.get(&path) {
            return module.first().cloned();
        }
        if self.workspace_root_for(&path) != Some(root) {
            return None;
        }
        let source = crate::web_project::load(root, None, None)
            .map(|p| p.source_root)
            .unwrap_or_else(|_| root.to_owned());
        let relative = path.strip_prefix(source).ok()?;
        Some(
            relative
                .with_extension("")
                .components()
                .filter_map(|c| c.as_os_str().to_str())
                .collect::<Vec<_>>()
                .join("::"),
        )
    }

    fn module_name(&self, path: &Path) -> Option<String> {
        let root = self.workspace_for_file(path)?;
        self.module_in(root, path, &self.inventory(root))
    }
}

// One import context per request. A dependency can have the same local
// module names as the root project or another dependency.
struct ImportScope {
    current: String,
    compilation: Option<memobits_project::PackageCompilation>,
}

impl ImportScope {
    fn new(server: &Server, root: Option<&Path>, current: Option<&str>) -> Self {
        let compilation = root
            .and_then(|r| {
                let project = crate::web_project::load(r, None, None).ok()?;
                server
                    .declared_graph(r, project, server.source_overrides())
                    .ok()
            })
            .map(|graph| graph.compilation());
        Self {
            current: current.unwrap_or_default().to_owned(),
            compilation,
        }
    }

    fn qualify(&self, path: &[String]) -> String {
        self.compilation.as_ref().map_or_else(
            || path.join("::"),
            |packages| {
                memobits_resolve::expand_package_path(&self.current, path, packages).join("::")
            },
        )
    }

    fn imported_symbol(
        &self,
        module: &memobits_syntax::Module,
        local_name: &str,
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
                        self.import_target(&target)
                    })?
                });
            }
            if path.len() <= 1
                || alias.as_deref().unwrap_or_else(|| path.last().unwrap()) != local_name
            {
                return None;
            }
            self.import_target(path)
        })
    }

    fn import_target(&self, path: &[String]) -> Option<(String, String)> {
        let full = self.qualify(path);
        let (module, name) = full.rsplit_once("::")?;
        Some((module.to_owned(), name.to_owned()))
    }

    fn qualified_import_target(
        &self,
        module: &memobits_syntax::Module,
        path: &[String],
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
            self.import_target(&target)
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
        .take_while(|token| token.span.start < within.end)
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
    output: &mut LocalIndex,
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
                        if field.binding == field.field {
                            output.restricted.insert(span.start);
                        }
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
                index,
                items,
                step,
                body,
                ..
            } => {
                if let Some((name, span)) = index {
                    output.push(LocalSymbol {
                        name: name.clone(),
                        span: *span,
                        visible_from: body.span.start,
                        scope_start: body.span.start,
                        scope_end: body.span.end,
                    });
                }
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
    if let Some(tail) = &block.tail {
        collect_expr_locals(tail, tokens, output);
    }
}

fn collect_expr_locals(
    expression: &Expr,
    tokens: &[memobits_syntax::Token],
    output: &mut LocalIndex,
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
                let before = output.declarations.len();
                collect_pattern_locals(&arm.pattern, scope_start, scope_end, tokens, output);
                for binding in &output.declarations[before..] {
                    output.restricted.insert(binding.span.start);
                }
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
        | ExprKind::EmbeddedBytes(_)
        | ExprKind::StringLiteral(_)
        | ExprKind::CharLiteral(_)
        | ExprKind::Bool(_) => {}
        ExprKind::Path(path) => {
            if let [name] = path.as_slice() {
                output.uses.push((name.clone(), expression.span));
            }
        }
    }
}

fn collect_pattern_locals(
    pattern: &Pattern,
    scope_start: usize,
    scope_end: usize,
    tokens: &[memobits_syntax::Token],
    output: &mut LocalIndex,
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
    output: &mut LocalIndex,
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
const MAX_HEADER_BYTES: usize = 8192;

/// Answer a request on its own thread. A panic in the handler becomes a
/// JSON-RPC internal error response instead of a request that never ends.
fn spawn_request(
    server: &Server,
    sender: &mpsc::Sender<LoopEvent>,
    id: Value,
    method: &'static str,
    params: Value,
    canceled: Arc<AtomicBool>,
    handler: impl FnOnce(&Server, &Value, &AtomicBool, &mut Option<EditTrust>) -> Value + Send + 'static,
) {
    if canceled.load(Ordering::Relaxed) {
        drop(params);
        let _ = sender.send(LoopEvent::RequestFinished {
            id,
            method: method.into(),
            result: Ok(Value::Null),
            edit_trust: None,
            canceled,
        });
        return;
    }
    let snapshot = server.clone();
    let request_sender = sender.clone();
    let failure_id = id.clone();
    let spawned = thread::Builder::new()
        .stack_size(super::COMPILER_STACK_SIZE)
        .spawn(move || {
            let mut edit_trust = None;
            let result = if canceled.load(Ordering::Relaxed) {
                Ok(Value::Null)
            } else {
                panic::catch_unwind(AssertUnwindSafe(|| {
                    handler(&snapshot, &params, &canceled, &mut edit_trust)
                }))
                .map_err(|payload| internal_error(method, payload.as_ref()))
            };
            // Release this revision before the event loop admits a replacement.
            drop(snapshot);
            drop(params);
            let _ = request_sender.send(LoopEvent::RequestFinished {
                id,
                method: method.into(),
                result,
                edit_trust,
                canceled,
            });
        });
    if let Err(error) = spawned {
        let _ = sender.send(LoopEvent::RequestFinished {
            id: failure_id,
            method: method.into(),
            result: Err(format!("{method}: cannot start a request thread: {error}")),
            edit_trust: None,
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

fn read_message(input: &mut impl BufRead) -> io::Result<Option<(Value, usize)>> {
    let mut length = None;
    let mut remaining = MAX_HEADER_BYTES;
    loop {
        let mut line = String::new();
        let read = io::Read::take(&mut *input, remaining as u64 + 1).read_line(&mut line)?;
        if read > remaining {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "LSP header exceeds 8192 bytes",
            ));
        }
        if read == 0 {
            return if remaining == MAX_HEADER_BYTES {
                Ok(None)
            } else {
                Err(io::Error::new(
                    io::ErrorKind::UnexpectedEof,
                    "truncated LSP header",
                ))
            };
        }
        remaining -= read;
        if line == "\r\n" || line == "\n" {
            break;
        }
        if let Some(value) = line.strip_prefix("Content-Length:") {
            if length.is_some() {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    "duplicate Content-Length",
                ));
            }
            length = Some(value.trim().parse::<usize>().map_err(|_| {
                io::Error::new(io::ErrorKind::InvalidData, "invalid Content-Length")
            })?);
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
        .map(|message| Some((message, length)))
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

fn publish_document(
    output: &mut impl Write,
    published: &mut BTreeMap<String, String>,
    key: &str,
    client: String,
    diagnostics: Vec<Value>,
    version: Option<i64>,
) -> io::Result<()> {
    if let Some(old) = published.remove(key).filter(|old| old != &client) {
        write_message(
            output,
            &json!({"jsonrpc":"2.0","method":"textDocument/publishDiagnostics","params":{"uri":old,"diagnostics":[]}}),
        )?;
    }
    if !diagnostics.is_empty() {
        published.insert(key.to_owned(), client.clone());
    }
    let mut params = json!({ "uri": client, "diagnostics": diagnostics });
    if let Some(version) = version {
        params["version"] = json!(version);
    }
    write_message(
        output,
        &json!({ "jsonrpc": "2.0", "method": "textDocument/publishDiagnostics", "params": params }),
    )
}

fn project_diagnostic(root: &Path, error: CliError) -> BTreeMap<String, Vec<Value>> {
    let CliError::Project { kind, message } = error else {
        return BTreeMap::new();
    };
    let mut manifest = root.join("project.toml");
    if manifest.symlink_metadata().is_err() && root.join("policy.json").is_file() {
        manifest = root.join("policy.json");
    }
    let Some(uri) = project_input_uri(&manifest) else {
        return BTreeMap::new();
    };
    // Graph errors have no source span. Anchor at the manifest start.
    let start = json!({"line":0,"character":0});
    BTreeMap::from([(
        uri,
        vec![json!({
            "range":{"start":start,"end":start}, "severity":1,
            "code":format!("PE{:03}",kind.code()), "source":"memobits", "message":message
        })],
    )])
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
    position_with_accuracy(text, position).map(|(offset, _)| offset)
}

// Keep navigation's existing clamping, but never trust a clamped edit.
fn position_with_accuracy(text: &str, position: &Value) -> Option<(usize, bool)> {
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
            return Some((start + relative, true));
        }
        units += ch.len_utf16();
        if units > target_character {
            return Some((start + relative, false));
        }
    }
    Some((
        line_end,
        units == target_character && !line_text.ends_with('\r'),
    ))
}

fn canonicalize_file_path(path: &Path) -> Option<PathBuf> {
    file_uri::canonical_file(path).ok()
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
    fn unchanged_open_revisions_match_fresh_checks_after_external_changes() {
        let dir = std::env::temp_dir().join(format!("mb-lsp-revisions-{}", std::process::id()));
        fs::create_dir(&dir).unwrap();
        let dir = dir.canonicalize().unwrap();
        let mut folders = vec![];
        let mut overlays = vec![];
        for (name, source) in [
            (
                "one",
                r#"fn main() -> i32 { let data := embed_text("data.txt"); data.len() as i32 }"#,
            ),
            ("two", "use helper::answer; fn main() -> i32 { answer() }"),
        ] {
            let root = dir.join(name);
            fs::create_dir_all(root.join("src")).unwrap();
            fs::write(
                root.join("project.toml"),
                format!("[package]\nname='{name}'\n[host.cli]\nentry='main::main'\n"),
            )
            .unwrap();
            let main = root.join("src/main.mb");
            fs::write(&main, source).unwrap();
            folders.push(json!({"uri":path_to_uri(&root).unwrap()}));
            overlays.push(json!({"textDocument":{"uri":path_to_uri(&main).unwrap(),"text":source,"version":1}}));
        }
        let data = dir.join("one/data.txt");
        let helper = dir.join("two/src/helper.mb");
        let helper_uri = path_to_uri(&helper).unwrap();
        let good = "pub fn answer() -> i32 { 42 }";
        fs::write(&data, "hello").unwrap();
        fs::write(&helper, good).unwrap();
        let fresh = || {
            let mut server = Server {
                roots: BTreeMap::new(),
                documents: BTreeMap::new(),
                open_documents: BTreeMap::new(),
                published: BTreeMap::new(),
                sessions: Default::default(),
                document_changes: false,
                hierarchical_symbols: false,
                quick_fixes: false,
                shutdown: false,
            };
            server.initialize(&json!({"workspaceFolders":folders}));
            for overlay in &overlays {
                server.did_open(overlay);
            }
            server
        };
        let mut server = fresh();
        let publish = |server: &mut Server| {
            let mut out = vec![];
            server.publish_all(&mut out).unwrap();
            out
        };
        let baseline = publish(&mut server);
        assert!(server.documents[&helper_uri].syntax.get().is_none());
        let uri = overlays[1]["textDocument"]["uri"].as_str().unwrap();
        let open = &server.documents[uri];
        assert!(open.diagnostics.get().unwrap().is_empty());
        assert!(open.syntax.get().is_none());
        assert!(!open.tokens().is_empty());
        let mut edited = fresh();
        for (version, text) in [(2, "fn broken("), (3, "fn main()->i32 { 42 }")] {
            assert!(edited.did_change(&json!({
                "textDocument":{"uri":uri,"version":version},
                "contentChanges":[{"text":text}]
            })));
            publish(&mut edited);
            let doc = &edited.documents[uri];
            let parsed = memobits_syntax::parse(SourceId(0), text);
            let expected: Vec<_> = parsed
                .diagnostics
                .iter()
                .chain(&parsed.warnings)
                .map(|d| diagnostic_json(d, text))
                .collect();
            assert_eq!(doc.diagnostics.get().unwrap(), &expected);
            assert_eq!(doc.syntax.get().is_none(), version == 3);
        }
        let original = server.documents[&helper_uri].clone();
        fs::remove_file(&data).unwrap();
        let missing = publish(&mut server);
        assert!(Arc::ptr_eq(&original, &server.documents[&helper_uri]));
        assert_ne!(missing, baseline);
        assert_eq!(missing, publish(&mut fresh()));
        fs::write(&helper, "pub fn answer() -> bool { false }").unwrap();
        let changed = publish(&mut server);
        assert_ne!(changed, missing);
        assert_eq!(changed, publish(&mut fresh()));
        fs::write(&data, "hello").unwrap();
        fs::write(&helper, good).unwrap();
        assert_eq!(baseline, publish(&mut server));
        fs::write(&helper, "(").unwrap();
        publish(&mut server);
        assert!(server.published.contains_key(&helper_uri));
        fs::remove_file(&helper).unwrap();
        let removed = publish(&mut server);
        assert!(!server.documents.contains_key(&helper_uri));
        assert!(!server.published.contains_key(&helper_uri));
        let clear = json!({"jsonrpc":"2.0","method":"textDocument/publishDiagnostics",
            "params":{"uri":helper_uri,"diagnostics":[]}})
        .to_string();
        assert!(String::from_utf8(removed).unwrap().contains(&clear));
        assert_eq!(publish(&mut server), publish(&mut fresh()));
        fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn export_reuse_is_local_to_each_workspace_and_never_requires_the_session_lock() {
        thread::Builder::new()
            .stack_size(crate::COMPILER_STACK_SIZE)
            .spawn(check_export_reuse)
            .unwrap()
            .join()
            .unwrap();
    }

    fn check_export_reuse() {
        let base = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples/apps");
        let project = base.join("reading-parser").canonicalize().unwrap();
        let other = base.join("batch-summary").canonicalize().unwrap();
        let server = Server {
            roots: BTreeMap::new(),
            documents: BTreeMap::new(),
            open_documents: BTreeMap::new(),
            published: BTreeMap::new(),
            sessions: Default::default(),
            document_changes: false,
            hierarchical_symbols: false,
            quick_fixes: false,
            shutdown: false,
        };
        let loaded = Project::load(&project, None).unwrap();
        let check = |root: &Path, manifest: &Project| {
            server
                .declared_graph(root, manifest.clone(), BTreeMap::new())
                .unwrap();
        };
        let reused = |root: &Path| server.sessions.lock().unwrap()[root].exports.hits();
        check(&project, &loaded);
        assert_eq!(reused(&project), 0);
        check(&project, &loaded);
        assert!(reused(&project) > 0);
        check(&other, &loaded);
        assert_eq!(reused(&other), 0);
        // Concurrent navigation bypasses the cache, even for a rejected edit.
        let guard = server.sessions.lock().unwrap();
        let graph = PackageGraph::declared(loaded.clone()).unwrap();
        let overrides = graph
            .source_modules()
            .into_iter()
            .filter(|module| !module.namespace.is_empty())
            .map(|module| (module.path, "(".to_owned()))
            .collect();
        assert!(server
            .declared_graph(&project, loaded.clone(), overrides)
            .is_err());
        drop(guard);
        check(&project, &Project::load(&other, None).unwrap());
        assert!(server.sessions.lock().unwrap()[&project].exports.is_empty());
    }

    #[test]
    fn requests_keep_their_revision_through_edits_and_save() {
        let uri = "file:///revision.mb";
        let mut server = Server {
            roots: BTreeMap::new(),
            documents: BTreeMap::new(),
            open_documents: BTreeMap::new(),
            published: BTreeMap::new(),
            sessions: Default::default(),
            document_changes: false,
            hierarchical_symbols: false,
            quick_fixes: false,
            shutdown: false,
        };
        server.did_open(&json!({"textDocument":{"uri":uri,"version":1,"text":"("}}));
        let request = server.clone();
        let old = &request.documents[uri];
        assert!(!old.parsed().diagnostics.is_empty());
        server.did_save(&json!({"textDocument":{"uri":uri},"text":"("}));
        assert!(Arc::ptr_eq(old, &server.documents[uri]));
        assert!(std::ptr::eq(old.parsed(), server.documents[uri].parsed()));
        assert!(std::ptr::eq(old.tokens(), server.documents[uri].tokens()));
        let change = json!({
            "textDocument":{"uri":uri,"version":2},
            "contentChanges":[{"text":"abc"},{"text":"","range":{
                "start":{"line":0,"character":0},"end":{"line":0,"character":3}
            }}]
        });
        assert!(server.did_change(&change));
        let recovered = server.documents[uri].clone();
        assert_eq!(recovered.text, "");
        assert!(std::ptr::eq(
            server.local_index(&recovered),
            server.local_index(&recovered)
        ));
        assert!(recovered.parsed().diagnostics.is_empty());
        assert_eq!(
            recovered.tokens(),
            memobits_syntax::lex(SourceId(0), "").tokens
        );
        assert!(!server.did_change(&change));
        assert!(Arc::ptr_eq(&recovered, &server.documents[uri]));
        server.did_save(&json!({"textDocument":{"uri":uri},"text":"("}));
        let saved = &server.documents[uri];
        assert_eq!(saved.version, Some(2));
        assert!(!saved.version_trusted);
        assert!(!recovered.edit_session.load(Ordering::Relaxed));
        assert!(!old.edit_session.load(Ordering::Relaxed));
        assert!(!saved.parsed().diagnostics.is_empty());
        assert_eq!(saved.tokens(), old.tokens());
        assert_eq!(old.text, "(");
        assert_eq!(old.version, Some(1));
        assert!(recovered.parsed().diagnostics.is_empty());
    }

    #[test]
    fn replacing_an_open_document_revokes_edits_from_all_earlier_versions() {
        let uri = "file:///reopened.mb";
        let mut server = Server {
            roots: BTreeMap::new(),
            documents: BTreeMap::new(),
            open_documents: BTreeMap::new(),
            published: BTreeMap::new(),
            sessions: Default::default(),
            document_changes: false,
            hierarchical_symbols: false,
            quick_fixes: true,
            shutdown: false,
        };
        let open = json!({"textDocument":{"uri":uri,"version":1,"text":"fn main(x i32) {}"}});
        for close in [true, false] {
            server.did_open(&open);
            let pending = server.documents[uri].edit_session.clone();
            assert!(server.did_change(&json!({
                "textDocument":{"uri":uri,"version":2},
                "contentChanges":[{"text":"fn main() {}"}]
            })));
            assert!(pending.load(Ordering::Relaxed));
            if close {
                server.did_close(uri);
                assert!(!pending.load(Ordering::Relaxed));
            }
            server
                .did_open(&json!({"textDocument":{"uri":uri,"version":1,"text":"fn other() {}"}}));
            assert!(!pending.load(Ordering::Relaxed));
            assert!(server.documents[uri].edit_session.load(Ordering::Relaxed));
        }
    }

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
    fn queued_frames_are_bounded_by_count_and_wire_bytes() {
        assert_eq!(input_credits(1), 1);
        assert_eq!(input_credits(4 << 20), 1);
        assert_eq!(input_credits((4 << 20) + 1), 2);
        assert_eq!(input_credits(MAX_MESSAGE_BYTES), INPUT_WINDOW);
    }

    #[test]
    fn header_limit_includes_every_line_and_the_separator() {
        let suffix = "\r\nContent-Length: 2\r\n\r\n";
        let padding = MAX_HEADER_BYTES - suffix.len();
        let valid = format!("{}{}{{}}", "x".repeat(padding), suffix);
        assert_eq!(
            read_message(&mut valid.as_bytes()).unwrap(),
            Some((json!({}), 2))
        );
        for malformed in [
            "x".repeat(MAX_HEADER_BYTES + 1),
            "X: 0\r\n".repeat(MAX_HEADER_BYTES / 6 + 1),
            format!("{}{}{{}}", "x".repeat(padding + 1), suffix),
            "Content-Length: 1\r\nContent-Length: 2\r\n\r\n{}".to_owned(),
        ] {
            let error = read_message(&mut malformed.as_bytes()).unwrap_err();
            assert_eq!(error.kind(), io::ErrorKind::InvalidData);
        }
        let error = read_message(&mut "Content-Length: 2\r\n".as_bytes()).unwrap_err();
        assert_eq!(error.kind(), io::ErrorKind::UnexpectedEof);
    }

    #[test]
    fn registered_cancellation_survives_unmatched_notification_pressure() {
        let registry = CancellationRegistry::default();
        let token = registry.register(&json!("live"));
        for id in 0..100 {
            registry.cancel(&json!(id));
        }
        registry.cancel(&json!("live"));
        assert!(token.load(Ordering::Relaxed));
        registry.finish(&json!("live"));
        let state = registry.0.lock().unwrap();
        assert!(state.pending.is_empty());
        assert_eq!(state.requested.len(), INPUT_WINDOW);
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
            open_documents: BTreeMap::new(),
            published: BTreeMap::new(),
            sessions: Default::default(),
            document_changes: false,
            hierarchical_symbols: false,
            quick_fixes: false,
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
            |_, _, _, _| panic!("simulated internal compiler error"),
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
