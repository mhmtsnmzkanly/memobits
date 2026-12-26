//! Policy-scoped native implementation of the scalar event transport.
mod files;
mod net;
mod process;
mod store;

use memobits_host::custom::{Kind, Registry, Value};
use memobits_runtime::{Host, RunOptions};
use serde_json::Value as Json;
use std::{
    collections::BTreeMap,
    io::Read,
    path::Path,
    sync::{
        mpsc::{self, Receiver, SyncSender},
        Arc, Mutex,
    },
    time::{Duration, Instant},
};

pub(super) const LIMIT: usize = 1 << 20;
#[derive(Clone, Debug)]
pub(super) struct Event {
    pub kind: i32,
    pub id: i32,
    pub status: i32,
    pub x: i32,
    pub y: i32,
    pub data: Vec<u8>,
    pub binary: bool,
}
impl Event {
    pub fn result(id: i32, status: i32) -> Self {
        Self {
            kind: 2,
            id,
            status,
            x: 0,
            y: 0,
            data: Vec::new(),
            binary: false,
        }
    }
}
struct Command {
    op: i32,
    args: [i32; 6],
    data: Vec<u8>,
    binary: bool,
}
#[derive(Default)]
struct Wire {
    current: Option<Event>,
    pending: Option<Command>,
    commands: Vec<Command>,
    total: usize,
}
impl Wire {
    fn begin(&mut self, a: &[Value]) -> Result<(), String> {
        let n = ints(a)?;
        if self.current.is_none() || self.pending.is_some() || !matches!(n[7], 0 | 1) {
            return Err("invalid wire begin".into());
        }
        self.pending = Some(Command {
            op: n[0],
            args: n[1..7].try_into().unwrap(),
            data: Vec::new(),
            binary: n[7] == 1,
        });
        Ok(())
    }
    fn push(&mut self, a: &[Value]) -> Result<(), String> {
        let n = ints(a)?;
        let (word, count) = (n[0], n[1]);
        if !(1..=3).contains(&count) || word < 0 || (word as u32) >= (1 << (8 * count)) {
            return Err("invalid wire word".into());
        }
        let p = self.pending.as_mut().ok_or("wire push without begin")?;
        self.total = self
            .total
            .checked_add(count as usize)
            .filter(|n| *n <= LIMIT)
            .ok_or("wire byte budget exceeded")?;
        p.data
            .extend_from_slice(&word.to_le_bytes()[..count as usize]);
        Ok(())
    }
    fn forward(&mut self, a: &[Value]) -> Result<(), String> {
        let n = ints(a)?;
        let start = usize::try_from(n[0]).map_err(|_| "invalid forward offset")?;
        let count = usize::try_from(n[1]).map_err(|_| "invalid forward count")?;
        let event = self.current.as_ref().ok_or("wire outside turn")?;
        let p = self.pending.as_mut().ok_or("wire forward without begin")?;
        if event.binary != p.binary {
            return Err("wire forward mode mismatch".into());
        }
        let end = start.checked_add(count).ok_or("invalid forward range")?;
        let bytes = event.data.get(start..end).ok_or("invalid forward range")?;
        self.total = self
            .total
            .checked_add(count)
            .filter(|n| *n <= LIMIT)
            .ok_or("wire byte budget exceeded")?;
        p.data.extend_from_slice(bytes);
        Ok(())
    }
    fn finish(&mut self) -> Result<(), String> {
        if self.commands.len() >= 128 {
            return Err("wire command budget exceeded".into());
        }
        let p = self.pending.take().ok_or("wire finish without begin")?;
        if !p.binary && std::str::from_utf8(&p.data).is_err() {
            return Err("invalid wire UTF-8".into());
        }
        self.commands.push(p);
        Ok(())
    }
    fn read(&self, name: &str, a: &[Value]) -> Result<i32, String> {
        let event = self.current.as_ref().ok_or("wire outside turn")?;
        let i = if a.is_empty() { 0 } else { ints(a)?[0] };
        let byte = |i: i32| {
            usize::try_from(i)
                .ok()
                .and_then(|i| event.data.get(i))
                .copied()
        };
        Ok(match name {
            "wire_kind" => event.kind,
            "wire_id" => event.id,
            "wire_status" => event.status,
            "wire_x" => event.x,
            "wire_y" => event.y,
            "wire_len" => event.data.len() as i32,
            "wire_mode" => i32::from(event.binary),
            "wire_byte" => byte(i).map_or(-1, i32::from),
            "wire_word" => {
                if byte(i).is_none() {
                    -1
                } else {
                    (0..3)
                        .filter_map(|d| {
                            i.checked_add(d)
                                .and_then(byte)
                                .map(|b| i32::from(b) << (8 * d))
                        })
                        .sum()
                }
            }
            _ => return Err("unknown wire function".into()),
        })
    }
}
fn ints(a: &[Value]) -> Result<Vec<i32>, String> {
    a.iter()
        .map(|v| match v {
            Value::I32(n) => Ok(*n),
            _ => Err("invalid wire type".into()),
        })
        .collect()
}
fn registry(wire: Arc<Mutex<Wire>>) -> Result<Registry, String> {
    let mut reg = Registry::default();
    for (name, arity, result) in [
        ("wire_begin", 8, false),
        ("wire_push", 2, false),
        ("wire_finish", 0, false),
        ("wire_forward", 2, false),
        ("wire_kind", 0, true),
        ("wire_id", 0, true),
        ("wire_status", 0, true),
        ("wire_x", 0, true),
        ("wire_y", 0, true),
        ("wire_len", 0, true),
        ("wire_byte", 1, true),
        ("wire_word", 1, true),
        ("wire_mode", 0, true),
    ] {
        let wire = wire.clone();
        reg.register(
            name,
            &vec![Kind::I32; arity],
            result.then_some(Kind::I32),
            move |args| {
                let mut w = wire.lock().map_err(|_| "wire poisoned")?;
                match name {
                    "wire_begin" => w.begin(args).map(|_| None),
                    "wire_push" => w.push(args).map(|_| None),
                    "wire_forward" => w.forward(args).map(|_| None),
                    "wire_finish" => w.finish().map(|_| None),
                    _ => w.read(name, args).map(|n| Some(Value::I32(n))),
                }
            },
        )?;
    }
    Ok(reg)
}
fn granted(policy: &Json, name: &str) -> bool {
    policy["grants"]
        .as_array()
        .is_some_and(|a| a.iter().any(|v| v == name))
}
fn id(n: i32) -> Result<(), i32> {
    if n > 0 {
        Ok(())
    } else {
        Err(2)
    }
}
struct Timers {
    active: BTreeMap<i32, (Instant, Duration, bool)>,
}
impl Timers {
    fn new() -> Self {
        Self {
            active: BTreeMap::new(),
        }
    }
    fn command(&mut self, op: i32, a: [i32; 6]) -> Result<Option<Event>, i32> {
        let [key, ms, repeat, _, _, _] = a;
        id(key)?;
        if op == 301 {
            self.active.remove(&key);
            return Ok(None);
        }
        if !(1..=30000).contains(&ms) || !matches!(repeat, 0 | 1) || self.active.contains_key(&key)
        {
            return Err(2);
        }
        if self.active.len() >= 16 {
            return Err(4);
        }
        let duration = Duration::from_millis(ms as u64);
        self.active
            .insert(key, (Instant::now() + duration, duration, repeat == 1));
        Ok(None)
    }
    fn next(&self) -> Option<Instant> {
        self.active.values().map(|v| v.0).min()
    }
    fn due(&mut self) -> Option<Event> {
        let now = Instant::now();
        let key = self
            .active
            .iter()
            .filter(|(_, v)| v.0 <= now)
            .min_by_key(|(_, v)| v.0)
            .map(|(k, _)| *k)?;
        let (_, duration, repeat) = self.active.remove(&key)?;
        if repeat {
            self.active.insert(key, (now + duration, duration, true));
        }
        let mut event = Event::result(key, 0);
        event.kind = 50;
        Some(event)
    }
}

struct Broker {
    files: files::Files,
    process: process::Processes,
    network: net::Network,
    storage: store::Storage,
    timers: Timers,
    grants: Json,
    stopped: bool,
    overflow: bool,
}
impl Broker {
    fn new(policy: &Json) -> Result<Self, String> {
        if !policy.is_object() || !policy["grants"].is_array() {
            return Err("policy must contain grants".into());
        }
        Ok(Self {
            files: files::Files::new(policy)?,
            process: process::Processes::new(policy)?,
            network: net::Network::new(policy)?,
            storage: store::Storage::new(policy)?,
            timers: Timers::new(),
            grants: policy.clone(),
            stopped: false,
            overflow: false,
        })
    }
    fn command(&mut self, c: Command, tx: &SyncSender<Event>) {
        let Command {
            op,
            args,
            data,
            binary,
        } = c;
        let result = match op {
            100..=103 | 120..=122 | 124 | 1200..=1299 => {
                self.network.dispatch(op, args, data, binary, tx)
            }
            110..=114 | 125..=127 | 1300..=1399 => {
                self.storage.dispatch(op, args, data, binary, tx)
            }
            300..=301 if granted(&self.grants, "timer") => self.timers.command(op, args),
            1005..=1008 if granted(&self.grants, "system") => {
                self.files.dispatch(op, args, data, binary)
            }
            1000..=1010 if granted(&self.grants, "files") => {
                self.files.dispatch(op, args, data, binary)
            }
            1100..=1103 if granted(&self.grants, "process") => {
                self.process.dispatch(op, args, data, binary, tx)
            }
            1400..=1403 if granted(&self.grants, "system") => self.files.system(op, args),
            1404 => {
                self.stopped = true;
                Ok(None)
            }
            _ => Err(1),
        };
        match result {
            Ok(Some(event)) => {
                if tx.try_send(event).is_err() {
                    self.overflow = true;
                }
            }
            Ok(None) => (),
            Err(status) => {
                if args[0] > 0 {
                    let mut event = Event::result(args[0], status);
                    event.kind = 3;
                    if tx.try_send(event).is_err() {
                        self.overflow = true;
                    }
                }
            }
        }
    }
}
/// Run a policy-scoped Core module as a persistent event session.
pub fn run(
    path: &Path,
    policy_path: &Path,
    engine: crate::Engine,
    options: &RunOptions,
) -> Result<i32, String> {
    let policy_bytes = std::fs::File::open(policy_path)
        .map_err(|e| e.to_string())?
        .take((LIMIT + 1) as u64)
        .bytes()
        .collect::<Result<Vec<_>, _>>()
        .map_err(|e| e.to_string())?;
    if policy_bytes.len() > LIMIT {
        return Err("policy exceeds size limit".into());
    }
    let policy: Json = serde_json::from_slice(&policy_bytes).map_err(|e| e.to_string())?;
    let limits = &policy["limits"];
    let module_limit = limits["moduleBytes"]
        .as_u64()
        .unwrap_or(4 * 1024 * 1024)
        .clamp(8, 4 * 1024 * 1024) as usize;
    let pages = limits["pages"].as_u64().unwrap_or(256).clamp(1, 256);
    let queue = limits["queue"].as_u64().unwrap_or(128).clamp(1, 128) as usize;
    let max_turns = limits["turns"].as_u64().unwrap_or(100000).clamp(1, 100000) as usize;
    let mut bytes = Vec::new();
    std::fs::File::open(path)
        .map_err(|e| e.to_string())?
        .take((module_limit + 1) as u64)
        .read_to_end(&mut bytes)
        .map_err(|e| e.to_string())?;
    inspect(&bytes, module_limit, pages)?;
    let header = memobits_package_abi::artifact::Header::read(&bytes)
        .map_err(|e| e.to_string())?
        .ok_or("platform requires a Memobits artifact header")?;
    if header.host != "cli"
        || header.kind != memobits_package_abi::artifact::Kind::Application
        || header.entry.as_deref() != Some("main::main")
        || header.required != ["custom"]
        || !header.optional.is_empty()
        || !header.dependencies.is_empty()
        || !memobits_package_abi::bundled_dependencies(&bytes)
            .map_err(|e| e.to_string())?
            .is_empty()
    {
        return Err("platform requires a standalone cli application with custom permission".into());
    }
    crate::verify(path, &bytes, &header).map_err(|e| e.to_string())?;
    let mut broker = Broker::new(&policy)?;
    let (tx, rx): (SyncSender<Event>, Receiver<Event>) = mpsc::sync_channel(queue);
    let wire = Arc::new(Mutex::new(Wire {
        current: Some(Event {
            kind: 0,
            id: 0,
            status: 0,
            x: 0,
            y: 0,
            data: Vec::new(),
            binary: false,
        }),
        ..Wire::default()
    }));
    let host = Host {
        custom: memobits_host::inputs::Access::Granted(registry(wire.clone())?),
        ..Host::default()
    };
    let idle = policy["idleMs"].as_u64().unwrap_or(30000).clamp(1, 300000);
    let stop = policy["stopOnResult"].as_i64();
    let mut turns = 0usize;
    let after = |value: i32| -> Result<bool, String> {
        turns += 1;
        if turns > max_turns {
            return Err("turn budget exceeded".into());
        }
        let commands = {
            let mut w = wire.lock().map_err(|_| "wire poisoned")?;
            if w.pending.is_some() {
                return Err("unfinished wire command".into());
            }
            w.current = None;
            w.total = 0;
            std::mem::take(&mut w.commands)
        };
        for command in commands {
            broker.command(command, &tx);
        }
        if broker.overflow {
            return Err("platform event queue exceeded".into());
        }
        if broker.stopped || stop == Some(i64::from(value)) {
            return Ok(false);
        }
        let deadline = Instant::now() + Duration::from_millis(idle);
        let event = loop {
            if let Some(event) = broker.timers.due() {
                break event;
            }
            if let Ok(event) = rx.try_recv() {
                break event;
            }
            let polled = broker.network.poll();
            if polled.len() > queue {
                return Err("platform event queue exceeded".into());
            }
            if !polled.is_empty() {
                for event in polled {
                    if tx.try_send(event).is_err() {
                        return Err("platform event queue exceeded".into());
                    }
                }
                continue;
            }
            let until = broker
                .timers
                .next()
                .unwrap_or(deadline)
                .min(deadline)
                .min(Instant::now() + Duration::from_millis(10));
            match rx.recv_timeout(until.saturating_duration_since(Instant::now())) {
                Ok(event) => break event,
                Err(mpsc::RecvTimeoutError::Timeout) if Instant::now() < deadline => continue,
                _ => return Err("platform session idle timeout".into()),
            }
        };
        wire.lock().map_err(|_| "wire poisoned")?.current = Some(event);
        Ok(true)
    };
    match engine {
        crate::Engine::Auto | crate::Engine::Interpreter => {
            memobits_runtime::run_turns_with_host(&bytes, "main", options, &host, after)
        }
        #[cfg(feature = "wasmtime")]
        crate::Engine::Wasmtime => {
            memobits_runtime::exec_turns_with_host(&bytes, "main", options, &host, after)
        }
    }
    .map_err(|e| e.to_string())
}
fn inspect(bytes: &[u8], limit: usize, pages: u64) -> Result<(), String> {
    if bytes.len() > limit || !bytes.starts_with(b"\0asm\x01\0\0\0") {
        return Err("expected bounded Core Wasm module".into());
    }
    use wasmparser::{Parser, Payload, TypeRef};
    let mut memories = 0;
    for payload in Parser::new(0).parse_all(bytes) {
        match payload.map_err(|e| e.to_string())? {
            Payload::StartSection { .. } | Payload::TableSection(_) | Payload::TagSection(_) => {
                return Err("start, table and tag sections are forbidden".into())
            }
            Payload::ImportSection(s) => {
                for item in s {
                    let item = item.map_err(|e| e.to_string())?;
                    if item.module != "memobits:custom" || !matches!(item.ty, TypeRef::Func(_)) {
                        return Err("unsupported platform import".into());
                    }
                }
            }
            Payload::MemorySection(s) => {
                for m in s {
                    let m = m.map_err(|e| e.to_string())?;
                    memories += 1;
                    if m.memory64 || m.shared || m.maximum.is_none_or(|n| n > pages) {
                        return Err("platform memory must be bounded to 256 pages".into());
                    }
                }
            }
            _ => (),
        }
    }
    if memories > 1 {
        return Err("multiple memories forbidden".into());
    }
    Ok(())
}

/// Parse the shared platform command used by both command-line programs.
pub fn command(args: Vec<std::ffi::OsString>) -> Result<(i32, bool), String> {
    let mut args = args;
    let engine = crate::Engine::take(&mut args).map_err(|e| e.to_string())?;
    let mut args = args.into_iter();
    let usage="platform FILE.wasm --policy POLICY.json [--engine wasmi|wasmtime] [--fuel N] [--exit-code]";
    let path = std::path::PathBuf::from(args.next().ok_or(usage)?);
    if path.as_os_str().as_encoded_bytes().starts_with(b"-") {
        return Err(usage.into());
    }
    let mut policy = None;
    let mut fuel = None;
    let mut exit_code = false;
    while let Some(arg) = args.next() {
        match arg.to_str() {
            Some("--policy") if policy.is_none() => {
                let path = args.next().ok_or(usage)?;
                if path.as_encoded_bytes().starts_with(b"-") {
                    return Err(usage.into());
                }
                policy = Some(std::path::PathBuf::from(path));
            }
            Some("--fuel") if fuel.is_none() => {
                fuel = Some(
                    args.next()
                        .and_then(|n| n.to_str().and_then(|s| s.parse::<u64>().ok()))
                        .filter(|n| *n > 0)
                        .ok_or(usage)?,
                );
            }
            Some("--exit-code") if !exit_code => exit_code = true,
            _ => return Err(usage.into()),
        }
    }
    let options = RunOptions {
        fuel: Some(fuel.unwrap_or(memobits_runtime::DEFAULT_FUEL)),
    };
    Ok((
        run(&path, &policy.ok_or(usage)?, engine, &options)?,
        exit_code,
    ))
}
