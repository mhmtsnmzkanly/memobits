//! Policy-scoped native implementation of the scalar event transport.
mod files;
mod net;
mod process;
mod store;

use memobits_host::custom::{Kind, Registry, Value};
use memobits_runtime::{Host, RunOptions};
use serde_json::Value as Json;
use std::{
    collections::{BTreeMap, VecDeque},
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
        let n = ints::<8>(a)?;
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
        let [word, count] = ints::<2>(a)?;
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
        let [offset, length] = ints::<2>(a)?;
        let start = usize::try_from(offset).map_err(|_| "invalid forward offset")?;
        let count = usize::try_from(length).map_err(|_| "invalid forward count")?;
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
        if matches!(name, "wire_byte" | "wire_word") {
            let [index] = ints::<1>(a)?;
            let tail = usize::try_from(index)
                .ok()
                .and_then(|index| event.data.get(index..))
                .filter(|bytes| !bytes.is_empty());
            return Ok(match (name, tail) {
                ("wire_byte", Some(bytes)) => i32::from(bytes[0]),
                ("wire_word", Some(bytes)) => {
                    let mut word = 0;
                    for (index, byte) in bytes.iter().take(3).enumerate() {
                        word |= i32::from(*byte) << (8 * index);
                    }
                    word
                }
                _ => -1,
            });
        }
        ints::<0>(a)?;
        Ok(match name {
            "wire_kind" => event.kind,
            "wire_id" => event.id,
            "wire_status" => event.status,
            "wire_x" => event.x,
            "wire_y" => event.y,
            "wire_len" => event.data.len() as i32,
            "wire_mode" => i32::from(event.binary),
            _ => return Err("unknown wire function".into()),
        })
    }
}
fn ints<const N: usize>(a: &[Value]) -> Result<[i32; N], String> {
    let a: &[Value; N] = a.try_into().map_err(|_| "invalid wire arity")?;
    let mut decoded = [0; N];
    for (out, value) in decoded.iter_mut().zip(a) {
        let Value::I32(n) = value else {
            return Err("invalid wire type".into());
        };
        *out = *n;
    }
    Ok(decoded)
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
        if !(10..=86400000).contains(&ms)
            || !matches!(repeat, 0 | 1)
            || self.active.contains_key(&key)
        {
            return Err(2);
        }
        if self.active.len() >= 64 {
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
fn fair_event(
    next: &mut usize,
    mut poll: impl FnMut(usize) -> Result<Option<Event>, String>,
) -> Result<Option<Event>, String> {
    for offset in 0..3 {
        let source = (*next + offset) % 3;
        if let Some(event) = poll(source)? {
            *next = (source + 1) % 3;
            return Ok(Some(event));
        }
    }
    Ok(None)
}

fn positive_limit(
    value: &Json,
    name: &str,
    default: u64,
    min: u64,
    max: u64,
) -> Result<u64, String> {
    match value.get(name) {
        None => Ok(default),
        Some(v) => v
            .as_u64()
            .filter(|n| (min..=max).contains(n))
            .ok_or_else(|| format!("invalid {name} limit")),
    }
}

/// Run a policy-scoped Core module as a persistent event session.
pub fn run(
    path: &Path,
    policy_path: &Path,
    engine: crate::Engine,
    options: &RunOptions,
) -> Result<i32, String> {
    let mut policy_bytes = Vec::new();
    std::fs::File::open(policy_path)
        .map_err(|e| e.to_string())?
        .take((LIMIT + 1) as u64)
        .read_to_end(&mut policy_bytes)
        .map_err(|e| e.to_string())?;
    if policy_bytes.len() > LIMIT {
        return Err("policy exceeds size limit".into());
    }
    let policy: Json = serde_json::from_slice(&policy_bytes).map_err(|e| e.to_string())?;
    let limits = &policy["limits"];
    if !limits.is_null() && !limits.is_object() {
        return Err("limits must be an object".into());
    }
    let module_limit =
        positive_limit(limits, "moduleBytes", 4 * 1024 * 1024, 8, 16 * 1024 * 1024)? as usize;
    let pages = positive_limit(limits, "pages", 256, 1, 4096)?;
    let queue = positive_limit(limits, "queue", 128, 1, 128)? as usize;
    let max_turns = positive_limit(limits, "turns", 100000, 1, 1000000)? as usize;
    let idle = positive_limit(&policy, "idleMs", 30000, 1, 300000)?;
    let stop = match policy.get("stopOnResult") {
        None => None,
        Some(value) => Some(
            value
                .as_i64()
                .filter(|n| i32::try_from(*n).is_ok())
                .ok_or("invalid stopOnResult")?,
        ),
    };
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
    let mut turns = 0usize;
    let mut next_source = 0usize;
    let mut socket_events = VecDeque::new();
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
        if commands
            .iter()
            .take(commands.len().saturating_sub(1))
            .any(|c| c.op == 1404)
        {
            return Err("shutdown must be the final command in a turn".into());
        }
        for command in commands {
            broker.command(command, &tx);
        }
        if broker.overflow {
            return Err("platform event queue exceeded".into());
        }
        if broker.stopped || stop == Some(i64::from(value)) {
            return Ok(false);
        }
        if turns >= max_turns {
            return Err("turn budget exceeded".into());
        }
        let deadline = Instant::now() + Duration::from_millis(idle);
        let event = loop {
            if Instant::now() >= deadline {
                return Err("platform session idle timeout".into());
            }
            let ready = fair_event(&mut next_source, |source| {
                Ok(match source {
                    0 => broker.timers.due(),
                    1 => rx.try_recv().ok(),
                    _ => {
                        if socket_events.is_empty() {
                            let polled = broker.network.poll();
                            if polled.len() > queue {
                                return Err("platform event queue exceeded".into());
                            }
                            socket_events.extend(polled);
                        }
                        socket_events.pop_front()
                    }
                })
            })?;
            if let Some(event) = ready {
                break event;
            }
            let until = broker
                .timers
                .next()
                .unwrap_or(deadline)
                .min(deadline)
                .min(Instant::now() + Duration::from_millis(10));
            match rx.recv_timeout(until.saturating_duration_since(Instant::now())) {
                Ok(event) => {
                    next_source = 2;
                    break event;
                }
                Err(mpsc::RecvTimeoutError::Timeout) => continue,
                Err(_) => return Err("platform event queue closed".into()),
            }
        };
        broker.network.delivered(&event);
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
    use wasmparser::{Imports, Parser, Payload, TypeRef};
    let mut memories = 0;
    for payload in Parser::new(0).parse_all(bytes) {
        match payload.map_err(|e| e.to_string())? {
            Payload::StartSection { .. } | Payload::TableSection(_) | Payload::TagSection(_) => {
                return Err("start, table and tag sections are forbidden".into())
            }
            Payload::ImportSection(s) => {
                for item in s {
                    // The platform contract accepts only individual function imports.
                    let Imports::Single(_, item) = item.map_err(|e| e.to_string())? else {
                        return Err("unsupported platform import".into());
                    };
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
                        return Err(format!("platform memory must be bounded to {pages} pages"));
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

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    #[test]
    fn platform_parser_preserves_import_and_memory_limits() {
        let allowed =
            wat::parse_str(r#"(module (import "memobits:custom" "call" (func)) (memory 1 2))"#)
                .unwrap();
        assert!(inspect(&allowed, allowed.len(), 2).is_ok());
        assert!(inspect(&allowed, allowed.len(), 1).is_err());
        for wat in [
            r#"(module (import "other" "call" (func)))"#,
            r#"(module (import "memobits:custom" "data" (memory 1 1)))"#,
            "(module (memory 1))",
        ] {
            let bytes = wat::parse_str(wat).unwrap();
            assert!(inspect(&bytes, bytes.len(), 2).is_err());
        }
    }

    #[test]
    fn denied_commands_preserve_request_identity_without_payload_or_followup() {
        let mut broker = Broker::new(&json!({"grants":[]})).unwrap();
        let (tx, rx) = mpsc::sync_channel(1);
        for (op, args) in [
            (300, [1, 10, 0, 0, 0, 0]),
            (100, [2, 0, 1, 3000, 1, 0]),
            (110, [4, 7, 1, 0, 0, 0]),
            (120, [5, 1, 3000, 0, 0, 0]),
            (121, [6, 5, 65536, 0, 0, 0]),
        ] {
            broker.command(
                Command {
                    op,
                    args,
                    data: vec![],
                    binary: false,
                },
                &tx,
            );
            let event = rx.try_recv().unwrap();
            assert_eq!((event.kind, event.id, event.status), (3, args[0], 1));
            assert_eq!((event.x, event.y), (0, 0));
            assert!(event.data.is_empty() && !event.binary);
            assert!(!broker.overflow);
        }
        assert!(broker.timers.next().is_none());
        drop(tx);
        assert_eq!(rx.try_recv().unwrap_err(), mpsc::TryRecvError::Disconnected);
    }

    #[test]
    fn ready_sources_rotate_fairly() {
        let mut next = 0;
        for expected in [0, 1, 2, 0, 1, 2] {
            let event = fair_event(&mut next, |source| {
                let mut event = Event::result(source as i32, 0);
                event.x = source as i32;
                Ok(Some(event))
            })
            .unwrap()
            .unwrap();
            assert_eq!(event.x, expected);
        }
        let event = fair_event(&mut next, |source| {
            Ok((source == 1).then(|| Event::result(1, 0)))
        })
        .unwrap();
        assert!(event.is_some());
        assert_eq!(next, 2);
    }

    #[test]
    fn policy_limits_reject_invalid_values() {
        assert_eq!(
            positive_limit(&json!({}), "pages", 256, 1, 4096).unwrap(),
            256
        );
        assert_eq!(
            positive_limit(&json!({"pages":4096}), "pages", 256, 1, 4096).unwrap(),
            4096
        );
        for value in [
            json!(0),
            json!(-1),
            json!(4097),
            json!("256"),
            json!(null),
            json!(1.5),
        ] {
            assert!(positive_limit(&json!({"pages":value}), "pages", 256, 1, 4096).is_err());
        }
    }

    #[test]
    fn timers_validate_cancel_and_repeat_without_threads() {
        let mut timers = Timers::new();
        assert!(timers.command(300, [1, 9, 0, 0, 0, 0]).is_err());
        timers.command(300, [1, 86400000, 1, 0, 0, 0]).unwrap();
        assert!(timers.command(300, [1, 10, 0, 0, 0, 0]).is_err());
        timers.active.get_mut(&1).unwrap().0 = Instant::now();
        assert_eq!(timers.due().unwrap().kind, 50);
        assert!(timers.next().is_some());
        timers.command(301, [1, 0, 0, 0, 0, 0]).unwrap();
        assert!(timers.next().is_none());
        for n in 1..=64 {
            timers.command(300, [n, 10, 0, 0, 0, 0]).unwrap();
        }
        assert!(timers.command(300, [65, 10, 0, 0, 0, 0]).is_err());
    }

    #[test]
    fn wire_fixed_arity_decoding_checks_types_and_lengths() {
        assert!(ints::<0>(&[]).unwrap().is_empty());
        assert_eq!(
            ints::<2>(&[Value::I32(-1), Value::I32(i32::MAX)]).unwrap(),
            [-1, i32::MAX]
        );
        assert!(ints::<2>(&[Value::I32(1)]).is_err());
        assert!(ints::<1>(&[Value::I32(1), Value::I32(2)]).is_err());
        assert!(ints::<2>(&[Value::I32(1), Value::I64(2)]).is_err());
    }

    #[test]
    fn wire_indexed_reads_cover_tails_and_invalid_offsets() {
        let w = Wire {
            current: Some(Event {
                data: vec![0x12, 0x34, 0x56, 0xff],
                ..Event::result(1, 0)
            }),
            ..Wire::default()
        };
        for (offset, expected) in [
            (0, 0x563412),
            (1, 0xff5634),
            (2, 0xff56),
            (3, 0xff),
            (4, -1),
            (-1, -1),
            (i32::MAX, -1),
        ] {
            assert_eq!(
                w.read("wire_word", &[Value::I32(offset)]).unwrap(),
                expected
            );
        }
        assert_eq!(w.read("wire_byte", &[Value::I32(3)]).unwrap(), 255);
        assert_eq!(w.read("wire_byte", &[Value::I32(4)]).unwrap(), -1);
        assert!(w.read("wire_byte", &[Value::I64(0)]).is_err());
        assert!(w.read("wire_byte", &[]).is_err());
        assert!(w.read("wire_word", &[]).is_err());
        assert!(w.read("wire_kind", &[Value::I32(0)]).is_err());
        assert_eq!(w.read("wire_kind", &[]).unwrap(), 2);
        assert!(w
            .read("wire_byte", &[Value::I32(0), Value::I32(1)])
            .is_err());
        let empty = Wire {
            current: Some(Event::result(1, 0)),
            ..Wire::default()
        };
        assert_eq!(empty.read("wire_word", &[Value::I32(0)]).unwrap(), -1);
    }

    #[test]
    fn wire_forward_checks_mode_ranges_and_budget() {
        let mut w = Wire {
            current: Some(Event {
                kind: 2,
                id: 1,
                status: 0,
                x: 0,
                y: 0,
                data: vec![0, 255, 1],
                binary: true,
            }),
            pending: Some(Command {
                op: 111,
                args: [0; 6],
                data: vec![],
                binary: true,
            }),
            ..Wire::default()
        };
        assert!(w.forward(&[Value::I32(-1), Value::I32(1)]).is_err());
        assert!(w.forward(&[Value::I32(1), Value::I32(3)]).is_err());
        w.forward(&[Value::I32(1), Value::I32(2)]).unwrap();
        assert_eq!(w.pending.as_ref().unwrap().data, [255, 1]);
        w.pending.as_mut().unwrap().binary = false;
        assert!(w.forward(&[Value::I32(0), Value::I32(1)]).is_err());
        w.pending.as_mut().unwrap().binary = true;
        w.total = LIMIT;
        assert!(w.forward(&[Value::I32(0), Value::I32(1)]).is_err());
    }
}
