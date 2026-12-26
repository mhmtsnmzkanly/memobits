//! Execute explicitly configured programs with fixed arguments and bounded I/O.
use super::{id, Event, LIMIT};
use serde_json::Value;
use std::{
    collections::BTreeMap,
    io::{Read, Write},
    path::{Path, PathBuf},
    process::{Command, Stdio},
    sync::{
        atomic::{AtomicBool, AtomicU8, Ordering},
        mpsc::{self, SyncSender},
        Arc,
    },
    time::{Duration, Instant},
};
struct Program {
    path: PathBuf,
    #[cfg(unix)]
    argv0: PathBuf,
    cwd: PathBuf,
    args: Vec<String>,
    timeout: Duration,
}
struct Running {
    cancel: Arc<AtomicBool>,
    done: Arc<std::sync::Mutex<bool>>,
    signal: Arc<AtomicBool>,
    stdin: Option<SyncSender<Vec<u8>>>,
    monitor: Option<std::thread::JoinHandle<()>>,
}
impl Drop for Running {
    fn drop(&mut self) {
        self.cancel.store(true, Ordering::SeqCst);
        if let Some(t) = self.monitor.take() {
            let _ = t.join();
        }
    }
}
pub(super) struct Processes {
    programs: BTreeMap<i32, Program>,
    running: BTreeMap<i32, Running>,
    #[cfg(test)]
    exit_publication_pause: Option<mpsc::Receiver<()>>,
}
/// Resolve and inspect every ancestor before a trusted command is admitted.
/// Ownership by root or the host user and no group/other write access keep the
/// tree outside the guest's writable capabilities.
#[cfg(unix)]
fn trusted_path(path: &Path, directory: bool) -> Result<PathBuf, String> {
    use std::os::unix::fs::MetadataExt;
    if !path.is_absolute() {
        return Err("trusted paths must be absolute".into());
    }
    let resolved = path.canonicalize().map_err(|e| e.to_string())?;
    let metadata = resolved.metadata().map_err(|e| e.to_string())?;
    if (directory && !metadata.is_dir()) || (!directory && !metadata.is_file()) {
        return Err("trusted path has the wrong type".into());
    }
    // SAFETY: geteuid has no arguments and cannot fail.
    let uid = unsafe { libc::geteuid() };
    for entry in resolved.ancestors() {
        let meta = entry.metadata().map_err(|e| e.to_string())?;
        if (meta.uid() != 0 && meta.uid() != uid) || meta.mode() & 0o022 != 0 {
            return Err(format!("untrusted writable path: {}", entry.display()));
        }
    }
    Ok(resolved)
}
#[cfg(not(unix))]
fn trusted_path(_: &Path, _: bool) -> Result<PathBuf, String> {
    Err("process grants require Unix".into())
}
fn overlaps(a: &Path, b: &Path) -> bool {
    a.starts_with(b) || b.starts_with(a)
}

impl Processes {
    pub(super) fn new(policy: &Value) -> Result<Self, String> {
        #[cfg(not(unix))]
        if policy["grants"]
            .as_array()
            .is_some_and(|a| a.iter().any(|v| v == "process"))
        {
            return Err("process grants require Unix".into());
        }
        let mut out = Self {
            programs: BTreeMap::new(),
            running: BTreeMap::new(),
            #[cfg(test)]
            exit_publication_pause: None,
        };
        let mut writable = Vec::new();
        if let Some(dirs) = policy["dirs"].as_object() {
            for dir in dirs
                .values()
                .filter(|d| d["write"] == true || d["delete"] == true)
            {
                let path = PathBuf::from(dir["path"].as_str().ok_or("directory path required")?);
                writable.push(path.canonicalize().map_err(|e| e.to_string())?);
            }
        }
        if let Some(path) = policy["storage"]["path"].as_str() {
            let path = Path::new(path);
            if let Some(parent) = path.parent() {
                let parent = if parent.as_os_str().is_empty() {
                    Path::new(".")
                } else {
                    parent
                };
                writable.push(parent.canonicalize().map_err(|e| e.to_string())?);
            }
        }
        if let Some(programs) = policy["commands"].as_object() {
            if programs.len() > 32 {
                return Err("too many command grants".into());
            }
            for (key, v) in programs {
                let key = key
                    .parse::<i32>()
                    .ok()
                    .filter(|n| *n > 0 && n.to_string() == *key)
                    .ok_or("invalid command ID")?;
                let argv0 = PathBuf::from(v["path"].as_str().ok_or("command path required")?);
                let path = trusted_path(&argv0, false)?;
                let default_cwd = path.parent().ok_or("command parent required")?;
                let cwd = match v.get("cwd") {
                    Some(value) => trusted_path(
                        Path::new(value.as_str().ok_or("invalid command cwd")?),
                        true,
                    )?,
                    None => trusted_path(default_cwd, true)?,
                };
                let parent = path.parent().ok_or("command parent required")?;
                // Standard executable directories may load adjacent libraries
                // and resources from the same installation tree.
                let tree = if parent
                    .file_name()
                    .is_some_and(|n| n == "bin" || n == "sbin" || n == "libexec")
                {
                    parent
                        .parent()
                        .filter(|p| p.parent().is_some())
                        .unwrap_or(parent)
                } else {
                    parent
                };
                if writable
                    .iter()
                    .any(|dir| overlaps(dir, &cwd) || overlaps(dir, tree))
                {
                    return Err("command or cwd overlaps a writable capability".into());
                }
                let args = v["args"]
                    .as_array()
                    .ok_or("command args required")?
                    .iter()
                    .map(|a| {
                        a.as_str()
                            .map(str::to_owned)
                            .ok_or("invalid command argument")
                    })
                    .collect::<Result<Vec<_>, _>>()?;
                if args.len() > 64 || args.iter().map(String::len).sum::<usize>() > 32768 {
                    return Err("command arguments too large".into());
                }
                let ms = match v.get("timeoutMs") {
                    None => 30000,
                    Some(value) => value.as_u64().ok_or("invalid process timeout")?,
                };
                if !(1..=300000).contains(&ms) {
                    return Err("invalid process timeout".into());
                }
                out.programs.insert(
                    key,
                    Program {
                        path,
                        #[cfg(unix)]
                        argv0,
                        cwd,
                        args,
                        timeout: Duration::from_millis(ms),
                    },
                );
            }
        }
        Ok(out)
    }
    pub(super) fn dispatch(
        &mut self,
        op: i32,
        a: [i32; 6],
        data: Vec<u8>,
        _binary: bool,
        tx: &SyncSender<Event>,
    ) -> Result<Option<Event>, i32> {
        let [req, key, _, _, _, _] = a;
        id(req)?;
        self.running.retain(|_, p| !*p.done.lock().unwrap());
        match op {
            1100 => {
                if self.running.contains_key(&req) {
                    return Err(2);
                }
                if self.running.len() >= 8 {
                    return Err(4);
                }
                let p = self.programs.get(&key).ok_or(1)?;
                let mut command = Command::new(&p.path);
                #[cfg(unix)]
                {
                    use std::os::unix::process::CommandExt;
                    command.arg0(&p.argv0);
                }
                let mut child = command
                    .args(&p.args)
                    .current_dir(&p.cwd)
                    .env_clear()
                    .stdin(Stdio::piped())
                    .stdout(Stdio::piped())
                    .stderr(Stdio::piped())
                    .spawn()
                    .map_err(|_| 3)?;
                let input = child.stdin.take().ok_or(3)?;
                let stdout = child.stdout.take().ok_or(3)?;
                let stderr = child.stderr.take().ok_or(3)?;
                let (input_tx, input_rx) = mpsc::sync_channel::<Vec<u8>>(8);
                let cancel = Arc::new(AtomicBool::new(false));
                let done = Arc::new(std::sync::Mutex::new(false));
                let signal = Arc::new(AtomicBool::new(false));
                let fault = Arc::new(AtomicU8::new(0));
                let signal_worker = signal.clone();
                let cancel_worker = cancel.clone();
                let done_worker = done.clone();
                let exited = Arc::new(AtomicBool::new(false));
                let writer = writer(
                    input,
                    input_rx,
                    cancel.clone(),
                    exited.clone(),
                    fault.clone(),
                );
                let output = reader(
                    stdout,
                    160,
                    req,
                    tx.clone(),
                    cancel.clone(),
                    exited.clone(),
                    fault.clone(),
                );
                let errors = reader(
                    stderr,
                    161,
                    req,
                    tx.clone(),
                    cancel.clone(),
                    exited.clone(),
                    fault.clone(),
                );
                let tx = tx.clone();
                let timeout = p.timeout;
                #[cfg(test)]
                let publication_pause = self.exit_publication_pause.take();
                let monitor = std::thread::spawn(move || {
                    let deadline = Instant::now() + timeout;
                    let mut status = 0;
                    let code = loop {
                        let failure = fault.load(Ordering::SeqCst);
                        if cancel_worker.load(Ordering::SeqCst)
                            || Instant::now() >= deadline
                            || failure != 0
                        {
                            status = if failure != 0 { i32::from(failure) } else { 3 };
                            let _ = child.kill();
                            let _ = child.wait();
                            break -1;
                        }
                        if signal_worker.swap(false, Ordering::SeqCst) {
                            #[cfg(unix)]
                            unsafe {
                                libc::kill(child.id() as libc::pid_t, libc::SIGTERM);
                            }
                            #[cfg(not(unix))]
                            {
                                let _ = child.kill();
                            }
                        }
                        match child.try_wait() {
                            Ok(Some(s)) => break s.code().unwrap_or(-1),
                            Ok(None) => std::thread::sleep(Duration::from_millis(10)),
                            Err(_) => {
                                status = 3;
                                let _ = child.kill();
                                let _ = child.wait();
                                break -1;
                            }
                        }
                    };
                    exited.store(true, Ordering::SeqCst);
                    let _ = writer.join();
                    let _ = output.join();
                    let _ = errors.join();
                    let failure = fault.load(Ordering::SeqCst);
                    if failure != 0 {
                        status = i32::from(failure);
                    }
                    let mut event = Event::result(req, status);
                    event.kind = 162;
                    event.x = code;
                    while !cancel_worker.load(Ordering::SeqCst) {
                        let mut completed = done_worker.lock().unwrap();
                        match tx.try_send(event.clone()) {
                            Ok(()) => {
                                *completed = true;
                                break;
                            }
                            Err(mpsc::TrySendError::Full(_)) => {
                                drop(completed);
                                std::thread::sleep(Duration::from_millis(1))
                            }
                            Err(_) => break,
                        }
                    }
                    #[cfg(test)]
                    if let Some(rx) = publication_pause {
                        let _ = rx.recv_timeout(Duration::from_millis(200));
                    }
                });
                self.running.insert(
                    req,
                    Running {
                        cancel,
                        done,
                        signal,
                        stdin: Some(input_tx),
                        monitor: Some(monitor),
                    },
                );
                Ok(None)
            }
            1101 => {
                if data.len() > 65536 {
                    return Err(4);
                }
                let p = self.running.get(&key).ok_or(2)?;
                p.stdin.as_ref().ok_or(2)?.try_send(data).map_err(|_| 4)?;
                Ok(Some(Event::result(req, 0)))
            }
            1102 => {
                let p = self.running.get_mut(&req).ok_or(2)?;
                p.stdin.take();
                Ok(None)
            }
            1103 => {
                let p = self.running.get(&req).ok_or(2)?;
                p.signal.store(true, Ordering::SeqCst);
                Ok(None)
            }
            _ => Err(1),
        }
    }
}
#[cfg(unix)]
trait Pipe: std::os::fd::AsRawFd {}
#[cfg(unix)]
impl<T: std::os::fd::AsRawFd> Pipe for T {}
#[cfg(not(unix))]
trait Pipe {}
#[cfg(not(unix))]
impl<T> Pipe for T {}
#[cfg(unix)]
fn nonblocking(stream: &impl Pipe) -> bool {
    // The descriptor remains owned by the stream throughout this call.
    unsafe {
        let fd = stream.as_raw_fd();
        let flags = libc::fcntl(fd, libc::F_GETFL);
        flags >= 0 && libc::fcntl(fd, libc::F_SETFL, flags | libc::O_NONBLOCK) >= 0
    }
}
#[cfg(not(unix))]
fn nonblocking(_: &impl Pipe) -> bool {
    false
}

fn writer<W: Write + Pipe + Send + 'static>(
    mut input: W,
    rx: mpsc::Receiver<Vec<u8>>,
    cancel: Arc<AtomicBool>,
    exited: Arc<AtomicBool>,
    fault: Arc<AtomicU8>,
) -> std::thread::JoinHandle<()> {
    std::thread::spawn(move || {
        if !nonblocking(&input) {
            fault.store(3, Ordering::SeqCst);
            return;
        }
        while !cancel.load(Ordering::SeqCst) && !exited.load(Ordering::SeqCst) {
            let bytes = match rx.recv_timeout(Duration::from_millis(10)) {
                Ok(bytes) => bytes,
                Err(mpsc::RecvTimeoutError::Timeout) => continue,
                Err(_) => return,
            };
            let mut remaining = bytes.as_slice();
            while !remaining.is_empty() {
                if cancel.load(Ordering::SeqCst) || exited.load(Ordering::SeqCst) {
                    return;
                }
                match input.write(remaining) {
                    Ok(0) => return,
                    Ok(n) => remaining = &remaining[n..],
                    Err(e) if e.kind() == std::io::ErrorKind::WouldBlock => {
                        std::thread::sleep(Duration::from_millis(1))
                    }
                    Err(_) => return,
                }
            }
        }
    })
}
fn reader<R: Read + Send + Pipe + 'static>(
    mut stream: R,
    kind: i32,
    id: i32,
    tx: SyncSender<Event>,
    cancel: Arc<AtomicBool>,
    exited: Arc<AtomicBool>,
    fault: Arc<AtomicU8>,
) -> std::thread::JoinHandle<()> {
    std::thread::spawn(move || {
        if !nonblocking(&stream) {
            fault.store(3, Ordering::SeqCst);
            return;
        }
        let mut buf = [0; 8192];
        let mut total = 0;
        loop {
            match stream.read(&mut buf) {
                Ok(0) => break,
                Err(e) if e.kind() == std::io::ErrorKind::WouldBlock => {
                    if exited.load(Ordering::SeqCst) || cancel.load(Ordering::SeqCst) {
                        break;
                    }
                    std::thread::sleep(Duration::from_millis(1));
                }
                Err(_) => break,
                Ok(n) => {
                    total += n;
                    if total > LIMIT {
                        fault.store(4, Ordering::SeqCst);
                        break;
                    }
                    let mut ev = Event::result(id, 0);
                    ev.kind = kind;
                    ev.binary = true;
                    ev.data = buf[..n].to_vec();
                    loop {
                        if cancel.load(Ordering::SeqCst) {
                            return;
                        }
                        match tx.try_send(ev.clone()) {
                            Ok(()) => break,
                            Err(mpsc::TrySendError::Full(_)) => {
                                std::thread::sleep(Duration::from_millis(1))
                            }
                            Err(_) => return,
                        }
                    }
                }
            }
        }
    })
}

#[cfg(all(test, unix))]
mod tests {
    use super::*;
    use serde_json::json;
    #[test]
    fn invalid_timeout_and_writable_overlap_are_rejected() {
        for timeout in [json!(null), json!("30000"), json!(-1), json!(1.5)] {
            let policy =
                json!({"commands":{"1":{"path":"/bin/cat","args":[],"timeoutMs":timeout}}});
            assert!(Processes::new(&policy).is_err());
        }
        let parent = std::fs::canonicalize("/bin/cat")
            .unwrap()
            .parent()
            .unwrap()
            .to_owned();
        let policy = json!({"commands":{"1":{"path":"/bin/cat","args":[]}},
            "dirs":{"1":{"path":parent,"write":true}}});
        assert!(Processes::new(&policy).is_err());
    }

    #[test]
    fn configured_argv0_and_working_directory_are_preserved() {
        let mut p=Processes::new(&json!({"commands":{"1":{"path":"/bin/sh","args":["-c","printf %s \"$0\""],"cwd":"/"}}})).unwrap();
        let (tx, rx) = mpsc::sync_channel(32);
        p.dispatch(1100, [1, 1, 0, 0, 0, 0], vec![], false, &tx)
            .unwrap();
        let mut data = Vec::new();
        loop {
            let event = rx.recv_timeout(Duration::from_secs(3)).unwrap();
            if event.kind == 160 {
                data.extend(event.data);
            }
            if event.kind == 162 {
                assert_eq!(event.status, 0);
                break;
            }
        }
        assert_eq!(data, b"/bin/sh");
        let mut cwd =
            Processes::new(&json!({"commands":{"1":{"path":"/bin/pwd","args":[],"cwd":"/"}}}))
                .unwrap();
        cwd.dispatch(1100, [2, 1, 0, 0, 0, 0], vec![], false, &tx)
            .unwrap();
        let mut data = Vec::new();
        loop {
            let event = rx.recv_timeout(Duration::from_secs(3)).unwrap();
            if event.kind == 160 {
                data.extend(event.data);
            }
            if event.kind == 162 {
                assert_eq!(event.status, 0);
                break;
            }
        }
        assert_eq!(data, b"/\n");
    }

    #[test]
    fn exit_notification_allows_immediate_id_reuse() {
        let mut p = Processes::new(
            &json!({"commands":{"1":{"path":"/bin/sh","args":["-c","exit 0"],"timeoutMs":2000}}}),
        )
        .unwrap();
        let (tx, rx) = mpsc::sync_channel(32);
        let (release, pause) = mpsc::channel();
        p.exit_publication_pause = Some(pause);
        p.dispatch(1100, [987654, 1, 0, 0, 0, 0], vec![], false, &tx)
            .unwrap();
        loop {
            if rx.recv_timeout(Duration::from_secs(3)).unwrap().kind == 162 {
                break;
            }
        }
        let result = p.dispatch(1100, [987654, 1, 0, 0, 0, 0], vec![], false, &tx);
        let _ = release.send(());
        assert!(result.is_ok(), "exit must release the process ID");
    }
    #[test]
    fn fixed_command_io_and_shutdown() {
        let mut p = Processes::new(
            &json!({"commands":{"1":{"path":"/bin/cat","args":[],"timeoutMs":2000}}}),
        )
        .unwrap();
        let (tx, rx) = mpsc::sync_channel(32);
        assert_eq!(
            p.dispatch(1100, [1, 2, 0, 0, 0, 0], vec![], false, &tx)
                .unwrap_err(),
            1
        );
        p.dispatch(1100, [1, 1, 0, 0, 0, 0], vec![], false, &tx)
            .unwrap();
        p.dispatch(1101, [2, 1, 0, 0, 0, 0], b"hello".to_vec(), true, &tx)
            .unwrap();
        p.dispatch(1102, [1, 0, 0, 0, 0, 0], vec![], false, &tx)
            .unwrap();
        let mut data = Vec::new();
        loop {
            let ev = rx.recv_timeout(Duration::from_secs(3)).unwrap();
            if ev.kind == 160 {
                data.extend(ev.data);
            }
            if ev.kind == 162 {
                assert_eq!(ev.x, 0);
                break;
            }
        }
        assert_eq!(data, b"hello");
    }
    #[test]
    fn drop_reaps_running_child() {
        let mut p = Processes::new(
            &json!({"commands":{"1":{"path":"/bin/cat","args":[],"timeoutMs":30000}}}),
        )
        .unwrap();
        let (tx, _rx) = mpsc::sync_channel(32);
        p.dispatch(1100, [1, 1, 0, 0, 0, 0], vec![], false, &tx)
            .unwrap();
        let now = Instant::now();
        drop(p);
        assert!(now.elapsed() < Duration::from_secs(2));
    }
    #[test]
    fn blocked_stdio_is_cancelled_and_joined() {
        let mut p = Processes::new(
            &json!({"commands":{"1":{"path":"/bin/cat","args":[],"timeoutMs":30000}}}),
        )
        .unwrap();
        let (tx, _rx) = mpsc::sync_channel(1);
        p.dispatch(1100, [1, 1, 0, 0, 0, 0], vec![], false, &tx)
            .unwrap();
        for n in 2..10 {
            let _ = p.dispatch(1101, [n, 1, 0, 0, 0, 0], vec![42; 65536], true, &tx);
        }
        let now = Instant::now();
        drop(p);
        assert!(now.elapsed() < Duration::from_secs(2));
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn output_limit_reports_failure() {
        let mut p=Processes::new(&json!({"commands":{"1":{"path":"/usr/bin/head","args":["-c","1100000","/dev/zero"],"timeoutMs":5000}}})).unwrap();
        let (tx, rx) = mpsc::sync_channel(32);
        p.dispatch(1100, [1, 1, 0, 0, 0, 0], vec![], false, &tx)
            .unwrap();
        let mut bytes = 0;
        loop {
            let event = rx.recv_timeout(Duration::from_secs(6)).unwrap();
            if event.kind == 160 {
                bytes += event.data.len();
            }
            if event.kind == 162 {
                assert_eq!(event.status, 4);
                assert!(bytes <= LIMIT);
                break;
            }
        }
    }
}
