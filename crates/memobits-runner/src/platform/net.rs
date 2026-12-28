//! Explicit-endpoint native networking with cancellable async HTTP tasks.
mod sockets;
use super::Event;
use serde_json::Value;
use std::{
    collections::{HashMap, VecDeque},
    sync::{
        mpsc::{SyncSender, TrySendError},
        Arc, Mutex,
    },
    time::{Duration, Instant},
};
struct Stream {
    response: reqwest::Response,
    rest: VecDeque<u8>,
    total: usize,
    eof: bool,
}
struct Task {
    handle: tokio::task::JoinHandle<()>,
    stream: Option<i32>,
    completed: Arc<Mutex<bool>>,
}
pub(super) struct Network {
    sockets: sockets::Sockets,
    policy: Value,
    runtime: Option<tokio::runtime::Runtime>,
    tasks: HashMap<i32, Task>,
    streams: Arc<Mutex<HashMap<i32, Stream>>>,
    starts: Vec<Instant>,
}
async fn emit(tx: SyncSender<Event>, mut event: Event, completed: Arc<Mutex<bool>>) {
    loop {
        {
            let mut done = completed.lock().unwrap();
            match tx.try_send(event) {
                Ok(()) | Err(TrySendError::Disconnected(_)) => {
                    *done = true;
                    return;
                }
                Err(TrySendError::Full(e)) => event = e,
            }
        }
        tokio::time::sleep(Duration::from_millis(2)).await;
    }
}
impl Network {
    pub(super) fn new(policy: &Value) -> Result<Self, String> {
        let runtime = if policy["grants"]
            .as_array()
            .is_some_and(|grants| grants.iter().any(|g| g == "network"))
        {
            Some(
                tokio::runtime::Builder::new_multi_thread()
                    .worker_threads(1)
                    .enable_all()
                    .build()
                    .map_err(|e| e.to_string())?,
            )
        } else {
            None
        };
        Ok(Self {
            sockets: sockets::Sockets::new(policy),
            policy: policy.clone(),
            runtime,
            tasks: HashMap::new(),
            streams: Default::default(),
            starts: Vec::new(),
        })
    }
    pub(super) fn delivered(&mut self, event: &Event) {
        self.sockets.delivered(event);
    }
    pub(super) fn poll(&mut self) -> Vec<Event> {
        self.tasks
            .retain(|_, task| !task.handle.is_finished() && !*task.completed.lock().unwrap());
        self.sockets.poll()
    }
    fn endpoint(&self, id: i32, method: &str) -> Result<reqwest::Url, i32> {
        let key = id.to_string();
        let allowed = self.policy["httpMethods"][&key]
            .as_array()
            .map_or(method == "GET", |a| a.iter().any(|v| v == method));
        if !allowed {
            return Err(1);
        }
        let url = reqwest::Url::parse(self.policy["endpoints"][&key].as_str().ok_or(1)?)
            .map_err(|_| 2)?;
        let loopback = matches!(url.host_str(), Some("localhost" | "127.0.0.1" | "[::1]"));
        if !url.username().is_empty()
            || url.password().is_some()
            || url.fragment().is_some()
            || !(url.scheme() == "https" || (loopback && url.scheme() == "http"))
        {
            return Err(1);
        }
        let origin = url.origin().ascii_serialization();
        if !self.policy["origins"]
            .as_array()
            .is_some_and(|a| a.iter().any(|v| v == &origin))
        {
            return Err(1);
        }
        Ok(url)
    }
    pub(super) fn dispatch(
        &mut self,
        op: i32,
        args: [i32; 6],
        data: Vec<u8>,
        binary: bool,
        tx: &SyncSender<Event>,
    ) -> Result<Option<Event>, i32> {
        if !matches!(op, 100 | 120..=122 | 124 | 1290) {
            return self.sockets.dispatch(op, args, data, binary);
        }
        if !self.policy["grants"]
            .as_array()
            .is_some_and(|a| a.iter().any(|v| v == "network"))
        {
            return Err(1);
        }
        if matches!(op, 120..=122 | 124)
            && !self.policy["grants"]
                .as_array()
                .is_some_and(|a| a.iter().any(|v| v == "streams"))
        {
            return Err(1);
        }
        let [id, a, b, c, d, _] = args;
        if id <= 0 {
            return Err(2);
        }
        self.tasks
            .retain(|_, task| !task.handle.is_finished() && !*task.completed.lock().unwrap());
        if op == 122 || op == 1290 {
            let target = if op == 122 { id } else { a };
            let ids: Vec<i32> = self
                .tasks
                .iter()
                .filter(|(id, task)| {
                    if op == 122 {
                        task.stream == Some(target)
                    } else {
                        **id == target || task.stream == Some(target)
                    }
                })
                .map(|(id, _)| *id)
                .collect();
            let mut found = !ids.is_empty();
            let mut handles = Vec::new();
            for id in ids {
                let task = self.tasks.remove(&id).unwrap();
                task.handle.abort();
                handles.push(task.handle);
            }
            // Join cancellation before releasing the stream identity. No old task
            // can publish a response into a reused handle after this barrier.
            self.runtime.as_ref().ok_or(3)?.block_on(async {
                for handle in handles {
                    let _ = handle.await;
                }
            });
            if self
                .streams
                .lock()
                .map_err(|_| 3)?
                .remove(&target)
                .is_some()
            {
                found = true;
            }
            if !found {
                return Err(2);
            }
            if op == 122 {
                return Ok(None);
            }
            return Ok(Some(Event {
                kind: 2,
                id,
                status: 0,
                x: 0,
                y: 0,
                data: Vec::new(),
                binary: false,
            }));
        }
        if self.tasks.contains_key(&id) {
            return Err(2);
        }
        if self.tasks.len() >= 16 {
            return Err(4);
        }
        if data.len() > 1048576 {
            return Err(4);
        }
        let timeout = match op {
            100 => c,
            120 => b,
            _ => 10000,
        };
        if !(1..=30000).contains(&timeout) {
            return Err(2);
        }
        let completed = Arc::new(Mutex::new(false));
        let complete = completed.clone();
        let streams = self.streams.clone();
        let tx = tx.clone();
        if op == 121 {
            if !(1..=65536).contains(&b) {
                return Err(2);
            }
            let mut stream = streams.lock().map_err(|_| 3)?.remove(&a).ok_or(2)?;
            let handle = self.runtime.as_ref().ok_or(3)?.spawn(async move {
                let result = tokio::time::timeout(Duration::from_millis(timeout as u64), async {
                    while stream.rest.is_empty() && !stream.eof {
                        match stream.response.chunk().await.map_err(|_| 3)? {
                            Some(chunk) => {
                                stream.total += chunk.len();
                                if chunk.len() > 1048576 || stream.total > 64 * 1048576 {
                                    return Err(4);
                                }
                                stream.rest.extend(chunk);
                            }
                            None => stream.eof = true,
                        }
                    }
                    let n = stream.rest.len().min(b as usize);
                    let data: Vec<u8> = stream.rest.drain(..n).collect();
                    let eof = stream.eof && stream.rest.is_empty();
                    Ok::<_, i32>((data, eof))
                })
                .await
                .unwrap_or(Err(3));
                let (status, data, x) = match result {
                    Ok((data, eof)) => {
                        if let Ok(mut streams) = streams.lock() {
                            streams.insert(a, stream);
                        }
                        (0, data, i32::from(eof))
                    }
                    Err(s) => (s, Vec::new(), 0),
                };
                emit(
                    tx,
                    Event {
                        kind: 2,
                        id,
                        status,
                        x,
                        y: 0,
                        data,
                        binary: true,
                    },
                    complete,
                )
                .await;
            });
            self.tasks.insert(
                id,
                Task {
                    handle,
                    stream: Some(a),
                    completed,
                },
            );
            return Ok(None);
        }
        let method = if op == 100 {
            *["GET", "POST", "PUT", "PATCH", "DELETE"]
                .get(a as usize)
                .ok_or(2)?
        } else if op == 124 {
            "POST"
        } else {
            "GET"
        };
        if op == 100 && (!(0..=1).contains(&d) || (method == "GET" && !data.is_empty())) {
            return Err(2);
        }
        if op == 124 && (b < 0 || data.is_empty() || data.len() > 65536 || !binary) {
            return Err(2);
        }
        let endpoint = if op == 100 { b } else { a };
        let url = self.endpoint(endpoint, method)?;
        if op == 120 {
            let streams = streams.lock().map_err(|_| 3)?;
            if streams.contains_key(&id) || self.tasks.values().any(|task| task.stream == Some(id))
            {
                return Err(2);
            }
            if streams.len() + self.tasks.values().filter(|t| t.stream.is_some()).count() >= 16 {
                return Err(4);
            }
        }
        self.starts
            .retain(|t| t.elapsed() < Duration::from_secs(10));
        if self.starts.len() >= 32 {
            return Err(4);
        }
        self.starts.push(Instant::now());
        let mut builder = reqwest::Client::builder()
            .redirect(reqwest::redirect::Policy::none())
            .no_proxy();
        if let Some(roots) = self.policy["tlsRoots"].as_array() {
            if roots.len() > 4 {
                return Err(4);
            }
            for root in roots {
                let pem = root.as_str().ok_or(2)?;
                if pem.len() > 65536 {
                    return Err(4);
                }
                builder = builder.add_root_certificate(
                    reqwest::Certificate::from_pem(pem.as_bytes()).map_err(|_| 2)?,
                );
            }
        }
        let client = builder.build().map_err(|_| 3)?;
        let mut request = client
            .request(
                reqwest::Method::from_bytes(method.as_bytes()).map_err(|_| 2)?,
                url,
            )
            .body(data);
        if let Some(headers) = self.policy["httpHeaders"][endpoint.to_string()].as_object() {
            for (name, value) in headers {
                if matches!(
                    name.to_ascii_lowercase().as_str(),
                    "host" | "content-length" | "transfer-encoding" | "connection" | "origin"
                ) {
                    return Err(1);
                }
                let name =
                    reqwest::header::HeaderName::from_bytes(name.as_bytes()).map_err(|_| 2)?;
                let value = reqwest::header::HeaderValue::from_str(value.as_str().ok_or(2)?)
                    .map_err(|_| 2)?;
                request = request.header(name, value);
            }
        }
        if op == 124 {
            request = request
                .header("Content-Type", "application/octet-stream")
                .header("X-Memobits-Chunk", b);
        }
        let handle = self.runtime.as_ref().ok_or(3)?.spawn(async move {
            let result = tokio::time::timeout(Duration::from_millis(timeout as u64), async {
                let mut response = request.send().await.map_err(|_| 3)?;
                if !response.status().is_success() {
                    return Err(3);
                }
                if op == 120 {
                    streams.lock().map_err(|_| 3)?.insert(
                        id,
                        Stream {
                            response,
                            rest: VecDeque::new(),
                            total: 0,
                            eof: false,
                        },
                    );
                    return Ok((Vec::new(), id));
                }
                if op == 124 {
                    return Ok((Vec::new(), 0));
                }
                let mut bytes = Vec::new();
                while let Some(chunk) = response.chunk().await.map_err(|_| 3)? {
                    if bytes.len() + chunk.len() > 1048576 {
                        return Err(4);
                    }
                    bytes.extend_from_slice(&chunk);
                }
                if d == 0 && std::str::from_utf8(&bytes).is_err() {
                    return Err(3);
                }
                Ok((bytes, 0))
            })
            .await
            .unwrap_or(Err(3));
            let (status, data, x) = match result {
                Ok((data, x)) => (0, data, x),
                Err(s) => (s, Vec::new(), 0),
            };
            emit(
                tx,
                Event {
                    kind: 2,
                    id,
                    status,
                    x,
                    y: 0,
                    data,
                    binary: op == 100 && d == 1,
                },
                complete,
            )
            .await;
        });
        self.tasks.insert(
            id,
            Task {
                handle,
                stream: if op == 120 { Some(id) } else { None },
                completed,
            },
        );
        Ok(None)
    }
}
impl Drop for Network {
    fn drop(&mut self) {
        for task in self.tasks.values() {
            task.handle.abort();
        }
        if let Some(runtime) = self.runtime.take() {
            runtime.shutdown_timeout(Duration::from_millis(200));
        }
        if let Ok(mut streams) = self.streams.lock() {
            streams.clear();
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::{
        io::{Read, Write},
        net::TcpListener,
    };
    fn accept_bounded(listener: &TcpListener) -> std::net::TcpStream {
        listener.set_nonblocking(true).unwrap();
        let deadline = Instant::now() + Duration::from_secs(4);
        let socket = loop {
            match listener.accept() {
                Ok((socket, _)) => break socket,
                Err(e)
                    if e.kind() == std::io::ErrorKind::WouldBlock && Instant::now() < deadline =>
                {
                    std::thread::sleep(Duration::from_millis(2))
                }
                Err(e) => panic!("request never reached listener: {e}"),
            }
        };
        socket.set_nonblocking(false).unwrap();
        socket
            .set_read_timeout(Some(Duration::from_secs(3)))
            .unwrap();
        socket
            .set_write_timeout(Some(Duration::from_secs(3)))
            .unwrap();
        socket
    }

    fn server(body: &'static [u8]) -> (String, std::thread::JoinHandle<()>) {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let url = format!("http://{}", listener.local_addr().unwrap());
        let worker = std::thread::spawn(move || {
            let mut stream = accept_bounded(&listener);
            let mut buf = [0; 4096];
            let _ = stream.read(&mut buf).unwrap();
            write!(
                stream,
                "HTTP/1.1 200 OK\r\nContent-Length: {}\r\nConnection: close\r\n\r\n",
                body.len()
            )
            .unwrap();
            stream.write_all(body).unwrap();
        });
        (url, worker)
    }
    fn policy(url: &str) -> Value {
        serde_json::json!({"grants":["network","streams"],"origins":[url],"endpoints":{"1":format!("{url}/test")}})
    }
    #[test]
    fn http_text_and_exact_origin_denial() {
        let (url, worker) = server(b"hello");
        let mut n = Network::new(&policy(&url)).unwrap();
        let (tx, rx) = std::sync::mpsc::sync_channel(4);
        assert!(n
            .dispatch(100, [1, 0, 1, 1000, 0, 0], Vec::new(), false, &tx)
            .unwrap()
            .is_none());
        let event = rx.recv_timeout(Duration::from_secs(3)).unwrap();
        assert_eq!(event.status, 0);
        assert_eq!(event.data, b"hello");
        worker.join().unwrap();
        let mut p = policy(&url);
        p["origins"] = serde_json::json!([]);
        let mut denied = Network::new(&p).unwrap();
        assert_eq!(
            denied
                .dispatch(100, [1, 0, 1, 1000, 0, 0], Vec::new(), false, &tx)
                .err(),
            Some(1)
        );
    }
    #[test]
    fn streaming_reads_close_and_cleanup() {
        let (url, worker) = server(b"abcdef");
        let mut n = Network::new(&policy(&url)).unwrap();
        let (tx, rx) = std::sync::mpsc::sync_channel(4);
        n.dispatch(120, [1, 1, 1000, 0, 0, 0], Vec::new(), false, &tx)
            .unwrap();
        let opened = rx.recv_timeout(Duration::from_secs(3)).unwrap();
        assert_eq!(opened.status, 0);
        assert_eq!(opened.x, 1);
        assert_eq!((opened.kind, opened.id, opened.binary), (2, 1, false));
        let mut payload = Vec::new();
        for id in 2..=8 {
            n.dispatch(121, [id, 1, 3, 0, 0, 0], Vec::new(), false, &tx)
                .unwrap();
            let pull = rx.recv_timeout(Duration::from_secs(3)).unwrap();
            assert_eq!(
                (pull.kind, pull.id, pull.status, pull.binary),
                (2, id, 0, true)
            );
            if pull.x == 1 {
                assert!(pull.data.is_empty());
                break;
            }
            assert_eq!(pull.x, 0);
            assert!((1..=3).contains(&pull.data.len()));
            payload.extend(pull.data);
            assert!(id < 8, "missing EOF");
        }
        assert_eq!(payload, b"abcdef");
        assert!(n
            .dispatch(122, [1, 0, 0, 0, 0, 0], Vec::new(), false, &tx)
            .unwrap()
            .is_none());
        assert!(n.streams.lock().unwrap().is_empty());
        worker.join().unwrap();
    }
    #[test]
    fn stalled_binary_http_request_has_one_empty_failure_completion() {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let url = format!("http://{}", listener.local_addr().unwrap());
        let mut n = Network::new(&policy(&url)).unwrap();
        let (tx, rx) = std::sync::mpsc::sync_channel(1);
        n.dispatch(100, [17, 0, 1, 50, 1, 0], vec![], false, &tx)
            .unwrap();
        drop(tx);
        let event = rx.recv_timeout(Duration::from_secs(3)).unwrap();
        assert_eq!(
            (event.kind, event.id, event.status, event.binary),
            (2, 17, 3, true)
        );
        assert!(event.data.is_empty());
        assert_eq!(
            rx.recv_timeout(Duration::from_secs(2)).unwrap_err(),
            std::sync::mpsc::RecvTimeoutError::Disconnected
        );
    }

    #[test]
    fn cancel_and_drop_abort_slow_request() {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let url = format!("http://{}", listener.local_addr().unwrap());
        let mut n = Network::new(&policy(&url)).unwrap();
        let (tx, _rx) = std::sync::mpsc::sync_channel(1);
        n.dispatch(100, [1, 0, 1, 30000, 0, 0], Vec::new(), false, &tx)
            .unwrap();
        n.dispatch(1290, [2, 1, 0, 0, 0, 0], Vec::new(), false, &tx)
            .unwrap();
        assert!(n.tasks.is_empty());
        let start = Instant::now();
        drop(n);
        assert!(start.elapsed() < Duration::from_secs(1));
    }
    #[test]
    fn accepted_request_cancellation_and_shutdown_leave_no_sender_or_late_reply() {
        use std::sync::mpsc::{sync_channel, RecvTimeoutError};
        for cancel in [true, false] {
            let listener = TcpListener::bind("127.0.0.1:0").unwrap();
            let url = format!("http://{}", listener.local_addr().unwrap());
            let mut n = Network::new(&policy(&url)).unwrap();
            let streams = n.streams.clone();
            let (tx, rx) = sync_channel(1);
            n.dispatch(100, [7, 0, 1, 30000, 1, 0], vec![], false, &tx)
                .unwrap();
            // Wait for a real request, but withhold the response until teardown.
            let mut socket = accept_bounded(&listener);
            let mut request = [0; 4];
            socket.read_exact(&mut request).unwrap();
            assert_eq!(&request, b"GET ");
            if cancel {
                let event = n
                    .dispatch(1290, [8, 7, 0, 0, 0, 0], vec![], false, &tx)
                    .unwrap()
                    .unwrap();
                assert_eq!((event.kind, event.id, event.status), (2, 8, 0));
                assert!(event.data.is_empty() && !event.binary);
                assert!(n.tasks.is_empty());
                assert_eq!(
                    n.dispatch(1290, [9, 7, 0, 0, 0, 0], vec![], false, &tx)
                        .unwrap_err(),
                    2
                );
            }
            drop(tx);
            if cancel {
                // No remaining producer, even with the network runtime still alive.
                assert_eq!(
                    rx.recv_timeout(Duration::from_secs(2)).unwrap_err(),
                    RecvTimeoutError::Disconnected
                );
            }
            drop(n);
            let _ = socket.write_all(b"HTTP/1.1 200 OK\r\nContent-Length: 4\r\n\r\nlate");
            assert_eq!(
                rx.recv_timeout(Duration::from_secs(2)).unwrap_err(),
                RecvTimeoutError::Disconnected
            );
            assert!(streams.lock().unwrap().is_empty());
        }
    }

    #[test]
    fn closing_a_stream_while_delivery_is_backpressured_joins_the_sender() {
        let (url, worker) = server(b"body");
        let mut n = Network::new(&policy(&url)).unwrap();
        let (tx, rx) = std::sync::mpsc::sync_channel(1);
        tx.send(Event::result(99, 0)).unwrap();
        n.dispatch(120, [7, 1, 3000, 0, 0, 0], vec![], false, &tx)
            .unwrap();
        worker.join().unwrap();
        let deadline = Instant::now() + Duration::from_secs(3);
        while !n.streams.lock().unwrap().contains_key(&7) {
            assert!(Instant::now() < deadline, "stream not installed");
            std::thread::sleep(Duration::from_millis(2));
        }
        n.dispatch(122, [7, 0, 0, 0, 0, 0], vec![], false, &tx)
            .unwrap();
        assert!(n.tasks.is_empty());
        assert!(n.streams.lock().unwrap().is_empty());
        drop(tx);
        assert_eq!(rx.try_recv().unwrap().id, 99);
        assert_eq!(
            rx.try_recv().unwrap_err(),
            std::sync::mpsc::TryRecvError::Disconnected
        );
    }

    #[test]
    fn local_tls_requires_explicit_root() {
        #[allow(deprecated)] // Explicit ring provider keeps test crypto consistent with reqwest.
        fn tls_server() -> (String, String, std::thread::JoinHandle<()>) {
            let cert = rcgen::generate_simple_self_signed(vec!["127.0.0.1".into()]).unwrap();
            let pem = cert.cert.pem();
            let key = rustls::pki_types::PrivatePkcs8KeyDer::from(cert.key_pair.serialize_der());
            let config = rustls::ServerConfig::builder_with_provider(Arc::new(
                rustls::crypto::ring::default_provider(),
            ))
            .with_safe_default_protocol_versions()
            .unwrap()
            .with_no_client_auth()
            .with_single_cert(vec![cert.cert.der().clone()], key.into())
            .unwrap();
            let listener = TcpListener::bind("127.0.0.1:0").unwrap();
            let url = format!("https://{}", listener.local_addr().unwrap());
            let worker = std::thread::spawn(move || {
                let (stream, _) = listener.accept().unwrap();
                stream
                    .set_read_timeout(Some(Duration::from_secs(2)))
                    .unwrap();
                let connection = rustls::ServerConnection::new(Arc::new(config)).unwrap();
                let mut tls = rustls::StreamOwned::new(connection, stream);
                let mut buf = [0; 4096];
                if tls.read(&mut buf).is_ok() {
                    let _ = tls.write_all(
                        b"HTTP/1.1 200 OK\r\nContent-Length: 3\r\nConnection: close\r\n\r\ntls",
                    );
                }
            });
            (url, pem, worker)
        }
        for trusted in [false, true] {
            let (url, pem, worker) = tls_server();
            let mut p = policy(&url);
            if trusted {
                p["tlsRoots"] = serde_json::json!([pem]);
            }
            let mut n = Network::new(&p).unwrap();
            let (tx, rx) = std::sync::mpsc::sync_channel(4);
            n.dispatch(100, [1, 0, 1, 2000, 0, 0], Vec::new(), false, &tx)
                .unwrap();
            let event = rx.recv_timeout(Duration::from_secs(3)).unwrap();
            assert_eq!(event.status, if trusted { 0 } else { 3 });
            if trusted {
                assert_eq!(event.data, b"tls");
            }
            worker.join().unwrap();
        }
    }
    #[test]
    fn stream_close_does_not_cancel_ordinary_request() {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let url = format!("http://{}", listener.local_addr().unwrap());
        let (release, wait) = std::sync::mpsc::channel();
        let server = std::thread::spawn(move || {
            use std::io::{Read, Write};
            let (mut stream, _) = listener.accept().unwrap();
            stream
                .set_read_timeout(Some(Duration::from_secs(3)))
                .unwrap();
            let mut buf = [0; 4096];
            let mut used = 0;
            while !buf[..used].ends_with(b"\r\n\r\n") {
                let count = stream.read(&mut buf[used..]).unwrap();
                assert!(count > 0, "incomplete or oversized HTTP request headers");
                used += count;
            }
            wait.recv_timeout(Duration::from_secs(3)).unwrap();
            stream
                .write_all(b"HTTP/1.1 200 OK\r\nContent-Length: 2\r\nConnection: close\r\n\r\nok")
                .unwrap();
        });
        let mut n = Network::new(&policy(&url)).unwrap();
        let (tx, rx) = std::sync::mpsc::sync_channel(4);
        n.dispatch(100, [7, 0, 1, 3000, 0, 0], vec![], false, &tx)
            .unwrap();
        assert_eq!(
            n.dispatch(122, [7, 0, 0, 0, 0, 0], vec![], false, &tx)
                .unwrap_err(),
            2
        );
        release.send(()).unwrap();
        assert_eq!(rx.recv_timeout(Duration::from_secs(4)).unwrap().data, b"ok");
        server.join().unwrap();
    }
    #[test]
    fn pending_stream_close_then_reuse_isolated() {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let url = format!("http://{}", listener.local_addr().unwrap());
        let mut n = Network::new(&policy(&url)).unwrap();
        let (tx, rx) = std::sync::mpsc::sync_channel(4);
        n.dispatch(120, [1, 1, 30000, 0, 0, 0], Vec::new(), false, &tx)
            .unwrap();
        assert!(n
            .dispatch(122, [1, 0, 0, 0, 0, 0], Vec::new(), false, &tx)
            .unwrap()
            .is_none());
        assert!(n.streams.lock().unwrap().is_empty());
        assert!(rx.try_recv().is_err());
        n.dispatch(120, [1, 1, 30000, 0, 0, 0], Vec::new(), false, &tx)
            .unwrap();
        n.dispatch(122, [1, 0, 0, 0, 0, 0], Vec::new(), false, &tx)
            .unwrap();
        assert!(n.streams.lock().unwrap().is_empty());
        assert!(rx.try_recv().is_err());
    }
    #[test]
    fn upload_chunk_uses_endpoint_scoped_headers() {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let url = format!("http://{}", listener.local_addr().unwrap());
        let server = std::thread::spawn(move || {
            let (mut stream, _) = listener.accept().unwrap();
            stream
                .set_read_timeout(Some(Duration::from_secs(2)))
                .unwrap();
            let mut bytes = Vec::new();
            loop {
                let mut buf = [0; 1024];
                let n = stream.read(&mut buf).unwrap();
                assert!(n > 0);
                bytes.extend_from_slice(&buf[..n]);
                if bytes.ends_with(b"chunk") {
                    break;
                }
                assert!(bytes.len() < 8192);
            }
            let request = String::from_utf8(bytes).unwrap().to_ascii_lowercase();
            assert!(request.starts_with("post /test"));
            assert!(request.contains("authorization: bearer test-only"));
            assert!(request.contains("x-memobits-chunk: 7"));
            stream
                .write_all(b"HTTP/1.1 200 OK\r\nContent-Length: 0\r\n\r\n")
                .unwrap();
        });
        let mut p = policy(&url);
        p["httpMethods"] = serde_json::json!({"1":["POST"]});
        p["httpHeaders"] = serde_json::json!({"1":{"Authorization":"Bearer test-only"}});
        let mut n = Network::new(&p).unwrap();
        let (tx, rx) = std::sync::mpsc::sync_channel(2);
        n.dispatch(124, [1, 1, 7, 0, 0, 0], b"chunk".to_vec(), true, &tx)
            .unwrap();
        assert_eq!(rx.recv_timeout(Duration::from_secs(3)).unwrap().status, 0);
        server.join().unwrap();
        p["grants"] = serde_json::json!(["network"]);
        let mut denied = Network::new(&p).unwrap();
        assert_eq!(
            denied
                .dispatch(124, [1, 1, 7, 0, 0, 0], b"chunk".to_vec(), true, &tx)
                .err(),
            Some(1)
        );
    }
}
