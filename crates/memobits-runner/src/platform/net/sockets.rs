//! Trusted native loopback sockets. Each operation has bounded work and memory.
use super::super::Event;
use serde_json::Value;
use std::{
    collections::HashMap,
    io::{Read, Write},
    net::{SocketAddr, TcpListener, TcpStream, UdpSocket},
    time::{Duration, Instant},
};
use tungstenite::handshake::server::{Callback, ErrorResponse, Request, Response};
use tungstenite::{Message, WebSocket};

// WebSocket handshakes are not protected by Fetch CORS. An unconfigured
// listener accepts clients with no Origin header only.
struct OriginCheck(Option<String>);
impl Callback for OriginCheck {
    fn on_request(self, request: &Request, response: Response) -> Result<Response, ErrorResponse> {
        let mut values = request.headers().get_all("origin").iter();
        let matches = match (self.0, values.next()) {
            (Some(expected), Some(actual)) => actual.as_bytes() == expected.as_bytes(),
            (None, None) => true,
            _ => false,
        };
        if matches && values.next().is_none() {
            return Ok(response);
        }
        let mut denied = ErrorResponse::new(None);
        *denied.status_mut() = tungstenite::http::StatusCode::FORBIDDEN;
        Err(denied)
    }
}
const LIMIT: usize = 65536;
const MAX: usize = 32;
enum Resource {
    Tcp(TcpStream),
    Listener(TcpListener, i32, Option<String>),
    Udp(UdpSocket),
    Http(TcpStream, Vec<u8>, Option<String>, Instant),
    Stream(TcpStream, Instant, usize, usize),
    Ws(Box<WebSocket<TcpStream>>),
}
pub(super) struct Sockets {
    policy: Value,
    resources: HashMap<i32, Resource>,
    next: i32,
    clients: std::collections::HashSet<i32>,
    pending_clients: std::collections::HashSet<i32>,
    extended_http: std::collections::HashSet<i32>,
}
fn io_status(e: std::io::Error) -> i32 {
    if matches!(
        e.kind(),
        std::io::ErrorKind::WouldBlock | std::io::ErrorKind::TimedOut
    ) {
        5
    } else {
        3
    }
}
fn ws_status(e: tungstenite::Error) -> i32 {
    match e {
        tungstenite::Error::Io(e) => io_status(e),
        tungstenite::Error::Capacity(_) => 4,
        _ => 3,
    }
}
fn configure(stream: &TcpStream) -> Result<(), i32> {
    stream
        .set_read_timeout(Some(Duration::from_millis(100)))
        .map_err(io_status)?;
    stream
        .set_write_timeout(Some(Duration::from_millis(100)))
        .map_err(io_status)
}
fn write_frame(stream: &mut TcpStream, bytes: &[u8], started: Instant) -> Result<(), i32> {
    let deadline =
        (Instant::now() + Duration::from_millis(100)).min(started + Duration::from_secs(10));
    let mut remaining = bytes;
    while !remaining.is_empty() {
        if Instant::now() >= deadline {
            return Err(5);
        }
        match stream.write(remaining) {
            Ok(0) => return Err(3),
            Ok(n) => remaining = &remaining[n..],
            Err(e) if e.kind() == std::io::ErrorKind::WouldBlock => {
                std::thread::sleep(Duration::from_millis(1));
            }
            Err(e) => return Err(io_status(e)),
        }
    }
    Ok(())
}
impl Sockets {
    pub(super) fn new(policy: &Value) -> Self {
        Self {
            policy: policy.clone(),
            resources: HashMap::new(),
            next: 1,
            clients: Default::default(),
            pending_clients: Default::default(),
            extended_http: Default::default(),
        }
    }
    fn grant(&self, name: &str) -> Result<(), i32> {
        if self.policy["grants"]
            .as_array()
            .is_some_and(|a| a.iter().any(|v| v == name))
        {
            Ok(())
        } else {
            Err(1)
        }
    }
    fn route(&self, id: i32, permission: &str) -> Result<SocketAddr, i32> {
        self.grant("native-network")?;
        let route = &self.policy["nativeNetwork"]["routes"][id.to_string()];
        if !route["operations"]
            .as_array()
            .is_some_and(|a| a.iter().any(|v| v == permission))
        {
            return Err(1);
        }
        let addr: SocketAddr = route["address"].as_str().ok_or(1)?.parse().map_err(|_| 2)?;
        if !addr.ip().is_loopback() {
            return Err(1);
        }
        Ok(addr)
    }
    fn insert(&mut self, resource: Resource) -> Result<i32, i32> {
        if self.resources.len() >= MAX {
            return Err(4);
        }
        // Explicit WebSocket IDs share the resource table but never advance
        // the allocator. Wrap and skip occupied IDs.
        let mut id = self.next;
        while self.resources.contains_key(&id) {
            id = id.checked_add(1).unwrap_or(1);
        }
        self.next = id.checked_add(1).unwrap_or(1);
        self.resources.insert(id, resource);
        Ok(id)
    }
    pub(super) fn delivered(&mut self, event: &Event) {
        if event.kind == 30
            && event.status == 0
            && self.pending_clients.remove(&event.id)
            && matches!(self.resources.get(&event.id), Some(Resource::Ws(_)))
        {
            self.clients.insert(event.id);
        }
    }
    pub(super) fn poll(&mut self) -> Vec<Event> {
        let mut events = Vec::new();
        // Only clients that opted into the extended protocol have a deadline.
        let expired: Vec<_> = self.extended_http.iter().copied().filter(|id| {
            matches!(self.resources.get(id), Some(Resource::Http(_, _, _, started)) if started.elapsed() > Duration::from_secs(10))
        }).collect();
        for id in expired {
            self.resources.remove(&id);
            self.extended_http.remove(&id);
        }
        self.resources.retain(|_, resource| {
            !matches!(resource, Resource::Stream(_, started, _, _) if started.elapsed() >= Duration::from_secs(10))
        });
        let ids: Vec<i32> = self.clients.iter().copied().collect();
        for id in ids {
            let Some(Resource::Ws(socket)) = self.resources.get_mut(&id) else {
                continue;
            };
            let result = socket.read();
            let (kind, status, data, binary) = match result {
                Ok(Message::Text(text)) => (31, 0, text.as_bytes().to_vec(), false),
                Ok(Message::Binary(data)) => (31, 0, data.to_vec(), true),
                Ok(Message::Close(_)) => (32, 0, Vec::new(), false),
                Ok(_) => continue,
                Err(tungstenite::Error::Io(e)) if e.kind() == std::io::ErrorKind::WouldBlock => {
                    continue
                }
                Err(_) => (32, 3, Vec::new(), false),
            };
            if kind == 32 {
                self.resources.remove(&id);
                self.clients.remove(&id);
            }
            events.push(Event {
                kind,
                id,
                status,
                x: 0,
                y: 0,
                data,
                binary,
            });
        }
        events
    }
    pub(super) fn dispatch(
        &mut self,
        op: i32,
        args: [i32; 6],
        data: Vec<u8>,
        binary: bool,
    ) -> Result<Option<Event>, i32> {
        let [id, a, b, _, _, _] = args;
        if id <= 0 {
            return Err(2);
        }
        if data.len() > LIMIT {
            return Err(4);
        }
        let mut event = Event {
            kind: 2,
            id,
            status: 0,
            x: 0,
            y: 0,
            data: Vec::new(),
            binary: false,
        };
        if op >= 1200 {
            self.grant("native-network")?;
        }
        let result: Result<(), i32> = (|| {
            match op {
                1200 => {
                    let addr = self.route(a, "tcp-connect")?;
                    let stream = TcpStream::connect_timeout(&addr, Duration::from_millis(100))
                        .map_err(io_status)?;
                    stream.set_nonblocking(true).map_err(io_status)?;
                    event.x = self.insert(Resource::Tcp(stream))?;
                }
                1201 | 1220 | 1230 => {
                    let permission = match op {
                        1201 => "tcp-listen",
                        1220 => "http-listen",
                        _ => "ws-listen",
                    };
                    let addr = self.route(a, permission)?;
                    let listener = TcpListener::bind(addr).map_err(io_status)?;
                    listener.set_nonblocking(true).map_err(io_status)?;
                    event.y = listener.local_addr().map_err(io_status)?.port() as i32;
                    let field = if op == 1230 { "wsOrigin" } else { "corsOrigin" };
                    let cors = self.policy["nativeNetwork"]["routes"][a.to_string()]
                        .get(field)
                        .map(|v| v.as_str().map(str::to_owned).ok_or(2))
                        .transpose()?;
                    if let Some(origin) = &cors {
                        let url = reqwest::Url::parse(origin).map_err(|_| 2)?;
                        if url.origin().ascii_serialization() != *origin
                            || !matches!(url.scheme(), "http" | "https")
                        {
                            return Err(2);
                        }
                    }
                    event.x = self.insert(Resource::Listener(listener, op, cors))?;
                }
                1202 | 1221 | 1231 => {
                    let expected = match op {
                        1202 => 1201,
                        1221 => 1220,
                        _ => 1230,
                    };
                    let Some(Resource::Listener(listener, kind, cors)) = self.resources.get(&a)
                    else {
                        return Err(2);
                    };
                    if *kind != expected {
                        return Err(2);
                    }
                    let cors = cors.clone();
                    let (stream, peer) = listener.accept().map_err(io_status)?;
                    if !peer.ip().is_loopback() {
                        return Err(1);
                    }
                    let resource = if op == 1231 {
                        configure(&stream)?;
                        let config = tungstenite::protocol::WebSocketConfig::default()
                            .max_write_buffer_size(LIMIT * 2)
                            .write_buffer_size(0)
                            .max_message_size(Some(LIMIT))
                            .max_frame_size(Some(LIMIT));
                        let socket = tungstenite::accept_hdr_with_config(
                            stream,
                            OriginCheck(cors),
                            Some(config),
                        )
                        .map_err(|_| 3)?;
                        socket.get_ref().set_nonblocking(true).map_err(io_status)?;
                        Resource::Ws(Box::new(socket))
                    } else {
                        stream.set_nonblocking(true).map_err(io_status)?;
                        if op == 1221 {
                            Resource::Http(stream, Vec::new(), cors, Instant::now())
                        } else {
                            Resource::Tcp(stream)
                        }
                    };
                    event.x = self.insert(resource)?;
                }
                1203 => {
                    if !(1..=LIMIT as i32).contains(&b) {
                        return Err(2);
                    }
                    let Some(Resource::Tcp(stream)) = self.resources.get_mut(&a) else {
                        return Err(2);
                    };
                    event.data.resize(b as usize, 0);
                    let n = stream.read(&mut event.data).map_err(io_status)?;
                    event.data.truncate(n);
                    event.binary = true;
                    event.x = n as i32;
                    event.y = i32::from(n == 0);
                }
                1204 => {
                    let Some(Resource::Tcp(stream)) = self.resources.get_mut(&a) else {
                        return Err(2);
                    };
                    event.x = stream.write(&data).map_err(io_status)? as i32;
                }
                1205 | 1234 => {
                    if self.pending_clients.contains(&a) {
                        return Err(2);
                    }
                    let resource = self.resources.get(&a).ok_or(2)?;
                    if op == 1234
                        && !matches!(resource, Resource::Ws(_) | Resource::Listener(_, 1230, _))
                    {
                        return Err(2);
                    }
                    if op == 1205
                        && matches!(resource, Resource::Ws(_) | Resource::Listener(_, 1230, _))
                    {
                        return Err(2);
                    }
                    self.resources.remove(&a);
                    self.extended_http.remove(&a);
                    self.clients.remove(&a);
                }
                1210 => {
                    let addr = self.route(a, "udp-bind")?;
                    let socket = UdpSocket::bind(addr).map_err(io_status)?;
                    socket.set_nonblocking(true).map_err(io_status)?;
                    event.y = socket.local_addr().map_err(io_status)?.port() as i32;
                    event.x = self.insert(Resource::Udp(socket))?;
                }
                1211 => {
                    let addr = self.route(b, "udp-send")?;
                    let Some(Resource::Udp(socket)) = self.resources.get(&a) else {
                        return Err(2);
                    };
                    event.x = socket.send_to(&data, addr).map_err(io_status)? as i32;
                }
                1212 => {
                    if !(1..=LIMIT as i32).contains(&b) {
                        return Err(2);
                    }
                    let Some(Resource::Udp(socket)) = self.resources.get(&a) else {
                        return Err(2);
                    };
                    let mut bytes = vec![0; LIMIT + 1];
                    let (n, peer) = socket.recv_from(&mut bytes).map_err(io_status)?;
                    if !peer.ip().is_loopback() {
                        return Err(1);
                    }
                    if n > b as usize {
                        return Err(4);
                    }
                    bytes.truncate(n);
                    event.data = bytes;
                    event.binary = true;
                    event.x = n as i32;
                    event.y = peer.port() as i32;
                }
                1223 | 1224 => {
                    if op == 1224 && matches!(self.resources.get(&a), Some(Resource::Http(..))) {
                        self.extended_http.insert(a);
                    }
                    if op == 1224
                        && matches!(self.resources.get(&a), Some(Resource::Http(_, _, _, started)) if started.elapsed() > Duration::from_secs(10))
                    {
                        return Err(3);
                    }
                    let Some(Resource::Http(stream, buffer, _, _)) = self.resources.get_mut(&a)
                    else {
                        return Err(2);
                    };
                    let mut bytes = [0; 4096];
                    match stream.read(&mut bytes) {
                        Ok(0) => return Err(3),
                        Ok(n) => buffer.extend_from_slice(&bytes[..n]),
                        Err(e) => {
                            if e.kind() != std::io::ErrorKind::WouldBlock {
                                return Err(io_status(e));
                            }
                        }
                    }
                    if buffer.len() > LIMIT {
                        return Err(4);
                    }
                    let mut headers = [httparse::EMPTY_HEADER; 32];
                    let mut request = httparse::Request::new(&mut headers);
                    let length = match request.parse(buffer).map_err(|_| 2)? {
                        httparse::Status::Partial => return Err(5),
                        httparse::Status::Complete(n) => n,
                    };
                    let mut body_len = 0usize;
                    let mut lengths = 0;
                    let mut content_type = None;
                    let mut request_id = None;
                    for h in request.headers.iter() {
                        if h.name.eq_ignore_ascii_case("transfer-encoding") {
                            return Err(2);
                        }
                        if op == 1224
                            && (h.name.eq_ignore_ascii_case("content-type")
                                || h.name.eq_ignore_ascii_case("x-request-id"))
                        {
                            let slot = if h.name.eq_ignore_ascii_case("content-type") {
                                &mut content_type
                            } else {
                                &mut request_id
                            };
                            if slot.is_some() || h.value.len() > 256 {
                                return Err(2);
                            }
                            *slot = Some(std::str::from_utf8(h.value).map_err(|_| 2)?.to_owned());
                        }
                        if h.name.eq_ignore_ascii_case("content-length") {
                            lengths += 1;
                            body_len = std::str::from_utf8(h.value)
                                .map_err(|_| 2)?
                                .parse()
                                .map_err(|_| 2)?;
                        }
                    }
                    if lengths > 1 {
                        return Err(2);
                    }
                    if body_len > LIMIT - length {
                        return Err(4);
                    }
                    if buffer.len() < length + body_len {
                        return Err(5);
                    }
                    let mut envelope = serde_json::json!({"method":request.method,"path":request.path,"body":&buffer[length..length+body_len]});
                    if op == 1224 {
                        envelope["contentType"] = content_type.unwrap_or_default().into();
                        envelope["requestId"] = request_id.unwrap_or_default().into();
                    }
                    event.data = serde_json::to_vec(&envelope).map_err(|_| 3)?;
                    if op == 1224 && event.data.len() > LIMIT {
                        return Err(4);
                    }
                    event.x = a;
                }
                1222 | 1225 => {
                    if !(200..=599).contains(&b) {
                        return Err(2);
                    }
                    let content_type = if op == 1225 {
                        match args[3] {
                            1 => "text/plain; charset=utf-8",
                            2 => "text/html; charset=utf-8",
                            3 => "application/json; charset=utf-8",
                            4 => "text/css; charset=utf-8",
                            5 => "application/octet-stream",
                            6 => "text/event-stream; charset=utf-8",
                            _ => return Err(2),
                        }
                    } else {
                        "application/octet-stream"
                    };
                    if op == 1225 && args[4] < 0 {
                        return Err(2);
                    }
                    if op == 1225
                        && content_type.contains("charset=utf-8")
                        && std::str::from_utf8(&data).is_err()
                    {
                        return Err(2);
                    }
                    if op == 1225 && matches!(b, 204 | 304) && !data.is_empty() {
                        return Err(2);
                    }
                    if !matches!(self.resources.get(&a), Some(Resource::Http(..))) {
                        return Err(2);
                    }
                    let Some(Resource::Http(mut stream, _, cors, _)) = self.resources.remove(&a)
                    else {
                        return Err(2);
                    };
                    self.extended_http.remove(&a);
                    stream.set_nonblocking(false).map_err(io_status)?;
                    configure(&stream)?;
                    let cors = cors
                        .map(|origin| {
                            format!("Access-Control-Allow-Origin: {origin}\r\nVary: Origin\r\n")
                        })
                        .unwrap_or_default();
                    let request_id = if op == 1225 && args[4] > 0 {
                        format!("X-Request-Id: {}\r\n", args[4])
                    } else {
                        String::new()
                    };
                    let header=format!("HTTP/1.1 {b} Response\r\n{cors}{request_id}Content-Length: {}\r\nContent-Type: {content_type}\r\nConnection: close\r\n\r\n",data.len());
                    stream.write_all(header.as_bytes()).map_err(io_status)?;
                    stream.write_all(&data).map_err(io_status)?;
                }
                1226 => {
                    let content_type = match b {
                        5 => "application/octet-stream",
                        6 => "text/event-stream; charset=utf-8",
                        _ => return Err(2),
                    };
                    if self
                        .resources
                        .values()
                        .filter(|r| matches!(r, Resource::Stream(..)))
                        .count()
                        >= 8
                    {
                        return Err(4);
                    }
                    if !matches!(self.resources.get(&a), Some(Resource::Http(..))) {
                        return Err(2);
                    }
                    let Some(Resource::Http(mut stream, _, cors, started)) =
                        self.resources.remove(&a)
                    else {
                        unreachable!()
                    };
                    self.extended_http.remove(&a);
                    if started.elapsed() >= Duration::from_secs(10) {
                        return Err(3);
                    }
                    let cors = cors
                        .map(|origin| {
                            format!("Access-Control-Allow-Origin: {origin}\r\nVary: Origin\r\n")
                        })
                        .unwrap_or_default();
                    let header = format!("HTTP/1.1 200 OK\r\n{cors}Content-Type: {content_type}\r\nTransfer-Encoding: chunked\r\nConnection: close\r\n\r\n");
                    write_frame(&mut stream, header.as_bytes(), started)?;
                    self.resources
                        .insert(a, Resource::Stream(stream, started, 0, 0));
                }
                1227 | 1228 => {
                    if op == 1227 && (data.is_empty() || data.len() > 16384) {
                        return Err(4);
                    }
                    if op == 1228 && !data.is_empty() {
                        return Err(2);
                    }
                    let Some(Resource::Stream(_, _, size, chunks)) = self.resources.get(&a) else {
                        return Err(2);
                    };
                    if op == 1227 && (*size + data.len() > 1048576 || *chunks >= 256) {
                        return Err(4);
                    }
                    let Some(Resource::Stream(mut stream, started, size, chunks)) =
                        self.resources.remove(&a)
                    else {
                        unreachable!()
                    };
                    if started.elapsed() >= Duration::from_secs(10) {
                        return Err(3);
                    }
                    if op == 1228 {
                        write_frame(&mut stream, b"0\r\n\r\n", started)?;
                    } else {
                        let mut frame = format!("{:x}\r\n", data.len()).into_bytes();
                        frame.extend_from_slice(&data);
                        frame.extend_from_slice(b"\r\n");
                        write_frame(&mut stream, &frame, started)?;
                        self.resources.insert(
                            a,
                            Resource::Stream(stream, started, size + data.len(), chunks + 1),
                        );
                    }
                }
                101 => {
                    self.grant("websocket")?;
                    let url = reqwest::Url::parse(
                        self.policy["sockets"][a.to_string()].as_str().ok_or(1)?,
                    )
                    .map_err(|_| 2)?;
                    if url.scheme() != "ws"
                        || !url.username().is_empty()
                        || url.password().is_some()
                        || url.fragment().is_some()
                    {
                        return Err(1);
                    }
                    let ip: std::net::IpAddr = url
                        .host_str()
                        .ok_or(1)?
                        .trim_matches(['[', ']'])
                        .parse()
                        .map_err(|_| 1)?;
                    if !ip.is_loopback() {
                        return Err(1);
                    }
                    let origin = url
                        .origin()
                        .ascii_serialization()
                        .replacen("ws:", "http:", 1);
                    if !self.policy["origins"]
                        .as_array()
                        .is_some_and(|a| a.iter().any(|v| v == &origin))
                    {
                        return Err(1);
                    }
                    if self.resources.contains_key(&id) {
                        return Err(2);
                    }
                    if self.resources.len() >= MAX {
                        return Err(4);
                    }
                    let stream = TcpStream::connect_timeout(
                        &SocketAddr::new(ip, url.port_or_known_default().ok_or(2)?),
                        Duration::from_millis(100),
                    )
                    .map_err(io_status)?;
                    configure(&stream)?;
                    let config = tungstenite::protocol::WebSocketConfig::default()
                        .max_write_buffer_size(LIMIT * 2)
                        .write_buffer_size(0)
                        .max_message_size(Some(LIMIT))
                        .max_frame_size(Some(LIMIT));
                    let (socket, _) =
                        tungstenite::client::client_with_config(url.as_str(), stream, Some(config))
                            .map_err(|_| 3)?;
                    socket.get_ref().set_nonblocking(true).map_err(io_status)?;
                    self.resources.insert(id, Resource::Ws(Box::new(socket)));
                    self.pending_clients.insert(id);

                    event.kind = 30;
                    event.x = id;
                }
                102 | 1233 => {
                    if op == 102 {
                        self.grant("websocket")?;
                    }
                    let handle = if op == 102 { id } else { a };
                    let Some(Resource::Ws(socket)) = self.resources.get_mut(&handle) else {
                        return Err(2);
                    };
                    let message = if binary {
                        Message::Binary(data.into())
                    } else {
                        Message::Text(String::from_utf8(data).map_err(|_| 2)?.into())
                    };
                    match socket.send(message) {
                        Ok(()) => {}
                        Err(tungstenite::Error::Io(e))
                            if e.kind() == std::io::ErrorKind::WouldBlock => {}
                        Err(e) => return Err(ws_status(e)),
                    }
                }
                103 => {
                    self.grant("websocket")?;
                    if !self.clients.contains(&id)
                        || !matches!(self.resources.get(&id), Some(Resource::Ws(_)))
                    {
                        return Err(2);
                    }
                    self.resources.remove(&id);
                    self.clients.remove(&id);
                    event.kind = 32;
                }
                1232 => {
                    // Automatic clients have a single reader. A second reader
                    // could consume their close and leave a stale polling ID.
                    if self.pending_clients.contains(&a) || self.clients.contains(&a) {
                        return Err(2);
                    }
                    let Some(Resource::Ws(socket)) = self.resources.get_mut(&a) else {
                        return Err(2);
                    };
                    let message = socket.read().map_err(ws_status)?;
                    match message {
                        Message::Text(text) => {
                            event.data = text.as_bytes().to_vec();
                        }
                        Message::Binary(bytes) => {
                            event.data = bytes.to_vec();
                            event.binary = true;
                        }
                        Message::Close(_) => {
                            event.kind = 32;
                            self.resources.remove(&a);
                        }
                        _ => return Err(5),
                    }
                    if event.kind != 32 {
                        event.kind = 31;
                    }
                    event.x = a;
                }
                _ => return Err(1),
            }
            Ok(())
        })();
        if let Err(status) = result {
            if op == 1224
                && status != 5
                && matches!(self.resources.get(&a), Some(Resource::Http(..)))
            {
                self.resources.remove(&a);
                self.extended_http.remove(&a);
            }
            event.status = status;
            event.data.clear();
        }
        Ok(Some(event))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    fn policy() -> Value {
        serde_json::json!({"grants":["native-network","websocket"],"nativeNetwork":{"routes":{"1":{"address":"127.0.0.1:0","operations":["tcp-listen","udp-bind","http-listen","ws-listen"],"corsOrigin":"http://127.0.0.1:8080"}}}})
    }
    fn call(s: &mut Sockets, op: i32, a: i32, b: i32, data: &[u8]) -> Event {
        s.dispatch(op, [100, a, b, 0, 0, 0], data.to_vec(), true)
            .unwrap()
            .unwrap()
    }
    fn until(s: &mut Sockets, op: i32, a: i32, b: i32) -> Event {
        let deadline = std::time::Instant::now() + Duration::from_secs(3);
        loop {
            let e = call(s, op, a, b, &[]);
            if e.status != 5 {
                return e;
            }
            assert!(std::time::Instant::now() < deadline);
            std::thread::sleep(Duration::from_millis(5));
        }
    }
    #[test]
    fn tcp_loopback_denial_partial_read_and_close() {
        let mut s = Sockets::new(&policy());
        let listener = call(&mut s, 1201, 1, 0, &[]);
        assert_eq!(listener.status, 0);
        let mut client = TcpStream::connect(("127.0.0.1", listener.y as u16)).unwrap();
        configure(&client).unwrap();
        let stream = until(&mut s, 1202, listener.x, 0);
        assert_eq!(stream.status, 0);
        client.write_all(b"abc").unwrap();
        let read = until(&mut s, 1203, stream.x, 3);
        assert_eq!(read.data, b"abc");
        assert_eq!(call(&mut s, 1234, stream.x, 0, &[]).status, 2);
        assert_eq!(call(&mut s, 1204, stream.x, 0, b"ok").x, 2);
        let mut bytes = [0; 2];
        client.read_exact(&mut bytes).unwrap();
        assert_eq!(&bytes, b"ok");
        assert_eq!(call(&mut s, 1205, stream.x, 0, &[]).status, 0);
        assert_eq!(call(&mut s, 1203, stream.x, 3, &[]).status, 2);
        let mut denied = policy();
        denied["nativeNetwork"]["routes"]["1"]["address"] = "0.0.0.0:0".into();
        assert_eq!(call(&mut Sockets::new(&denied), 1201, 1, 0, &[]).status, 1);
    }
    #[test]
    fn udp_loopback_bound_datagram_and_permission() {
        let peer = UdpSocket::bind("127.0.0.1:0").unwrap();
        peer.set_read_timeout(Some(Duration::from_secs(1))).unwrap();
        let mut p = policy();
        p["nativeNetwork"]["routes"]["2"] = serde_json::json!({"address":peer.local_addr().unwrap().to_string(),"operations":["udp-send"]});
        let mut s = Sockets::new(&p);
        let udp = call(&mut s, 1210, 1, 0, &[]);
        assert_eq!(udp.status, 0);
        assert_eq!(call(&mut s, 1211, udp.x, 2, b"ping").x, 4);
        let mut bytes = [0; 16];
        let (n, from) = peer.recv_from(&mut bytes).unwrap();
        assert_eq!(&bytes[..n], b"ping");
        peer.send_to(b"pong", from).unwrap();
        assert_eq!(until(&mut s, 1212, udp.x, 16).data, b"pong");
        assert_eq!(call(&mut s, 1211, udp.x, 1, b"deny").status, 1);
        assert_eq!(call(&mut s, 1205, udp.x, 0, &[]).status, 0);
    }
    #[test]
    fn http_request_cors_response_and_cleanup() {
        let mut s = Sockets::new(&policy());
        let listener = call(&mut s, 1220, 1, 0, &[]);
        assert_eq!(listener.status, 0);
        let mut client = TcpStream::connect(("127.0.0.1", listener.y as u16)).unwrap();
        configure(&client).unwrap();
        client
            .write_all(b"GET /stock HTTP/1.1\r\nHost: localhost\r\n\r\n")
            .unwrap();
        let request = until(&mut s, 1221, listener.x, 0);
        let read = until(&mut s, 1223, request.x, 0);
        assert_eq!(read.status, 0);
        assert_eq!(read.data, br#"{"body":[],"method":"GET","path":"/stock"}"#);
        assert_eq!(call(&mut s, 1222, request.x, 200, b"42").status, 0);
        let mut response = String::new();
        client.read_to_string(&mut response).unwrap();
        assert!(
            response.contains("Access-Control-Allow-Origin: http://127.0.0.1:8080\r\nVary: Origin")
        );
        assert!(response.ends_with("42"));
        assert_eq!(call(&mut s, 1223, request.x, 0, &[]).status, 2);
    }
    fn extended(
        s: &mut Sockets,
        op: i32,
        handle: i32,
        status: i32,
        kind: i32,
        id: i32,
        body: &[u8],
    ) -> Event {
        s.dispatch(op, [100, handle, status, kind, id, 0], body.to_vec(), true)
            .unwrap()
            .unwrap()
    }
    #[test]
    fn extended_http_round_trip_and_validation() {
        let mut s = Sockets::new(&policy());
        let listener = call(&mut s, 1220, 1, 0, &[]);
        let mut client = TcpStream::connect(("127.0.0.1", listener.y as u16)).unwrap();
        configure(&client).unwrap();
        client.write_all(b"POST /items?q=1 HTTP/1.1\r\nHost: localhost\r\ncOnTeNt-TyPe: application/json\r\nX-Request-ID: 7\r\nContent-Length: 3\r\n\r\nabc").unwrap();
        let request = until(&mut s, 1221, listener.x, 0).x;
        let read = until(&mut s, 1224, request, 0);
        assert_eq!(read.status, 0);
        let envelope: Value = serde_json::from_slice(&read.data).unwrap();
        assert_eq!(
            envelope,
            serde_json::json!({"body":[97,98,99],"contentType":"application/json","method":"POST","path":"/items?q=1","requestId":"7"})
        );
        assert_eq!(
            extended(&mut s, 1225, request, 200, 99, 7, b"bad").status,
            2
        );
        assert_eq!(extended(&mut s, 1225, request, 199, 1, 7, b"bad").status, 2);
        assert_eq!(
            extended(&mut s, 1225, request, 200, 1, -1, b"bad").status,
            2
        );
        assert_eq!(extended(&mut s, 1225, request, 200, 1, 7, &[255]).status, 2);
        assert_eq!(extended(&mut s, 1225, request, 200, 3, 7, b"{}").status, 0);
        let mut response = String::new();
        client.read_to_string(&mut response).unwrap();
        assert!(response.contains("Content-Type: application/json; charset=utf-8\r\n"));
        assert!(response.contains("X-Request-Id: 7\r\n"));
        assert!(response.contains("Access-Control-Allow-Origin: http://127.0.0.1:8080\r\n"));
        assert!(response.ends_with("{}"));
        assert_eq!(extended(&mut s, 1225, request, 200, 1, 0, b"").status, 2);
        assert_eq!(call(&mut s, 1205, listener.x, 0, &[]).status, 0);
        assert!(s.resources.is_empty());
    }
    #[test]
    fn streaming_loopback_limits_and_cleanup() {
        let mut s = Sockets::new(&policy());
        let listener = call(&mut s, 1220, 1, 0, &[]);
        let mut client = TcpStream::connect(("127.0.0.1", listener.y as u16)).unwrap();
        configure(&client).unwrap();
        client
            .write_all(b"GET /events HTTP/1.1\r\nHost: localhost\r\n\r\n")
            .unwrap();
        let request = until(&mut s, 1221, listener.x, 0).x;
        assert_eq!(until(&mut s, 1224, request, 0).status, 0);
        assert_eq!(call(&mut s, 1226, request, 99, &[]).status, 2);
        assert_eq!(call(&mut s, 1226, request, 6, &[]).status, 0);
        assert_eq!(call(&mut s, 1227, request, 0, &[]).status, 4);
        assert_eq!(call(&mut s, 1227, request, 0, &vec![0; 16385]).status, 4);
        assert_eq!(call(&mut s, 1227, request, 0, b"data: hello\n\n").status, 0);
        assert_eq!(call(&mut s, 1228, request, 0, &[]).status, 0);
        let mut response = String::new();
        client.read_to_string(&mut response).unwrap();
        assert!(response.contains("Transfer-Encoding: chunked\r\n"));
        assert!(response.contains("Content-Type: text/event-stream; charset=utf-8\r\n"));
        assert!(response.ends_with("d\r\ndata: hello\n\n\r\n0\r\n\r\n"));
        assert_eq!(call(&mut s, 1227, request, 0, b"x").status, 2);
        assert_eq!(call(&mut s, 1205, listener.x, 0, &[]).status, 0);
        assert!(s.resources.is_empty());
    }
    #[test]
    fn extended_http_rejects_duplicates_disconnect_and_timeout() {
        let mut s = Sockets::new(&policy());
        let listener = call(&mut s, 1220, 1, 0, &[]);
        let mut client = TcpStream::connect(("127.0.0.1", listener.y as u16)).unwrap();
        client
            .write_all(b"GET / HTTP/1.1\r\nContent-Type: a\r\ncontent-type: b\r\n\r\n")
            .unwrap();
        let request = until(&mut s, 1221, listener.x, 0).x;
        assert_eq!(until(&mut s, 1224, request, 0).status, 2);
        assert!(!s.extended_http.contains(&request));
        assert_eq!(call(&mut s, 1205, request, 0, &[]).status, 2);
        drop(client);
        let client = TcpStream::connect(("127.0.0.1", listener.y as u16)).unwrap();
        let request = until(&mut s, 1221, listener.x, 0).x;
        drop(client);
        let deadline = Instant::now() + Duration::from_secs(3);
        loop {
            let status = call(&mut s, 1224, request, 0, &[]).status;
            if status == 3 {
                break;
            }
            assert_eq!(status, 5);
            assert!(Instant::now() < deadline);
            std::thread::sleep(Duration::from_millis(5));
        }
        assert!(!s.extended_http.contains(&request));
        let _client = TcpStream::connect(("127.0.0.1", listener.y as u16)).unwrap();
        let request = until(&mut s, 1221, listener.x, 0).x;
        if let Some(Resource::Http(_, _, _, started)) = s.resources.get_mut(&request) {
            *started = Instant::now() - Duration::from_secs(11);
        } else {
            panic!("missing request");
        }
        assert_eq!(call(&mut s, 1224, request, 0, &[]).status, 3);
        assert!(s.extended_http.is_empty());
        assert_eq!(call(&mut s, 1205, request, 0, &[]).status, 2);
        assert_eq!(call(&mut s, 1205, listener.x, 0, &[]).status, 0);
        assert!(s.resources.is_empty());
        assert!(s.extended_http.is_empty());
    }
    #[test]
    fn extended_http_expanded_envelope_over_limit_closes_request() {
        let mut s = Sockets::new(&policy());
        let listener = call(&mut s, 1220, 1, 0, &[]);
        let mut client = TcpStream::connect(("127.0.0.1", listener.y as u16)).unwrap();
        write!(client, "POST / HTTP/1.1\r\nContent-Length: 16384\r\n\r\n").unwrap();
        client.write_all(&vec![b'x'; 16384]).unwrap();
        let request = until(&mut s, 1221, listener.x, 0).x;
        assert_eq!(until(&mut s, 1224, request, 0).status, 4);
        assert!(!s.resources.contains_key(&request));
        assert!(!s.extended_http.contains(&request));
        assert_eq!(call(&mut s, 1205, request, 0, &[]).status, 2);
        assert_eq!(call(&mut s, 1205, listener.x, 0, &[]).status, 0);
        assert!(s.resources.is_empty());
    }
    #[test]
    fn extended_http_requires_network_grant_and_route() {
        let mut p = policy();
        p["grants"] = serde_json::json!([]);
        let mut s = Sockets::new(&p);
        assert_eq!(
            s.dispatch(1220, [1, 1, 0, 0, 0, 0], vec![], false)
                .unwrap_err(),
            1
        );
        p["grants"] = serde_json::json!(["native-network"]);
        p["nativeNetwork"]["routes"]["1"]["operations"] = serde_json::json!(["tcp-listen"]);
        let mut s = Sockets::new(&p);
        assert_eq!(call(&mut s, 1220, 1, 0, &[]).status, 1);
        assert_eq!(call(&mut s, 1224, 99, 0, &[]).status, 2);
        assert_eq!(call(&mut s, 1225, 99, 200, &[]).status, 2);
    }
    #[test]
    fn websocket_origins_are_exact_and_opt_in() {
        let origin = "http://127.0.0.1:8140";
        for (expected, supplied, accepted) in [
            (None, None, true),
            (None, Some(origin), false),
            (Some(origin), None, false),
            (Some(origin), Some("null"), false),
            (Some(origin), Some("http://127.0.0.1:8141"), false),
            (Some(origin), Some(origin), true),
        ] {
            let mut req = Request::new(());
            if let Some(value) = supplied {
                req.headers_mut().insert("origin", value.parse().unwrap());
            }
            let check =
                OriginCheck(expected.map(str::to_owned)).on_request(&req, Response::new(()));
            assert_eq!(check.is_ok(), accepted);
        }
        let mut req = Request::new(());
        for _ in 0..2 {
            req.headers_mut().append("origin", origin.parse().unwrap());
        }
        assert!(OriginCheck(Some(origin.to_owned()))
            .on_request(&req, Response::new(()))
            .is_err());
    }
    #[test]
    fn websocket_server_real_handshake_and_bounded_message() {
        let mut s = Sockets::new(&policy());
        let listener = call(&mut s, 1230, 1, 0, &[]);
        assert_eq!(listener.status, 0);
        let port = listener.y as u16;
        let client = std::thread::spawn(move || {
            let stream = TcpStream::connect(("127.0.0.1", port)).unwrap();
            stream
                .set_read_timeout(Some(Duration::from_secs(3)))
                .unwrap();
            let (mut socket, _) =
                tungstenite::client(format!("ws://127.0.0.1:{port}/"), stream).unwrap();
            socket.send(Message::Text("hello".into())).unwrap();
            assert_eq!(socket.read().unwrap().into_text().unwrap(), "world");
        });
        let connection = until(&mut s, 1231, listener.x, 0);
        assert_eq!(connection.status, 0);
        let read = until(&mut s, 1232, connection.x, 0);
        assert_eq!(read.data, b"hello");
        assert_eq!(
            s.dispatch(
                1233,
                [101, connection.x, 0, 0, 0, 0],
                b"world".to_vec(),
                false
            )
            .unwrap()
            .unwrap()
            .status,
            0
        );
        client.join().unwrap();
        assert_eq!(call(&mut s, 1205, connection.x, 0, &[]).status, 2);
        assert_eq!(call(&mut s, 1234, connection.x, 0, &[]).status, 0);
    }
    #[test]
    fn rejected_http_response_preserves_listener() {
        let mut s = Sockets::new(&policy());
        let listener = call(&mut s, 1220, 1, 0, &[]);
        assert_eq!(call(&mut s, 1222, listener.x, 200, &[]).status, 2);
        assert_eq!(call(&mut s, 1221, listener.x, 0, &[]).status, 5);
    }
    fn client_fixture(id: i32) -> (Sockets, Event) {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap();
        let (ready_tx, ready_rx) = std::sync::mpsc::channel();
        let server = std::thread::spawn(move || {
            let (stream, _) = listener.accept().unwrap();
            let mut ws = tungstenite::accept(stream).unwrap();
            ws.send(Message::Text("hello".into())).unwrap();
            ready_tx.send(()).unwrap();
        });
        let mut p = policy();
        p["sockets"] = serde_json::json!({"1":format!("ws://{addr}/")});
        p["origins"] = serde_json::json!([format!("http://{addr}")]);
        let mut s = Sockets::new(&p);
        let opened = s
            .dispatch(101, [id, 1, 0, 0, 0, 0], vec![], false)
            .unwrap()
            .unwrap();
        ready_rx.recv_timeout(Duration::from_secs(3)).unwrap();
        server.join().unwrap();
        (s, opened)
    }
    #[test]
    fn websocket_open_precedes_ready_message() {
        let (mut s, opened) = client_fixture(42);
        assert_eq!(opened.status, 0);
        assert!(s.poll().is_empty(), "open has not been delivered");
    }
    #[test]
    fn websocket_delivery_enables_poll_without_allowing_early_close() {
        let (mut s, opened) = client_fixture(42);
        assert_eq!(
            s.dispatch(103, [42, 0, 0, 0, 0, 0], vec![], false)
                .unwrap()
                .unwrap()
                .status,
            2
        );
        assert_eq!(call(&mut s, 1234, 42, 0, &[]).status, 2);
        assert_eq!(call(&mut s, 1232, 42, 0, &[]).status, 2);
        s.delivered(&opened);
        assert_eq!(call(&mut s, 1232, 42, 0, &[]).status, 2);
        let deadline = std::time::Instant::now() + Duration::from_secs(3);
        let events = loop {
            let events = s.poll();
            if !events.is_empty() {
                break events;
            }
            assert!(std::time::Instant::now() < deadline);
            std::thread::sleep(Duration::from_millis(1));
        };
        assert_eq!(events[0].kind, 31);
        assert_eq!(events[0].data, b"hello");
    }
    #[test]
    fn websocket_boundary_ids_preserve_allocator() {
        for id in [i32::MAX - 1, i32::MAX] {
            let (mut s, opened) = client_fixture(id);
            assert_eq!(opened.status, 0);
            s.delivered(&opened);
            assert_eq!(
                s.dispatch(103, [id, 0, 0, 0, 0, 0], vec![], false)
                    .unwrap()
                    .unwrap()
                    .status,
                0
            );
            assert_eq!(call(&mut s, 1201, 1, 0, &[]).status, 0);
        }
    }
    #[test]
    fn websocket_client_poll_and_wrong_kind_close() {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap();
        let server = std::thread::spawn(move || {
            let (stream, _) = listener.accept().unwrap();
            let mut ws = tungstenite::accept(stream).unwrap();
            ws.send(Message::Text("hello".into())).unwrap();
            std::thread::sleep(Duration::from_millis(50));
        });
        let mut p = policy();
        p["sockets"] = serde_json::json!({"1":format!("ws://{addr}/")});
        p["origins"] = serde_json::json!([format!("http://{addr}")]);
        let mut s = Sockets::new(&p);
        let opened = call(&mut s, 101, 1, 0, &[]);
        assert_eq!(opened.status, 0);
        assert_eq!(opened.kind, 30);
        s.delivered(&opened);
        let deadline = std::time::Instant::now() + Duration::from_secs(3);
        loop {
            let events = s.poll();
            if !events.is_empty() {
                assert_eq!(events[0].data, b"hello");
                break;
            }
            assert!(std::time::Instant::now() < deadline);
            std::thread::sleep(Duration::from_millis(5));
        }
        assert_eq!(call(&mut s, 103, 0, 0, &[]).status, 0);
        server.join().unwrap();
        let tcp = call(&mut s, 1201, 1, 0, &[]);
        assert_eq!(
            s.dispatch(103, [tcp.x, 0, 0, 0, 0, 0], Vec::new(), false)
                .unwrap()
                .unwrap()
                .status,
            2
        );
    }
}
