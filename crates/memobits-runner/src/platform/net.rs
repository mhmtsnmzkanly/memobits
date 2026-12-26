//! Explicit-endpoint HTTP host adapter. Redirects never expand policy authority.
mod sockets;
use super::Event;
use serde_json::Value;
use std::{
    collections::HashMap,
    io::Read,
    sync::{
        atomic::{AtomicBool, Ordering},
        mpsc::SyncSender,
        Arc,
    },
    time::{Duration, Instant},
};
pub(super) struct Network {
    sockets: sockets::Sockets,
    policy: Value,
    tasks: HashMap<i32, Arc<AtomicBool>>,
    starts: Vec<Instant>,
}
impl Network {
    pub(super) fn poll(&mut self) -> Vec<Event> {
        self.sockets.poll()
    }
    pub(super) fn new(policy: &Value) -> Result<Self, String> {
        Ok(Self {
            sockets: sockets::Sockets::new(policy),
            policy: policy.clone(),
            tasks: HashMap::new(),
            starts: Vec::new(),
        })
    }
    pub(super) fn dispatch(
        &mut self,
        op: i32,
        args: [i32; 6],
        data: Vec<u8>,
        _binary: bool,
        tx: &SyncSender<Event>,
    ) -> Result<Option<Event>, i32> {
        if op != 100 {
            return self.sockets.dispatch(op, args, data, _binary);
        }
        if !self.policy["grants"]
            .as_array()
            .is_some_and(|a| a.iter().any(|v| v == "network"))
        {
            return Err(1);
        }
        let [id, method, endpoint, timeout, mode, _] = args;
        self.tasks.retain(|_, done| !done.load(Ordering::Acquire));
        if id <= 0
            || self.tasks.contains_key(&id)
            || !(1..=30000).contains(&timeout)
            || !(0..=1).contains(&mode)
        {
            return Err(2);
        }
        let method = *["GET", "POST", "PUT", "PATCH", "DELETE"]
            .get(method as usize)
            .ok_or(2)?;
        if data.len() > 1048576 {
            return Err(4);
        }
        if method == "GET" && !data.is_empty() {
            return Err(2);
        }
        let key = endpoint.to_string();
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
        self.starts
            .retain(|t| t.elapsed() < Duration::from_secs(10));
        if self.starts.len() >= 32 || self.tasks.len() >= 16 {
            return Err(4);
        }
        let client = reqwest::blocking::Client::builder()
            .redirect(reqwest::redirect::Policy::none())
            .timeout(Duration::from_millis(timeout as u64))
            .no_proxy()
            .build()
            .map_err(|_| 3)?;
        let done = Arc::new(AtomicBool::new(false));
        self.tasks.insert(id, done.clone());
        self.starts.push(Instant::now());
        let tx = tx.clone();
        std::thread::spawn(move || {
            let result = (|| -> Result<Vec<u8>, i32> {
                let response = client
                    .request(
                        reqwest::Method::from_bytes(method.as_bytes()).map_err(|_| 2)?,
                        url,
                    )
                    .body(data)
                    .send()
                    .map_err(|_| 3)?;
                if !response.status().is_success() {
                    return Err(3);
                }
                let mut data = Vec::new();
                response
                    .take(1048577)
                    .read_to_end(&mut data)
                    .map_err(|_| 3)?;
                if data.len() > 1048576 {
                    return Err(4);
                }
                if mode == 0 && std::str::from_utf8(&data).is_err() {
                    return Err(3);
                }
                Ok(data)
            })();
            if !done.load(Ordering::Acquire) {
                let (status, data) = match result {
                    Ok(d) => (0, d),
                    Err(s) => (s, Vec::new()),
                };
                let _ = tx.send(Event {
                    kind: 2,
                    id,
                    status,
                    x: 0,
                    y: 0,
                    data,
                    binary: mode == 1,
                });
            }
            done.store(true, Ordering::Release);
        });
        Ok(None)
    }
}
impl Drop for Network {
    fn drop(&mut self) {
        for done in self.tasks.values() {
            done.store(true, Ordering::Release);
        }
    }
}
