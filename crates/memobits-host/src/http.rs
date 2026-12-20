//! Bounded, pull-based HTTP GET operations. Only an embedding host supplies transport.
use std::{
    collections::BTreeMap,
    sync::{Arc, Mutex},
    time::{Duration, Instant},
};

pub const MODULE: &str = "memobits:http";
pub const MAX_BODY: usize = 256 * 1024;
pub const MAX_HEADERS: usize = 16 * 1024;
pub const MAX_URL: usize = 2048;
pub const MAX_ACTIVE: usize = 4;
pub const MAX_REQUESTS: u32 = 32;
pub const MAX_POLLS: u32 = 4096;
pub const DEADLINE: Duration = Duration::from_secs(10);

/// A trusted adapter must issue exactly one anonymous HTTPS GET, without
/// cookies, redirects, automatic retries or ambient credentials. Start must
/// return immediately. Verify the certificate, hostname and destination
/// address policy on each connection. Enforce the absolute deadline and
/// header and decoded byte caps inside the adapter even when nobody polls.
pub trait Transport: Send + Sync {
    fn start(&self, destination: &str, deadline: Instant) -> Box<dyn Exchange>;
}

/// poll must never wait for the network. Dropping an exchange must cancel
/// any outstanding work and release buffers and connections.
pub trait Exchange: Send {
    fn poll(&mut self) -> Event;
}

#[derive(Clone)]
pub enum Event {
    Pending,
    Headers { status: u16, bytes: usize },
    Data(Vec<u8>),
    Complete,
    Failed,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(u32)]
pub enum Failure {
    Invalid = 1,
    Transport = 2,
    Timeout = 3,
    Limit = 4,
    Encoding = 5,
    Redirect = 6,
}

#[derive(Default)]
pub struct Destinations(BTreeMap<u32, String>);

impl Destinations {
    /// Only literal DNS names and simple absolute paths on the default HTTPS port.
    pub fn grant(&mut self, id: u32, url: &str) -> Result<(), &'static str> {
        let Some((domain, path)) = url.strip_prefix("https://").and_then(|s| s.split_once('/'))
        else {
            return Err("expected an absolute HTTPS destination");
        };
        if id == 0
            || url.len() > MAX_URL
            || domain.len() > 253
            || !domain.contains('.')
            || !domain
                .rsplit('.')
                .next()
                .is_some_and(|s| s.bytes().all(|c| c.is_ascii_alphabetic()))
            || !domain.split('.').all(|s| {
                !s.is_empty()
                    && s.len() <= 63
                    && !s.starts_with('-')
                    && !s.ends_with('-')
                    && s.bytes()
                        .all(|c| c.is_ascii_lowercase() || c.is_ascii_digit() || c == b'-')
            })
            || path.split('/').any(|s| matches!(s, "." | ".."))
            || !path
                .bytes()
                .all(|c| c.is_ascii_alphanumeric() || b"/._~-".contains(&c))
        {
            return Err("invalid HTTP destination");
        }
        if self.0.contains_key(&id) {
            return Err("duplicate HTTP destination ID");
        }
        self.0.insert(id, url.to_owned());
        Ok(())
    }
    pub fn bind(self, transport: impl Transport + 'static) -> Result<Provider, &'static str> {
        if self.0.is_empty() {
            return Err("HTTP requires at least one destination");
        }
        Ok(Provider(Arc::new(Policy {
            destinations: self,
            transport: Box::new(transport),
        })))
    }
}

#[derive(Clone)]
pub struct Provider(Arc<Policy>);
struct Policy {
    destinations: Destinations,
    transport: Box<dyn Transport>,
}
impl Provider {
    pub fn session(&self) -> Client {
        Client(Arc::new(Mutex::new(Session {
            policy: self.0.clone(),
            requests: BTreeMap::new(),
            started: 0,
        })))
    }
}

#[derive(Clone)]
pub struct Client(Arc<Mutex<Session>>);
struct Session {
    policy: Arc<Policy>,
    requests: BTreeMap<u32, Request>,
    started: u32,
}
enum Request {
    Pending {
        operation: Box<dyn Exchange>,
        start: Instant,
        polls: u32,
        status: Option<u16>,
        bytes: Vec<u8>,
    },
    Done(Result<(u16, Arc<str>), Failure>),
}

impl Request {
    fn advance(&mut self, now: Instant) -> u32 {
        if let Self::Pending {
            operation,
            start,
            polls,
            status,
            bytes,
        } = self
        {
            *polls += 1;
            let result = if now.saturating_duration_since(*start) >= DEADLINE || *polls > MAX_POLLS
            {
                Err(Failure::Timeout)
            } else {
                let event =
                    std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| operation.poll()))
                        .unwrap_or(Event::Failed);
                match event {
                    _ if start.elapsed() >= DEADLINE => Err(Failure::Timeout),
                    Event::Pending => return 0,
                    Event::Headers {
                        status: code,
                        bytes: size,
                    } if status.is_none() && (200..=599).contains(&code) => {
                        if size > MAX_HEADERS {
                            Err(Failure::Limit)
                        } else if (300..400).contains(&code) {
                            Err(Failure::Redirect)
                        } else {
                            *status = Some(code);
                            return 0;
                        }
                    }
                    Event::Data(chunk) if status.is_some() => {
                        if chunk.len() > MAX_BODY - bytes.len() {
                            Err(Failure::Limit)
                        } else {
                            bytes.extend_from_slice(&chunk);
                            return 0;
                        }
                    }
                    Event::Complete => match *status {
                        Some(code) => std::str::from_utf8(bytes)
                            .map(|body| (code, Arc::from(body)))
                            .map_err(|_| Failure::Encoding),
                        None => Err(Failure::Transport),
                    },
                    _ => Err(Failure::Transport),
                }
            };
            *self = Self::Done(result);
        }
        match self {
            Self::Done(Ok((code, _))) => u32::from(*code),
            Self::Done(Err(err)) => *err as u32,
            Self::Pending { .. } => 0,
        }
    }
}

impl Client {
    pub fn start(&self, destination: u32) -> Result<u32, &'static str> {
        let mut state = self.0.try_lock().map_err(|_| "HTTP session unavailable")?;
        if state.started >= MAX_REQUESTS || state.requests.len() >= MAX_ACTIVE {
            return Ok(0);
        }
        let Some(url) = state.policy.destinations.0.get(&destination) else {
            return Ok(0);
        };
        let start = Instant::now();
        let operation = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            state.policy.transport.start(url, start + DEADLINE)
        }))
        .map_err(|_| "HTTP adapter panicked")?;
        state.started += 1;
        let id = state.started;
        state.requests.insert(
            id,
            Request::Pending {
                operation,
                start,
                polls: 0,
                status: None,
                bytes: Vec::new(),
            },
        );
        Ok(id)
    }
    pub fn poll(&self, id: u32) -> Result<u32, &'static str> {
        let mut state = self.0.try_lock().map_err(|_| "HTTP session unavailable")?;
        Ok(state
            .requests
            .get_mut(&id)
            .map_or(Failure::Invalid as u32, |r| r.advance(Instant::now())))
    }
    pub fn body(&self, id: u32) -> Result<Option<Arc<str>>, &'static str> {
        let state = self.0.try_lock().map_err(|_| "HTTP session unavailable")?;
        Ok(match state.requests.get(&id) {
            Some(Request::Done(Ok((_, body)))) => Some(body.clone()),
            _ => None,
        })
    }
    /// Cancels a pending request or releases a completed body. Never reuse a handle.
    pub fn close(&self, id: u32) -> Result<u32, &'static str> {
        let request = self
            .0
            .try_lock()
            .map_err(|_| "HTTP session unavailable")?
            .requests
            .remove(&id);
        Ok(u32::from(request.is_some()))
    }
}

#[cfg(test)]
mod tests;
