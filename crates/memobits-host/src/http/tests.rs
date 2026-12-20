use super::*;
use std::{
    collections::VecDeque,
    sync::atomic::{AtomicUsize, Ordering},
};

struct Script {
    events: Vec<Event>,
    started: Arc<AtomicUsize>,
    closed: Arc<AtomicUsize>,
}
struct Reply {
    events: VecDeque<Event>,
    closed: Arc<AtomicUsize>,
}
impl Transport for Script {
    fn start(&self, url: &str, deadline: std::time::Instant) -> Box<dyn Exchange> {
        assert!(deadline > std::time::Instant::now());
        assert_eq!(url, "https://service.example/report");
        self.started.fetch_add(1, Ordering::Relaxed);
        Box::new(Reply {
            events: self.events.clone().into(),
            closed: self.closed.clone(),
        })
    }
}
impl Exchange for Reply {
    fn poll(&mut self) -> Event {
        self.events.pop_front().unwrap_or(Event::Pending)
    }
}
impl Drop for Reply {
    fn drop(&mut self) {
        self.closed.fetch_add(1, Ordering::Relaxed);
    }
}
fn setup(events: Vec<Event>) -> (Client, Arc<AtomicUsize>, Arc<AtomicUsize>) {
    let mut grants = Destinations::default();
    grants.grant(7, "https://service.example/report").unwrap();
    let started = Arc::new(AtomicUsize::new(0));
    let closed = Arc::new(AtomicUsize::new(0));
    let client = grants
        .bind(Script {
            events,
            started: started.clone(),
            closed: closed.clone(),
        })
        .unwrap();
    (client.session(), started, closed)
}
fn ok() -> Event {
    Event::Headers {
        status: 200,
        bytes: 80,
    }
}

#[test]
fn exact_grants_do_not_accept_paths_credentials_redirects_or_ambient_urls() {
    let mut d = Destinations::default();
    for target in [
        "http://service.example/",
        "https://user@service.example/",
        "https://service.example:443/",
        "https://service.example/a/../secret",
        "https://service.example/%2e",
        "https://service.example/a?secret",
        "https://service.example/a#x",
        "https://service.example/a\\b",
        "https://127.0.0.1/",
        "https://localhost/",
    ] {
        assert!(d.grant(1, target).is_err(), "{target}");
    }
    assert!(d.grant(0, "https://service.example/").is_err());
    d.grant(1, "https://service.example/").unwrap();
    assert!(d.grant(1, "https://other.example/").is_err());
    let (client, started, closed) = setup(vec![
        Event::Headers {
            status: 302,
            bytes: 80,
        },
        ok(),
    ]);
    assert_eq!(client.start(8), Ok(0));
    assert_eq!(started.load(Ordering::Relaxed), 0);
    let id = client.start(7).unwrap();
    assert_eq!(client.poll(id), Ok(Failure::Redirect as u32));
    assert_eq!(client.poll(id), Ok(Failure::Redirect as u32));
    assert_eq!(started.load(Ordering::Relaxed), 1);
    assert_eq!(closed.load(Ordering::Relaxed), 1);
}

#[test]
fn pending_responses_are_private_until_complete_and_can_be_read_again() {
    let (client, _, closed) = setup(vec![
        Event::Pending,
        ok(),
        Event::Data(vec![0xc3]),
        Event::Data(vec![0xa9]),
        Event::Complete,
    ]);
    let id = client.start(7).unwrap();
    for _ in 0..4 {
        assert_eq!(client.poll(id), Ok(0));
        assert_eq!(client.body(id), Ok(None));
    }
    for _ in 0..2 {
        assert_eq!(client.poll(id), Ok(200));
        assert_eq!(client.body(id).unwrap().as_deref(), Some("é"));
    }
    assert_eq!(closed.load(Ordering::Relaxed), 1);
    assert_eq!(client.close(id), Ok(1));
    assert_eq!(client.close(id), Ok(0));
    assert_eq!(client.poll(id), Ok(Failure::Invalid as u32));
    assert_eq!(client.body(id), Ok(None));
}

#[test]
fn malformed_replies_streaming_limits_and_timeout_terminate_once() {
    for (events, expected) in [
        (vec![Event::Complete], Failure::Transport),
        (vec![Event::Failed], Failure::Transport),
        (vec![ok(), ok()], Failure::Transport),
        (
            vec![Event::Headers {
                status: 200,
                bytes: MAX_HEADERS + 1,
            }],
            Failure::Limit,
        ),
        (
            vec![ok(), Event::Data(vec![0; MAX_BODY]), Event::Data(vec![1])],
            Failure::Limit,
        ),
        (
            vec![ok(), Event::Data(vec![255]), Event::Complete],
            Failure::Encoding,
        ),
    ] {
        let n = events.len();
        let (client, _, closed) = setup(events);
        let id = client.start(7).unwrap();
        for _ in 1..n {
            assert_eq!(client.poll(id), Ok(0));
        }
        assert_eq!(client.poll(id), Ok(expected as u32));
        assert_eq!(client.body(id), Ok(None));
        assert_eq!(closed.load(Ordering::Relaxed), 1);
    }
    let (client, _, closed) = setup(vec![]);
    let id = client.start(7).unwrap();
    let mut state = client.0.lock().unwrap();
    assert_eq!(
        state
            .requests
            .get_mut(&id)
            .unwrap()
            .advance(Instant::now() + DEADLINE),
        Failure::Timeout as u32
    );
    assert_eq!(closed.load(Ordering::Relaxed), 1);
}

#[test]
fn quotas_cancellation_and_drop_bound_unfinished_work() {
    let (client, started, closed) = setup(vec![]);
    for id in 1..=MAX_ACTIVE as u32 {
        assert_eq!(client.start(7), Ok(id));
    }
    assert_eq!(client.start(7), Ok(0));
    for id in 1..=MAX_ACTIVE as u32 {
        assert_eq!(client.close(id), Ok(1));
    }
    for id in (MAX_ACTIVE as u32 + 1)..=MAX_REQUESTS {
        assert_eq!(client.start(7), Ok(id));
        if id < MAX_REQUESTS {
            assert_eq!(client.close(id), Ok(1));
        }
    }
    assert_eq!(client.start(7), Ok(0));
    assert_eq!(started.load(Ordering::Relaxed), MAX_REQUESTS as usize);
    drop(client);
    assert_eq!(closed.load(Ordering::Relaxed), MAX_REQUESTS as usize);
}

#[test]
fn polls_are_bounded_and_even_an_empty_error_response_is_present() {
    let (client, _, closed) = setup(vec![]);
    let id = client.start(7).unwrap();
    for _ in 0..MAX_POLLS {
        assert_eq!(client.poll(id), Ok(0));
    }
    assert_eq!(client.poll(id), Ok(Failure::Timeout as u32));
    assert_eq!(closed.load(Ordering::Relaxed), 1);
    let (client, _, _) = setup(vec![
        Event::Headers {
            status: 404,
            bytes: MAX_HEADERS,
        },
        Event::Complete,
    ]);
    let id = client.start(7).unwrap();
    assert_eq!(client.poll(id), Ok(0));
    assert_eq!(client.poll(id), Ok(404));
    assert_eq!(client.body(id).unwrap().as_deref(), Some(""));
}
