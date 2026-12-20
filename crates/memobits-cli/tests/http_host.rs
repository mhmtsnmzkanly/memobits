mod common;
use common::Fixture;
use memobits_runner::{
    http::{Destinations, Event, Exchange, Transport},
    Engine, Launch, RunOptions, RunValue,
};
use std::collections::VecDeque;

struct Script;
struct Response(VecDeque<Event>);
impl Transport for Script {
    fn start(&self, url: &str, deadline: std::time::Instant) -> Box<dyn Exchange> {
        assert!(deadline > std::time::Instant::now());
        assert_eq!(url, "https://service.example/report");
        Box::new(Response(VecDeque::from([
            Event::Pending,
            Event::Headers {
                status: 200,
                bytes: 20,
            },
            Event::Data("héllo".as_bytes().to_vec()),
            Event::Complete,
        ])))
    }
}
impl Exchange for Response {
    fn poll(&mut self) -> Event {
        self.0.pop_front().unwrap_or(Event::Failed)
    }
}

#[test]
fn requests_are_scoped_and_streams_complete_on_both_engines() {
    let f = Fixture::new("http-session");
    f.write("project.toml","[package]\nname='reports'\n[host.cli]\nentry='main::main'\npermissions.required=['http']\n");
    f.write(
        "src/main.mb",
        r#"use host::cli::http;
fn main() -> i32 {
    if http::start(99) != 0 {return 1;}
    let id := http::start(7);
    if id == 0 {return 2;}
    if http::poll(id) != 0 {return 3;}
    if http::body(id).is_some() {return 4;}
    if http::poll(id) != 0 {return 5;}
    if http::poll(id) != 0 {return 6;}
    if http::poll(id) != 200 {return 7;}
    let body := http::body(id) ?? "missing";
    if !body.starts_with("héllo") {return 8;}
    if http::close(id) != 1 {return 9;}
    if http::body(id).is_some() {return 10;}
    if http::poll(id) != 1 {return 11;}
    42
}"#,
    );
    let built = f.run(&["build", "--core"]);
    assert!(built.status.success(), "{built:?}");
    assert!(!f.run(&["run", "--allow", "all"]).status.success());
    let out = f.run(&["build", "--output", "body.wasm"]);
    assert!(out.status.success(), "{out:?}");
    for (engine, file) in [
        (Engine::Interpreter, f.app_path()),
        #[cfg(feature = "wasmtime")]
        (Engine::Wasmtime, f.app_path()),
        #[cfg(feature = "wasmtime")]
        (Engine::Wasmtime, "body.wasm".into()),
    ] {
        let mut destinations = Destinations::default();
        destinations
            .grant(7, "https://service.example/report")
            .unwrap();
        let launch = Launch::default().with_http(destinations.bind(Script).unwrap());
        let result = launch
            .run(&f.0.join(file), "main", engine, &RunOptions::default())
            .unwrap();
        assert_eq!(result, RunValue::I32(42));
    }
}

#[test]
fn scripted_router_checks_framing_middleware_and_response_codes_without_network() {
    let f = Fixture::new("http-router");
    f.write(
        "project.toml",
        include_str!("fixtures/http_router/project.toml"),
    );
    f.write(
        "src/router.mb",
        include_str!("fixtures/http_router/src/router.mb"),
    );
    let tests = f.run(&["test"]);
    assert!(tests.status.success(), "{tests:?}");
    assert!(String::from_utf8_lossy(&tests.stdout).contains("2 passed"));
    let build = f.run(&["build", "--core"]);
    assert!(build.status.success(), "{build:?}");
    for engine in [
        "wasmi",
        #[cfg(feature = "wasmtime")]
        "wasmtime",
    ] {
        let out = f.run(&["run", "--engine", engine, &f.app_path()]);
        assert_eq!(out.stdout, b"Result: i32(200)\n", "{out:?}");
    }
}

#[test]
fn optional_http_without_transport_fails_before_host_io() {
    let f = Fixture::new("optional-http");
    f.write("project.toml","[package]\nname='offline'\n[host.cli]\nentry='main::main'\npermissions.optional=['http']\n");
    f.write(
        "src/main.mb",
        r#"use host::cli::http;
 fn main() -> i32 {
 if http::Permission::http() {return 0;}
 if http::poll(1).is_ok() {return 2;}
 if http::body(1).is_ok() {return 3;}
 if http::close(1).is_ok() {return 4;}
 let id := try http::start(7) else err {return err.code as i32;};
 id as i32
 }"#,
    );
    for engine in [
        "wasmi",
        #[cfg(feature = "wasmtime")]
        "wasmtime",
    ] {
        let out = f.run(&["run", "--engine", engine, "--allow", "all"]);
        assert_eq!(out.stdout, b"Result: i32(1)\n", "{out:?}");
    }
}

#[cfg(feature = "wasmtime")]
#[test]
fn components_can_poll_and_release_a_granted_http_handle() {
    let f = Fixture::new("component-http");
    f.write("project.toml","[package]\nname='http-component'\n[host.cli]\nentry='main::main'\npermissions.required=['http']\n");
    f.write(
        "src/main.mb",
        r#"use host::cli::http; fn main() -> i32 {
    let handle := http::start(7);
    if http::poll(handle) != 0 {return 1;}
    if http::close(handle) != 1 {return 2;}
    42
 }"#,
    );
    let build = f.run(&["build", "--output", "http.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let mut destinations = Destinations::default();
    destinations
        .grant(7, "https://service.example/report")
        .unwrap();
    let launch = Launch::default().with_http(destinations.bind(Script).unwrap());
    let value = launch
        .run(
            &f.0.join("http.wasm"),
            "main",
            Engine::Wasmtime,
            &RunOptions::default(),
        )
        .unwrap();
    assert_eq!(value, RunValue::I32(42));
}
