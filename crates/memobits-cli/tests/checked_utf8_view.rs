//! Checked borrowed byte views retain UTF-8 diagnostics without rescanning.
mod common;
use common::Fixture;

fn project(f: &Fixture, source: &str) {
    f.write("project.toml", "[package]\nname='checked-view'\n[host.cli]\nentry='main::main'\nallocator='fixed'\nstack_size=1048576\n");
    f.write("src/main.mb", source);
}

#[test]
fn checked_views_preserve_status_and_run_on_both_engines() {
    let f = Fixture::new("checked-view");
    project(
        &f,
        r#"
fn main() -> i32 {
    var bytes: array<u8, 8> = [65, 195, 169, 240, 159, 152, 128, 255];
    var status := Utf8Error { code: 99, offset: Some(99) };
    match bytes.view_str_checked(1, 7, status.share()) {
        Some(text) => { assert(text.len() == 6); },
        None => assert(false),
    }
    assert(status.code == 0);
    assert(status.offset.is_none());
    // The offset is relative to the requested range.
    match bytes.view_str_checked(1, 8, status.share()) {
        Some(_) => assert(false),
        None => {},
    }
    assert(status.code == 2);
    match status.offset { Some(n) => assert(n == 6), None => assert(false) }
    match bytes.view_str_checked(3, 6, status.share()) {
        Some(_) => assert(false),
        None => {},
    }
    assert(status.code == 3);
    match status.offset { Some(n) => assert(n == 3), None => assert(false) }
    match bytes.view_str_checked(7, 2, status.share()) {
        Some(_) => assert(false),
        None => {},
    }
    assert(status.code == 1);
    assert(status.offset.is_none());
    match bytes.view_str_checked(8, 9, status.share()) {
        Some(_) => assert(false),
        None => {},
    }
    assert(status.code == 1);
    // Even an unused view must write the status under optimization.
    bytes.view_str_checked(7, 8, status.share());
    assert(status.code == 2);
    match bytes.view_str_checked(8, 8, status.share()) {
        Some(text) => assert(text.len() == 0),
        None => assert(false),
    }
    42
}
"#,
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    let build = f.run(&["build", "--core", "--output", "view.wasm"]);
    assert!(build.status.success(), "{build:?}");
    #[cfg(feature = "wasmtime")]
    {
        let component = f.run(&["build", "--output", "component.wasm"]);
        assert!(component.status.success(), "{component:?}");
        let run = f.run(&["run", "--engine", "wasmtime", "component.wasm"]);
        assert!(run.status.success(), "{run:?}");
        assert_eq!(run.stdout, source.stdout);
    }
    for engine in [
        "wasmi",
        #[cfg(feature = "wasmtime")]
        "wasmtime",
    ] {
        let run = f.run(&["run", "--engine", engine, "view.wasm"]);
        assert!(run.status.success(), "{run:?}");
        assert_eq!(run.stdout, source.stdout);
    }
}

#[test]
fn checked_view_rejects_mutation_during_live_view() {
    let f = Fixture::new("checked-view-loan");
    project(
        &f,
        r#"
fn main() -> i32 {
    var bytes: array<u8, 1> = [65];
    var status := Utf8Error { code: 0, offset: None };
    match bytes.view_str_checked(0, 1, status.share()) {
        Some(text) => { bytes[0] = 66; text.len() as i32 },
        None => 0,
    }
}
"#,
    );
    let check = f.run(&["check"]);
    assert!(!check.status.success(), "{check:?}");
    assert!(
        String::from_utf8_lossy(&check.stderr).contains("BE005"),
        "{check:?}"
    );
}

#[test]
fn checked_view_handles_large_fixed_buffer() {
    let f = Fixture::new("checked-view-large");
    project(
        &f,
        r#"
fn main() -> i32 {
    var bytes: array<u8, 65536> = [65; 65536];
    var status := Utf8Error { code: 0, offset: None };
    bytes[65535] = 255;
    var i := 0;
    loop if i < 8 {
        bytes.view_str_checked(0, 65536, status.share());
        assert(status.code == 2);
        match status.offset { Some(n) => assert(n == 65535), None => assert(false) }
        i += 1;
    }
    bytes[65535] = 65;
    match bytes.view_str_checked(0, 65536, status.share()) {
        Some(text) => assert(text.len() == 65536),
        None => assert(false),
    }
    42
}
"#,
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    let build = f.run(&["build", "--core", "--output", "large.wasm"]);
    assert!(build.status.success(), "{build:?}");
    for engine in [
        "wasmi",
        #[cfg(feature = "wasmtime")]
        "wasmtime",
    ] {
        let run = f.run(&["run", "--engine", engine, "large.wasm"]);
        assert!(run.status.success(), "{run:?}");
        assert_eq!(run.stdout, source.stdout);
    }
}

#[test]
fn checked_view_rejects_write_with_live_error_borrow() {
    let f = Fixture::new("checked-view-status-loan");
    project(
        &f,
        r#"
fn main() -> i32 {
    let bytes: array<u8, 1> = [65];
    var status := Utf8Error { code: 0, offset: None };
    let code := status.code.borrow();
    bytes.view_str_checked(0, 1, status.share());
    if code == 0u32 { 0 } else { 1 }
}
"#,
    );
    let check = f.run(&["check"]);
    assert!(!check.status.success(), "{check:?}");
    assert!(
        String::from_utf8_lossy(&check.stderr).contains("BE005"),
        "{check:?}"
    );
}

#[test]
fn checked_view_rejects_noncanonical_utf8() {
    let f = Fixture::new("checked-view-invalid");
    let mut source =
        String::from("fn main() -> i32 { var status := Utf8Error { code: 0, offset: None };\n");
    for (bytes, code, offset) in [
        ("194, 65", 4, 1),
        ("224, 128, 128", 4, 1), // overlong
        ("237, 160, 128", 4, 1), // surrogate
        ("240, 128, 128, 128", 4, 1),
        ("244, 144, 128, 128", 4, 1), // above U+10FFFF
        ("245, 128, 128, 128", 2, 0),
        ("226, 130", 3, 2),
    ] {
        let count = bytes.split(',').count();
        source.push_str(&format!(
            "{{ let bytes: array<u8, {count}> = [{bytes}]; bytes.view_str_checked(0, {count}, status.share()); assert(status.code == {code}); match status.offset {{ Some(n) => assert(n == {offset}), None => assert(false) }} }}\n"
        ));
    }
    source.push_str("42 }");
    project(&f, &source);
    let run = f.run(&["run"]);
    assert!(run.status.success(), "{run:?}");
}

#[test]
fn checked_view_reports_invalid_arguments() {
    let f = Fixture::new("checked-view-arguments");
    for call in [
        "bytes.view_str_checked(0, 1)",
        "bytes.view_str_checked(0, 1, 0)",
    ] {
        project(
            &f,
            &format!("fn main() -> i32 {{ let bytes: array<u8, 1> = [65]; {call}; 0 }}"),
        );
        let check = f.run(&["check"]);
        assert!(!check.status.success(), "{check:?}");
        assert!(
            String::from_utf8_lossy(&check.stderr).contains("view_str_checked"),
            "{check:?}"
        );
    }
}

#[test]
fn checked_view_forwards_shared_error_reference() {
    let f = Fixture::new("checked-view-forward");
    project(
        &f,
        r#"
fn check(bytes: borrow array<u8, 1>, status: share Utf8Error) -> u32 {
    bytes.view_str_checked(0, 1, status);
    status.code
}
fn main() -> i32 {
    let bytes: array<u8, 1> = [255];
    var status := Utf8Error { code: 0, offset: None };
    assert(check(bytes.borrow(), status.share()) == 2);
    42
}
"#,
    );
    let run = f.run(&["run"]);
    assert!(run.status.success(), "{run:?}");
}

#[test]
fn checked_view_snapshots_bounds_before_later_arguments() {
    let f = Fixture::new("checked-view-evaluation-order");
    project(
        &f,
        r#"
fn bump(p: share u32) -> u32 {
    p = 1;
    2
}
fn main() -> i32 {
    let bytes: array<u8, 2> = [255, 65];
    var position := 0u32;
    var status := Utf8Error { code: 0, offset: None };
    bytes.view_str_checked(position, bump(position.share()), status.share());
    assert(status.code == 2);
    match status.offset { Some(n) => assert(n == 0), None => assert(false) }
    42
}
"#,
    );
    let run = f.run(&["run"]);
    assert!(run.status.success(), "{run:?}");
}

#[test]
fn checked_view_rejects_write_through_forwarded_status_with_live_child() {
    let f = Fixture::new("checked-view-forward-loan");
    project(
        &f,
        r#"
fn check(bytes: borrow array<u8, 1>, status: share Utf8Error) -> u32 {
    let code := status.code.borrow();
    bytes.view_str_checked(0, 1, status);
    if code == 0u32 { 0 } else { 1 }
}
fn main() -> i32 {
    let bytes: array<u8, 1> = [255];
    var status := Utf8Error { code: 0, offset: None };
    check(bytes.borrow(), status.share()) as i32
}
"#,
    );
    let check = f.run(&["check"]);
    assert!(!check.status.success(), "{check:?}");
    assert!(
        String::from_utf8_lossy(&check.stderr).contains("BE005"),
        "{check:?}"
    );
}
