// Exercise large List growth through the allocator using portable artifacts.
mod common;

const SOURCE: &str = r#"
type Wide { a: u64, b: u64, c: u64, d: u64 }
type Owned { text: string, tag: u64, a: u64, b: u64 }

fn wide_batch() {
    var values: List<Wide> = [];
    loop i in 0u32..4096u32 {
        let refused := values.try_push(Wide { a: i as u64, b: 7, c: 11, d: 19 });
        assert(refused.is_none());
    }
    assert(values.len() == 4096);
    loop i in 0u32..4096u32 {
        assert(values[i].a == i as u64);
        assert(values[i].b == 7);
        assert(values[i].c == 11);
        assert(values[i].d == 19);
    }
}

fn main() -> i32 {
    // The size-class boundary is 65,536 bytes.
    var boundary: List<u32> = List::with_capacity(16384);
    boundary.push(23);
    assert(boundary.try_reserve(16384));
    assert(boundary[0] == 23);
    boundary.shrink();

    var values: List<Owned> = List::with_capacity(4096);
    values.push(Owned { text: "first".concat("!"), tag: 1, a: 2, b: 3 });
    // A live allocation after the list must prevent tail extension.
    var sentinel: List<u32> = List::with_capacity(32);
    sentinel.push(12345);
    assert(values.try_reserve(8192));
    assert(sentinel[0] == 12345);
    assert(values[0].text.starts_with("first!"));
    let cap := values.capacity();
    assert(!values.try_reserve(4294967295));
    assert(values.capacity() == cap);
    assert(values.len() == 1);
    assert(values.try_reserve(2));
    match values.pop() {
        Some(v) => { assert(v.text.starts_with("first!")); assert(v.tag == 1); },
        None => assert(false),
    }
    assert(sentinel[0] == 12345);
    wide_batch();
    wide_batch();
    wide_batch();
    42
}
"#;

#[test]
fn large_list_growth_and_reuse() {
    for allocator in ["fixed", "growable"] {
        let project = common::Fixture::new("memobits-list-tail");
        let pages = if allocator == "fixed" {
            "fixed_heap_pages=128"
        } else {
            ""
        };
        project.write("project.toml", format!(
            "[package]\nname='list_tail'\n[host.cli]\nentry='main::main'\nallocator='{allocator}'\n{pages}\n"
        ));
        project.write("src/main.mb", SOURCE);
        let checks: Vec<&[&str]> = vec![
            &["run"],
            &["build", "--core", "--output", "test.wasm"],
            &["run", "test.wasm"],
        ];
        #[cfg(feature = "wasmtime")]
        let checks: Vec<&[&str]> = checks
            .into_iter()
            .chain([
                &["run", "--engine", "wasmtime", "test.wasm"][..],
                &["build", "--output", "test.component.wasm"][..],
                &["run", "test.component.wasm"][..],
            ])
            .collect();
        for args in checks {
            let output = project.run(args);
            assert!(output.status.success(), "{allocator} {args:?}: {output:?}");
            if args[0] == "run" {
                assert_eq!(output.stdout, b"Result: i32(42)\n");
            }
        }
    }
}

#[test]
fn fixed_tail_extension_and_non_tail_refusal() {
    // Each case starts with a fresh heap so no free block can mask relocation.
    let cases = [
        r#"
fn exercise() {
    var bytes: List<u8> = List::with_capacity(70001);
    bytes.push(17);
    bytes.push(42);
    let original := bytes.capacity();
    assert(!bytes.try_reserve(140000));
    assert(bytes.capacity() == original);
    assert(bytes.len() == 2);
    assert(bytes.try_reserve(80001));
    assert(bytes.capacity() >= 80003);
    assert(bytes.capacity() % 4 == 0);
    assert(bytes[0] == 17);
    assert(bytes[1] == 42);
}
fn main() -> i32 {
    exercise();
    exercise();
    exercise();
    42
}
"#,
        r#"
fn main() -> i32 {
    var bytes: List<u8> = List::with_capacity(70001);
    bytes.push(17);
    var blocker: List<u32> = List::with_capacity(32);
    blocker.push(123456);
    let original := bytes.capacity();
    assert(!bytes.try_reserve(80001));
    assert(bytes.capacity() == original);
    assert(bytes.len() == 1);
    assert(bytes[0] == 17);
    assert(blocker[0] == 123456);
    assert(bytes.try_reserve(4));
    assert(blocker[0] == 123456);
    42
}
"#,
    ];
    for (index, source) in cases.into_iter().enumerate() {
        let project = common::Fixture::new("memobits-fixed-tail");
        project.write(
            "project.toml",
            "[package]\nname='list_tail'\n[host.cli]\nentry='main::main'\nallocator='fixed'\nfixed_heap_pages=2\n",
        );
        project.write("src/main.mb", source);
        let checks: Vec<&[&str]> = vec![
            &["run"],
            &["build", "--core", "--output", "test.wasm"],
            &["run", "test.wasm"],
        ];
        #[cfg(feature = "wasmtime")]
        let checks: Vec<&[&str]> = checks
            .into_iter()
            .chain([
                &["run", "--engine", "wasmtime", "test.wasm"][..],
                &["build", "--output", "test.component.wasm"][..],
                &["run", "test.component.wasm"][..],
            ])
            .collect();
        for args in checks {
            let output = project.run(args);
            assert!(output.status.success(), "case {index} {args:?}: {output:?}");
            if args[0] == "run" {
                assert_eq!(output.stdout, b"Result: i32(42)\n");
            }
        }
    }
}
