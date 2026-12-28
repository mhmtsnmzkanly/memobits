//! Exercise both Core adapters with guest allocators and observable releases.
use memobits_package_abi::{
    append_bundled_dependency,
    artifact::{Allocator, Header, Kind},
    FunctionSignature, PackageExport, PackageIdentity, PackageInterface, Parameter,
    ParameterAccess, ValueType,
};
use memobits_runner::{Engine, Launch, Registry, RunOptions, Scalar, Value};
use std::sync::{Arc, Mutex};

// Two owned arrays, then a borrowed string, result and view. Each valid
// allocation returns 64 * its ordinal, including nested string bytes.
fn fixture(fail_at: i32, reply: &str, source_release: &str, release: &str) -> Vec<u8> {
    let array = |element| Parameter {
        access: ParameterAccess::Owned,
        ty: ValueType::Array {
            element: Box::new(element),
            length: 1,
        },
    };
    let library = wat::parse_str(format!(
        r#"(module
        (import "memobits:custom" "observe" (func $observe (param i32)))
        (memory (export "__memobits_package_memory_v1") 1 2)
        (global $next (mut i32) (i32.const 0))
        (func (export "__memobits_package_reserve_v1") (param i32) (result i32)
            (local $block i32)
            (global.set $next (i32.add (global.get $next) (i32.const 1)))
            (if (i32.eq (global.get $next) (i32.const {fail_at}))
                (then {reply} return))
            (local.set $block (i32.mul (global.get $next) (i32.const 64)))
            (i32.store (local.get $block) (local.get 0))
            local.get $block)
        (func (export "__memobits_package_release_v1") (param i32)
            local.get 0 call $observe {release})
        (func (export "inspect") (param i32 i32 i32 i32 i32)
            i32.const -1 call $observe unreachable))"#
    ))
    .unwrap();
    // The second array owns the byte at 520. The borrowed string is static.
    let root = wat::parse_str(format!(
        r#"(module
        (import "memobits:package:probe" "inspect" (func $inspect (param i32 i32 i32 i32 i32)))
        (import "memobits:custom" "observe" (func $observe (param i32)))
        (memory (export "__memobits_package_memory_v1") 1 1)
        (data (i32.const 512) "\01\00\00\00\00\00\00\00x")
        (data (i32.const 32) "\08\02\00\00\01\00\00\00\00\02\00\00")
        (data (i32.const 48) "\40\00\00\00\01\00\00\00")
        (data (i32.const 64) "y")
        (func (export "__memobits_package_reserve_v1") (param i32) (result i32) unreachable)
        (func (export "__memobits_package_release_v1") (param i32) {source_release})
        (func (export "run")
            i32.const 16 i32.const 32 i32.const 48 i32.const 80 i32.const 96 call $inspect))"#
    ))
    .unwrap();
    let signature = FunctionSignature {
        parameters: vec![
            array(ValueType::I32),
            array(ValueType::String),
            Parameter {
                access: ParameterAccess::Borrow,
                ty: ValueType::String,
            },
        ],
        result: Some(ValueType::BorrowedStringOption {
            source_parameter: 2,
        }),
    };
    bundle(root, library, signature)
}

fn bundle(root: Vec<u8>, library: Vec<u8>, signature: FunctionSignature) -> Vec<u8> {
    let package = PackageIdentity {
        name: "probe".into(),
        version: None,
    };
    let interface = PackageInterface::new(
        package.clone(),
        vec![PackageExport {
            alias: "inspect".into(),
            target: "api::inspect".into(),
            signature,
        }],
    )
    .unwrap();
    let library = Header {
        package,
        kind: Kind::Library,
        host: "cli".into(),
        entry: None,
        allocator: Allocator::Growable,
        stack_size: 4096,
        required: vec!["custom".into()],
        optional: vec![],
        dependencies: vec![],
        dependency_memory: Default::default(),
    }
    .append(&interface.append_to_wasm(&library).unwrap())
    .unwrap();

    append_bundled_dependency(
        &root,
        "memobits:package:probe",
        &["inspect".into()],
        &library,
    )
    .unwrap()
}

fn check(wasm: Vec<u8>, expected: &[i32], reason: &str) {
    for (name, engine) in [
        ("wasmi", Engine::Interpreter),
        #[cfg(feature = "wasmtime")]
        ("wasmtime", Engine::Wasmtime),
    ] {
        let events = Arc::new(Mutex::new(Vec::new()));
        let trace = events.clone();
        let mut registry = Registry::default();
        registry
            .register("observe", &[Scalar::I32], None, move |args| {
                let [Value::I32(block)] = args else {
                    unreachable!()
                };
                trace.lock().unwrap().push(*block);
                Ok(None)
            })
            .unwrap();
        let host = Launch::default()
            .with_custom(registry)
            .resolve(&["custom".into()], &[])
            .unwrap();
        let execute = engine.select(&wasm).unwrap();
        let error = execute(&wasm, "run", &RunOptions::default(), &host).unwrap_err();
        assert_eq!(*events.lock().unwrap(), expected, "{name}: {error}");
        assert!(error.to_string().contains(reason), "{name}: {error}");
    }
}

#[test]
fn invalid_blocks_never_reach_release_or_entry() {
    for (ordinal, expected) in [
        (2, &[64][..]),
        (3, &[128, 64]),
        (4, &[64, 192, 128]),
        (5, &[256, 64, 192, 128]),
        (6, &[64, 192, 128, 320, 256]),
        (7, &[384, 64, 192, 128, 320, 256]),
    ] {
        check(
            fixture(ordinal, "i32.const -4", "", ""),
            expected,
            "package allocation address overflow",
        );
    }
}

#[test]
fn reject_misaligned_and_truncated_payloads() {
    for (reply, reason) in [
        ("i32.const 1025", "invalid package allocation block"),
        ("i32.const -12", "package allocation range overflow"),
        ("i32.const 65520", "package allocation exceeds its memory"),
    ] {
        check(fixture(4, reply, "", ""), &[64, 192, 128], reason);
    }
}

#[test]
fn source_release_trap_rolls_back_both_owned_arguments() {
    check(
        fixture(
            0,
            "unreachable",
            "local.get 0 call $observe unreachable",
            "",
        ),
        &[512, 64, 192, 128],
        "WebAssembly execution trapped",
    );
}

#[test]
fn reserve_failure_rolls_back_before_entry() {
    for (reply, reason) in [
        ("i32.const 0", "package memory allocation failed"),
        ("unreachable", "unreachable"),
    ] {
        check(fixture(4, reply, "", ""), &[64, 192, 128], reason);
    }
}

#[test]
fn release_trap_takes_priority_over_reserve_failure() {
    check(
        fixture(2, "i32.const 0", "", "unreachable"),
        &[64],
        "unreachable",
    );
}

#[test]
fn nested_string_without_capacity_is_not_released() {
    check(
        fixture(3, "i32.const 1024", "", ""),
        &[128, 64],
        "package allocation is smaller than requested",
    );
}

#[test]
fn callee_trap_leaves_transferred_string_data_with_the_callee() {
    check(
        fixture(0, "unreachable", "", ""),
        &[-1, 64, 128, 320, 256, 384, 448],
        "unreachable",
    );
}

// The callee owns descriptor block 64 and data block 128. Caller releases
// are also observed, so returning an unchecked pointer to either guest fails.
fn returned_string(reply: &str, address: u32) -> Vec<u8> {
    returned_bytes(reply, address, "x")
}

fn returned_bytes(reply: &str, address: u32, payload: &str) -> Vec<u8> {
    let library = wat::parse_str(format!(
        r#"(module
        (import "memobits:custom" "observe" (func $observe (param i32)))
        (memory (export "__memobits_package_memory_v1") 1 1)
        (data (i32.const 128) "\01\00\00\00\00\00\00\00{payload}")
        (func (export "__memobits_package_reserve_v1") (param i32) (result i32) i32.const 64)
        (func (export "__memobits_package_release_v1") (param i32) local.get 0 call $observe)
        (func (export "inspect") (param i32)
            local.get 0 i32.const {address} i32.store
            local.get 0 i32.const 1 i32.store offset=4
            local.get 0 i32.const 128 i32.store offset=8))"#
    ))
    .unwrap();
    let root = wat::parse_str(format!(
        r#"(module
        (import "memobits:package:probe" "inspect" (func $inspect (param i32)))
        (import "memobits:custom" "observe" (func $observe (param i32)))
        (memory (export "__memobits_package_memory_v1") 1 1)
        (func (export "__memobits_package_reserve_v1") (param i32) (result i32) {reply})
        (func (export "__memobits_package_release_v1") (param i32) local.get 0 call $observe)
        (func (export "run") i32.const 16 call $inspect))"#
    ))
    .unwrap();
    bundle(
        root,
        library,
        FunctionSignature {
            parameters: vec![],
            result: Some(ValueType::String),
        },
    )
}

#[test]
fn failed_caller_reserve_releases_valid_callee_data_and_descriptor() {
    for (reply, reason) in [
        ("i32.const -4", "package allocation address overflow"),
        (
            "i32.const 512",
            "package allocation is smaller than requested",
        ),
        ("i32.const 0", "package memory allocation failed"),
        ("unreachable", "unreachable"),
    ] {
        check(returned_string(reply, 136), &[128, 64], reason);
    }
}

#[test]
fn invalid_returned_string_releases_only_the_descriptor() {
    check(
        returned_string("unreachable", 137),
        &[64],
        "String package allocation metadata is invalid",
    );
}

#[test]
fn growing_reserve_uses_post_call_memory_size() {
    // The third call allocates the nested string in a newly added page.
    // Its ownership transfers on entry, so a callee trap only frees its cell.
    check(
        fixture(
            3,
            "i32.const 1 memory.grow drop i32.const 65536 i32.const 1 i32.store i32.const 65536",
            "",
            "",
        ),
        &[-1, 64, 128, 320, 256, 384, 448],
        "unreachable",
    );
}

#[test]
fn source_trap_rolls_back_standalone_string_and_list() {
    // For a String the package reserves bytes, then a cell. A List reserves
    // its cell first. Both must release the second block before the first.
    let library = wat::parse_str(
        r#"(module
        (import "memobits:custom" "observe" (func $observe (param i32)))
        (memory (export "__memobits_package_memory_v1") 1 1)
        (global $next (mut i32) (i32.const 0))
        (func (export "__memobits_package_reserve_v1") (param i32) (result i32)
            global.get $next i32.const 64 i32.add global.set $next
            global.get $next local.get 0 i32.store global.get $next)
        (func (export "__memobits_package_release_v1") (param i32)
            local.get 0 call $observe)
        (func (export "inspect") (param i32) i32.const -1 call $observe unreachable))"#,
    )
    .unwrap();
    let root = wat::parse_str(
        r#"(module
        (import "memobits:package:probe" "inspect" (func $inspect (param i32)))
        (import "memobits:custom" "observe" (func $observe (param i32)))
        (memory (export "__memobits_package_memory_v1") 1 1)
        (data (i32.const 512) "\01\00\00\00\00\00\00\00x")
        (data (i32.const 32) "\08\02\00\00\01\00\00\00\00\02\00\00")
        (func (export "__memobits_package_reserve_v1") (param i32) (result i32) unreachable)
        (func (export "__memobits_package_release_v1") (param i32)
            local.get 0 call $observe unreachable)
        (func (export "run") i32.const 32 call $inspect))"#,
    )
    .unwrap();
    for ty in [ValueType::String, ValueType::List(Box::new(ValueType::U8))] {
        let signature = FunctionSignature {
            parameters: vec![Parameter {
                access: ParameterAccess::Owned,
                ty,
            }],
            result: None,
        };
        check(
            bundle(root.clone(), library.clone(), signature),
            &[512, 128, 64],
            "WebAssembly execution trapped",
        );
    }
}

#[cfg(feature = "wasmtime")]
#[test]
fn component_post_return_trap_suppresses_an_otherwise_valid_result() {
    for cleanup in ["", "unreachable"] {
        let bytes = wat::parse_str(format!(
            r#"(component
            (core module $m
                (func (export "answer") (result i32) i32.const 42)
                (func (export "cleanup") (param i32) {cleanup}))
            (core instance $i (instantiate $m))
            (func (export "run") (result s32)
                (canon lift (core func $i "answer") (post-return (core func $i "cleanup")))))"#
        ))
        .unwrap();
        let execute = Engine::Wasmtime.select(&bytes).unwrap();
        let host = Launch::default().resolve(&[], &[]).unwrap();
        let result = execute(&bytes, "run", &RunOptions::default(), &host);
        if cleanup.is_empty() {
            assert!(matches!(
                result.unwrap(),
                memobits_runner::RunValue::I32(42)
            ));
        } else {
            let error = result.unwrap_err();
            assert!(
                error.to_string().contains("WebAssembly execution trapped"),
                "{error}"
            );
        }
    }
}

#[test]
fn invalid_utf8_releases_owned_bytes_then_descriptor_before_any_caller_reserve() {
    check(
        returned_bytes("unreachable", 136, r"\ff"),
        &[128, 64],
        "String package result is not valid UTF-8",
    );
}
