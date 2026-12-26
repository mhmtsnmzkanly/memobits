use super::{
    custom_section, run_with, with_trap_table, RunError, RunOptions, RunValue, SourceLocation,
    TrapReason, TrapTable, TRAP_SECTION,
};
use wasm_encoder::{
    BlockType, CodeSection, EntityType, ExportKind, ExportSection, Function, FunctionSection,
    ImportSection, Instruction, Module, StartSection, TypeSection, ValType,
};

fn run_with_fuel(bytes: &[u8], export: &str, fuel: u64) -> Result<RunValue, RunError> {
    run_with(bytes, export, &RunOptions { fuel: Some(fuel) })
}

pub(super) fn bundled_package_guest() -> Vec<u8> {
    let interface = memobits_package_abi::PackageInterface::new(
        memobits_package_abi::PackageIdentity {
            name: "codec".into(),
            version: Some("1".into()),
        },
        vec![memobits_package_abi::PackageExport {
            alias: "answer".into(),
            target: "api::answer".into(),
            signature: memobits_package_abi::FunctionSignature {
                parameters: Vec::new(),
                result: Some(memobits_package_abi::ValueType::I32),
            },
        }],
    )
    .unwrap();
    let mut dependency = Module::new();
    let mut types = TypeSection::new();
    types.ty().function([], [ValType::I32]);
    let mut functions = FunctionSection::new();
    functions.function(0);
    let mut exports = ExportSection::new();
    exports.export("answer", ExportKind::Func, 0);
    let mut body = Function::new([]);
    body.instruction(&Instruction::I32Const(42));
    body.instruction(&Instruction::End);
    let mut code = CodeSection::new();
    code.function(&body);
    dependency
        .section(&types)
        .section(&functions)
        .section(&exports)
        .section(&code);
    let dependency = interface.append_to_wasm(&dependency.finish()).unwrap();

    let mut root = Module::new();
    let mut types = TypeSection::new();
    types.ty().function([], [ValType::I32]);
    let mut imports = ImportSection::new();
    imports.import(
        "memobits:package:codec@1",
        "answer",
        EntityType::Function(0),
    );
    let mut functions = FunctionSection::new();
    functions.function(0);
    let mut exports = ExportSection::new();
    exports.export("main", ExportKind::Func, 1);
    let mut body = Function::new([]);
    body.instruction(&Instruction::Call(0));
    body.instruction(&Instruction::End);
    let mut code = CodeSection::new();
    code.function(&body);
    root.section(&types)
        .section(&imports)
        .section(&functions)
        .section(&exports)
        .section(&code);
    memobits_package_abi::append_bundled_dependency(
        &root.finish(),
        "memobits:package:codec@1",
        &["answer".into()],
        &dependency,
    )
    .unwrap()
}

#[test]
fn bundled_binary_function_imports_run_through_wasmi() {
    assert_eq!(
        run_with(&bundled_package_guest(), "main", &RunOptions::default()),
        Ok(RunValue::I32(42))
    );
}

#[test]
fn prepared_core_restarts_globals_and_memory_after_success_and_trap() {
    use wasm_encoder::{ConstExpr, GlobalSection, GlobalType};

    let mut module = Module::new();
    let mut types = TypeSection::new();
    types.ty().function([], []);
    types.ty().function([], [ValType::I32]);
    let mut functions = FunctionSection::new();
    functions.function(0); // start
    functions.function(1); // read and increment
    functions.function(0); // mutate and trap
    let mut globals = GlobalSection::new();
    globals.global(
        GlobalType {
            val_type: ValType::I32,
            mutable: true,
            shared: false,
        },
        &ConstExpr::i32_const(0),
    );
    let mut memories = wasm_encoder::MemorySection::new();
    memories.memory(wasm_encoder::MemoryType {
        minimum: 1,
        maximum: Some(1),
        memory64: false,
        shared: false,
        page_size_log2: None,
    });
    let word = wasm_encoder::MemArg {
        offset: 0,
        align: 2,
        target: wasm_encoder::MemArgTarget::Memory(0),
        ordering: None,
    };
    let mut exports = ExportSection::new();
    exports.export("read", ExportKind::Func, 1);
    exports.export("trap", ExportKind::Func, 2);
    let mut code = CodeSection::new();
    let mut start = Function::new([]);
    start.instruction(&Instruction::I32Const(10));
    start.instruction(&Instruction::GlobalSet(0));
    start.instruction(&Instruction::End);
    code.function(&start);
    let mut read = Function::new([]);
    read.instruction(&Instruction::GlobalGet(0));
    read.instruction(&Instruction::I32Const(1));
    read.instruction(&Instruction::I32Add);
    read.instruction(&Instruction::GlobalSet(0));
    read.instruction(&Instruction::I32Const(0));
    read.instruction(&Instruction::I32Const(0));
    read.instruction(&Instruction::I32Load(word));
    read.instruction(&Instruction::I32Const(1));
    read.instruction(&Instruction::I32Add);
    read.instruction(&Instruction::I32Store(word));
    read.instruction(&Instruction::GlobalGet(0));
    read.instruction(&Instruction::I32Const(0));
    read.instruction(&Instruction::I32Load(word));
    read.instruction(&Instruction::I32Add);
    read.instruction(&Instruction::End);
    code.function(&read);
    let mut trap = Function::new([]);
    trap.instruction(&Instruction::I32Const(99));
    trap.instruction(&Instruction::GlobalSet(0));
    trap.instruction(&Instruction::I32Const(0));
    trap.instruction(&Instruction::I32Const(99));
    trap.instruction(&Instruction::I32Store(word));
    trap.instruction(&Instruction::Unreachable);
    trap.instruction(&Instruction::End);
    code.function(&trap);
    module
        .section(&types)
        .section(&functions)
        .section(&memories)
        .section(&globals)
        .section(&exports)
        .section(&StartSection { function_index: 0 })
        .section(&code);
    let bytes = module.finish();
    for fuel in [Some(1000), None] {
        let options = RunOptions { fuel };
        let mut prepared = super::PreparedCore::new(&bytes, &options).unwrap();
        let host = super::Host::default();
        assert_eq!(prepared.exported_functions(), ["read", "trap"]);
        assert_eq!(prepared.run_with_host("read", &host), Ok(RunValue::I32(12)));
        assert!(matches!(
            prepared.run_with_host("trap", &host),
            Err(RunError::Trap(_))
        ));
        assert_eq!(prepared.run_with_host("read", &host), Ok(RunValue::I32(12)));
    }
}

#[test]
fn prepared_core_resets_fuel_and_runs_bundled_modules() {
    let bytes = bundled_package_guest();
    let host = super::Host::default();
    let options = RunOptions { fuel: Some(100) };
    let mut prepared = super::PreparedCore::new(&bytes, &options).unwrap();
    for _ in 0..10 {
        assert_eq!(prepared.run_with_host("main", &host), Ok(RunValue::I32(42)));
    }
    let mut exhausted = super::PreparedCore::new(&bytes, &RunOptions { fuel: Some(1) }).unwrap();
    for _ in 0..2 {
        assert_eq!(
            exhausted.run_with_host("main", &host),
            Err(RunError::FuelExhausted)
        );
    }
}

#[test]
fn prepared_core_rejects_an_invalid_unused_function() {
    let mut module = Module::new();
    let mut types = TypeSection::new();
    types.ty().function([], [ValType::I32]);
    let mut functions = FunctionSection::new();
    functions.function(0);
    functions.function(0);
    let mut exports = ExportSection::new();
    exports.export("entry", ExportKind::Func, 0);
    let mut code = CodeSection::new();
    let mut valid = Function::new([]);
    valid.instruction(&Instruction::I32Const(42));
    valid.instruction(&Instruction::End);
    code.function(&valid);
    let mut invalid = Function::new([]);
    invalid.instruction(&Instruction::End);
    code.function(&invalid);
    module
        .section(&types)
        .section(&functions)
        .section(&exports)
        .section(&code);
    assert!(matches!(
        super::PreparedCore::new(&module.finish(), &RunOptions::default()),
        Err(RunError::Validate(_))
    ));
}

#[test]
fn validated_root_reparses_text_with_the_checked_constructor() {
    let bytes = b"(module (func (export \"entry\") (result i32) i32.const 42))";
    let mut root =
        super::validated_root::ValidatedRoot::new(bytes, &RunOptions::default()).unwrap();
    for _ in 0..2 {
        let (_, module) = root.next().unwrap();
        assert!(matches!(
            module.get_export("entry"),
            Some(super::ExternType::Func(_))
        ));
    }
}

#[test]
fn prepared_core_checks_each_invocations_host_grants() {
    let bytes = write_str_module(true, None, 0, 0);
    let mut prepared = super::PreparedCore::new(&bytes, &RunOptions::default()).unwrap();
    let allowed = super::Host {
        capabilities: vec![super::HostCapability::ConsoleWriteStr],
        ..super::Host::default()
    };
    let denied = super::Host::default();
    assert!(matches!(
        prepared.run_with_host("entry", &denied),
        Err(RunError::UnsupportedImport { .. })
    ));
    assert_eq!(
        prepared.run_with_host("entry", &allowed),
        Ok(RunValue::Unit)
    );
    assert!(matches!(
        prepared.run_with_host("entry", &denied),
        Err(RunError::UnsupportedImport { .. })
    ));
}

#[test]
fn prepared_core_matches_cold_fuel_for_shared_helpers() {
    let mut module = Module::new();
    let mut types = TypeSection::new();
    types.ty().function([], [ValType::I32]);
    let mut functions = FunctionSection::new();
    for _ in 0..3 {
        functions.function(0);
    }
    let mut exports = ExportSection::new();
    exports.export("first", ExportKind::Func, 1);
    exports.export("second", ExportKind::Func, 2);
    let mut code = CodeSection::new();
    let mut helper = Function::new([]);
    helper.instruction(&Instruction::I32Const(40));
    helper.instruction(&Instruction::I32Const(2));
    helper.instruction(&Instruction::I32Add);
    helper.instruction(&Instruction::End);
    code.function(&helper);
    for _ in 0..2 {
        let mut caller = Function::new([]);
        caller.instruction(&Instruction::Call(0));
        caller.instruction(&Instruction::End);
        code.function(&caller);
    }
    module
        .section(&types)
        .section(&functions)
        .section(&exports)
        .section(&code);
    let bytes = module.finish();
    let host = super::Host::default();
    for fuel in 1..100 {
        let options = RunOptions { fuel: Some(fuel) };
        let mut prepared = super::PreparedCore::new(&bytes, &options).unwrap();
        for name in ["first", "second", "first", "second"] {
            assert_eq!(
                prepared.run_with_host(name, &host),
                run_with(&bytes, name, &options),
                "fuel {fuel}, export {name}"
            );
        }
    }
}

#[test]
fn single_call_and_turns_preserve_bundle_validation_errors() {
    let mut module = Module::new();
    module.section(&wasm_encoder::CustomSection {
        name: std::borrow::Cow::Borrowed(memobits_package_abi::BUNDLED_DEPENDENCY_SECTION),
        data: std::borrow::Cow::Borrowed(&[255, 255]),
    });
    let bytes = module.finish();
    let error = memobits_package_abi::bundled_dependencies(&bytes).unwrap_err();
    let expected = Err(RunError::Validate(error.to_string()));
    let options = RunOptions::default();
    let host = super::Host::default();
    assert_eq!(run_with(&bytes, "entry", &options), expected);
    assert_eq!(
        super::run_turns_with_host(&bytes, "entry", &options, &host, |_| Ok(false)),
        Err(RunError::Validate(error.to_string()))
    );
    let error = memobits_package_abi::bundled_dependencies(b"bad").unwrap_err();
    assert_eq!(
        run_with(b"bad", "entry", &options),
        Err(RunError::Validate(error.to_string()))
    );
    assert_eq!(
        super::run_turns_with_host(b"bad", "entry", &options, &host, |_| Ok(false)),
        Err(RunError::Validate(error.to_string()))
    );
}

fn module(result: Option<(ValType, Instruction<'static>)>) -> Vec<u8> {
    let mut module = Module::new();
    let mut types = TypeSection::new();
    types.ty().function([], result.as_ref().map(|(ty, _)| *ty));
    module.section(&types);

    let mut functions = FunctionSection::new();
    functions.function(0);
    module.section(&functions);

    let mut exports = ExportSection::new();
    exports.export("entry", ExportKind::Func, 0);
    module.section(&exports);

    let mut code = CodeSection::new();
    let mut function = Function::new([]);
    if let Some((_, instruction)) = result {
        function.instruction(&instruction);
    }
    function.instruction(&Instruction::End);
    code.function(&function);
    module.section(&code);
    module.finish()
}

#[cfg(feature = "wasmtime")]
#[test]
fn engines_agree_on_scalar_unit_signature_and_fuel() {
    let options = RunOptions { fuel: Some(100) };
    for result in [
        None,
        Some((ValType::I32, Instruction::I32Const(42))),
        Some((ValType::I64, Instruction::I64Const(-7))),
        Some((ValType::F32, Instruction::F32Const(1.25.into()))),
        Some((ValType::F64, Instruction::F64Const(2.5.into()))),
    ] {
        let bytes = module(result);
        assert_eq!(
            super::exec_with_capabilities(&bytes, "entry", &options, &[]),
            run_with(&bytes, "entry", &options)
        );
    }
    let mut bytes = Module::new();
    let mut types = TypeSection::new();
    types.ty().function([], []);
    let mut functions = FunctionSection::new();
    functions.function(0);
    let mut exports = ExportSection::new();
    exports.export("entry", ExportKind::Func, 0);
    let mut function = Function::new([]);
    function.instruction(&Instruction::Loop(BlockType::Empty));
    function.instruction(&Instruction::Br(0));
    function.instruction(&Instruction::End);
    function.instruction(&Instruction::End);
    let mut code = CodeSection::new();
    code.function(&function);
    bytes
        .section(&types)
        .section(&functions)
        .section(&exports)
        .section(&code);
    let bytes = bytes.finish();
    assert_eq!(
        run_with(&bytes, "entry", &options),
        Err(RunError::FuelExhausted)
    );
    assert_eq!(
        super::exec_with_capabilities(&bytes, "entry", &options, &[]),
        Err(RunError::FuelExhausted)
    );
}

#[test]
fn returns_supported_scalar_values_and_unit() {
    assert_eq!(
        run_with_fuel(
            &module(Some((ValType::I32, Instruction::I32Const(42)))),
            "entry",
            100
        ),
        Ok(RunValue::I32(42))
    );
    assert_eq!(
        run_with_fuel(
            &module(Some((ValType::I64, Instruction::I64Const(-7)))),
            "entry",
            100
        ),
        Ok(RunValue::I64(-7))
    );
    assert_eq!(
        run_with_fuel(
            &module(Some((ValType::F32, Instruction::F32Const(1.25.into())))),
            "entry",
            100
        ),
        Ok(RunValue::F32(1.25))
    );
    assert_eq!(
        run_with_fuel(
            &module(Some((ValType::F64, Instruction::F64Const(2.5.into())))),
            "entry",
            100
        ),
        Ok(RunValue::F64(2.5))
    );
    assert_eq!(
        run_with_fuel(&module(None), "entry", 100),
        Ok(RunValue::Unit)
    );
}

#[test]
fn reports_invalid_module_and_missing_export() {
    assert!(matches!(
        run_with_fuel(b"bad", "entry", 100),
        Err(RunError::Validate(_))
    ));
    assert!(matches!(
        run_with_fuel(&module(None), "missing", 100),
        Err(RunError::MissingExport(_))
    ));
}

#[cfg(feature = "wasmtime")]
#[test]
fn engines_reject_mismatched_host_import_and_parameterized_entry() {
    let mut module = Module::new();
    let mut types = TypeSection::new();
    types.ty().function([ValType::I64], []);
    let mut imports = ImportSection::new();
    imports.import("memobits:console", "write_i32", EntityType::Function(0));
    module.section(&types).section(&imports);
    let bytes = module.finish();
    let capability = [super::HostCapability::ConsoleWriteI32];
    let options = RunOptions::default();
    assert_eq!(
        super::run_with_capabilities(&bytes, "entry", &options, &capability),
        super::exec_with_capabilities(&bytes, "entry", &options, &capability)
    );
    let mut module = Module::new();
    let mut types = TypeSection::new();
    types.ty().function([ValType::I32], []);
    let mut functions = FunctionSection::new();
    functions.function(0);
    let mut exports = ExportSection::new();
    exports.export("entry", ExportKind::Func, 0);
    let mut code = CodeSection::new();
    let mut function = Function::new([]);
    function.instruction(&Instruction::End);
    code.function(&function);
    module
        .section(&types)
        .section(&functions)
        .section(&exports)
        .section(&code);
    let bytes = module.finish();
    assert_eq!(
        super::run_with_capabilities(&bytes, "entry", &options, &[]),
        super::exec_with_capabilities(&bytes, "entry", &options, &[])
    );
}

#[test]
fn rejects_imports_with_their_names() {
    let mut module = Module::new();
    let mut types = TypeSection::new();
    types.ty().function([], []);
    module.section(&types);
    let mut imports = ImportSection::new();
    imports.import("env", "host_call", EntityType::Function(0));
    module.section(&imports);

    assert_eq!(
        run_with_fuel(&module.finish(), "entry", 100),
        Err(RunError::UnsupportedImport {
            module: "env".into(),
            name: "host_call".into()
        })
    );
}

#[test]
fn rejects_nonzero_parameter_exports_before_calling() {
    let mut module = Module::new();
    let mut types = TypeSection::new();
    types.ty().function([ValType::I32], []);
    module.section(&types);
    let mut functions = FunctionSection::new();
    functions.function(0);
    module.section(&functions);
    let mut exports = ExportSection::new();
    exports.export("entry", ExportKind::Func, 0);
    module.section(&exports);
    let mut code = CodeSection::new();
    let mut function = Function::new([]);
    function.instruction(&Instruction::End);
    code.function(&function);
    module.section(&code);

    assert!(matches!(
        run_with_fuel(&module.finish(), "entry", 100),
        Err(RunError::Signature(_))
    ));
}

#[test]
fn reports_guest_traps_and_fuel_exhaustion() {
    let trap = module(Some((ValType::I32, Instruction::Unreachable)));
    assert!(matches!(
        run_with_fuel(&trap, "entry", 100),
        Err(RunError::Trap(_))
    ));

    let mut infinite_loop = Module::new();
    let mut types = TypeSection::new();
    types.ty().function([], []);
    infinite_loop.section(&types);
    let mut functions = FunctionSection::new();
    functions.function(0);
    infinite_loop.section(&functions);
    let mut exports = ExportSection::new();
    exports.export("entry", ExportKind::Func, 0);
    infinite_loop.section(&exports);
    let mut code = CodeSection::new();
    let mut function = Function::new([]);
    function.instruction(&Instruction::Loop(BlockType::Empty));
    function.instruction(&Instruction::Br(0));
    function.instruction(&Instruction::End);
    function.instruction(&Instruction::End);
    code.function(&function);
    infinite_loop.section(&code);
    let infinite_loop = infinite_loop.finish();
    assert_eq!(
        run_with_fuel(&infinite_loop, "entry", 100),
        Err(RunError::FuelExhausted)
    );
}

#[test]
fn unlimited_runs_are_unmetered_while_fuel_limits_apply() {
    let mut module = Module::new();
    let mut types = TypeSection::new();
    types.ty().function([], [ValType::I32]);
    module.section(&types);
    let mut functions = FunctionSection::new();
    functions.function(0);
    module.section(&functions);
    let mut exports = ExportSection::new();
    exports.export("entry", ExportKind::Func, 0);
    module.section(&exports);
    let limit = 100_000;
    let mut code = CodeSection::new();
    let mut function = Function::new([(1, ValType::I32)]);
    function.instruction(&Instruction::Loop(BlockType::Empty));
    function.instruction(&Instruction::LocalGet(0));
    function.instruction(&Instruction::I32Const(1));
    function.instruction(&Instruction::I32Add);
    function.instruction(&Instruction::LocalTee(0));
    function.instruction(&Instruction::I32Const(limit));
    function.instruction(&Instruction::I32LtS);
    function.instruction(&Instruction::BrIf(0));
    function.instruction(&Instruction::End);
    function.instruction(&Instruction::LocalGet(0));
    function.instruction(&Instruction::End);
    code.function(&function);
    module.section(&code);
    let bytes = module.finish();

    assert_eq!(
        run_with(&bytes, "entry", &RunOptions { fuel: None }),
        Ok(RunValue::I32(limit))
    );
    assert_eq!(
        run_with(&bytes, "entry", &RunOptions { fuel: Some(1000) }),
        Err(RunError::FuelExhausted)
    );
    assert_eq!(
        run_with(
            &bytes,
            "entry",
            &RunOptions {
                fuel: Some(10_000_000)
            }
        ),
        Ok(RunValue::I32(limit))
    );
}

#[test]
fn classifies_start_function_traps() {
    let mut module = Module::new();
    let mut types = TypeSection::new();
    types.ty().function([], []);
    module.section(&types);
    let mut functions = FunctionSection::new();
    functions.function(0);
    module.section(&functions);
    let mut exports = ExportSection::new();
    exports.export("entry", ExportKind::Func, 0);
    module.section(&exports);
    module.section(&StartSection { function_index: 0 });
    let mut code = CodeSection::new();
    let mut function = Function::new([]);
    function.instruction(&Instruction::Unreachable);
    function.instruction(&Instruction::End);
    code.function(&function);
    module.section(&code);

    assert!(matches!(
        run_with_fuel(&module.finish(), "entry", 100),
        Err(RunError::Trap(_))
    ));
}

#[test]
fn flagged_unreachable_traps_report_stack_overflow() {
    use wasm_encoder::{ConstExpr, GlobalSection, GlobalType};
    for (flag, overflow) in [(1, true), (0, false)] {
        let mut module = Module::new();
        let mut types = TypeSection::new();
        types.ty().function([], []);
        module.section(&types);
        let mut functions = FunctionSection::new();
        functions.function(0);
        module.section(&functions);
        let mut globals = GlobalSection::new();
        globals.global(
            GlobalType {
                val_type: ValType::I32,
                mutable: true,
                shared: false,
            },
            &ConstExpr::i32_const(flag),
        );
        module.section(&globals);
        let mut exports = ExportSection::new();
        exports.export("entry", ExportKind::Func, 0);
        exports.export("__mb_stack_overflow", ExportKind::Global, 0);
        module.section(&exports);
        let mut code = CodeSection::new();
        let mut function = Function::new([]);
        function.instruction(&Instruction::Unreachable);
        function.instruction(&Instruction::End);
        code.function(&function);
        module.section(&code);
        let result = run_with_fuel(&module.finish(), "entry", 1000);
        if overflow {
            assert_eq!(result, Err(RunError::StackOverflow));
        } else {
            assert!(matches!(result, Err(RunError::Trap(_))));
        }
    }
}

/// A module whose `entry` stores `record` into the exported `__mb_trap`
/// global and then runs `body`.
fn trapping_module(record: i32, body: &[Instruction<'static>]) -> Vec<u8> {
    use wasm_encoder::{ConstExpr, GlobalSection, GlobalType};
    let mut module = Module::new();
    let mut types = TypeSection::new();
    types.ty().function([], []);
    module.section(&types);
    let mut functions = FunctionSection::new();
    functions.function(0);
    module.section(&functions);
    let mut globals = GlobalSection::new();
    globals.global(
        GlobalType {
            val_type: ValType::I32,
            mutable: true,
            shared: false,
        },
        &ConstExpr::i32_const(0),
    );
    module.section(&globals);
    let mut exports = ExportSection::new();
    exports.export("entry", ExportKind::Func, 0);
    exports.export("__mb_trap", ExportKind::Global, 0);
    module.section(&exports);
    let mut code = CodeSection::new();
    let mut function = Function::new([]);
    function.instruction(&Instruction::I32Const(record));
    function.instruction(&Instruction::GlobalSet(0));
    for instruction in body {
        function.instruction(instruction);
    }
    function.instruction(&Instruction::End);
    code.function(&function);
    module.section(&code);
    module.finish()
}

fn table() -> TrapTable {
    TrapTable {
        locations: vec![SourceLocation {
            file: "src/app.mb".into(),
            line: 3,
            column: 7,
            width: 5,
            text: "let x := a[9];".into(),
        }],
    }
}

#[test]
fn trap_table_round_trips_through_a_custom_section() {
    let module = with_trap_table(&trapping_module(0, &[]), &table());
    let payload = custom_section(&module, TRAP_SECTION).unwrap();
    assert_eq!(TrapTable::decode(payload), Some(table()));
    assert_eq!(custom_section(&module, "other"), None);
    wasmi::Module::new(&wasmi::Engine::default(), &module[..]).unwrap();
    assert_eq!(TrapTable::decode(b"nonsense"), None);
    assert_eq!(table().get(0), None);
    assert_eq!(table().get(2), None);
}

#[test]
fn explicit_checked_traps_report_reason_and_location() {
    let module = with_trap_table(
        &trapping_module((1 << 8) | 8, &[Instruction::Unreachable]),
        &table(),
    );
    let error = run_with_fuel(&module, "entry", 1000).unwrap_err();
    assert_eq!(
        error,
        RunError::Checked {
            reason: TrapReason::IndexOutOfBounds,
            location: table().get(1).cloned(),
        }
    );
    assert_eq!(
        error.to_string(),
        "array index out of bounds at src/app.mb:3:7"
    );
    // The same record without a table keeps the generic trap.
    assert!(matches!(
        run_with_fuel(
            &trapping_module((1 << 8) | 8, &[Instruction::Unreachable]),
            "entry",
            1000
        ),
        Err(RunError::Trap(_))
    ));
    // An unknown code is not a checked trap.
    let unknown = with_trap_table(&trapping_module(99, &[Instruction::Unreachable]), &table());
    assert!(matches!(
        run_with_fuel(&unknown, "entry", 1000),
        Err(RunError::Trap(_))
    ));
}

#[test]
fn native_division_traps_are_refined_by_the_recorded_site() {
    let divide_by_zero = [
        Instruction::I32Const(1),
        Instruction::I32Const(0),
        Instruction::I32DivS,
        Instruction::Drop,
    ];
    let overflow = [
        Instruction::I32Const(i32::MIN),
        Instruction::I32Const(-1),
        Instruction::I32DivS,
        Instruction::Drop,
    ];
    for (record, body, reason) in [
        ((1 << 8) | 5, &divide_by_zero, TrapReason::DivisionByZero),
        ((1 << 8) | 6, &divide_by_zero, TrapReason::RemainderByZero),
        ((1 << 8) | 5, &overflow, TrapReason::DivisionOverflow),
    ] {
        let module = with_trap_table(&trapping_module(record, body), &table());
        let Err(RunError::Checked {
            reason: found,
            location,
        }) = run_with_fuel(&module, "entry", 1000)
        else {
            panic!("expected a checked trap");
        };
        assert_eq!(found, reason);
        assert_eq!(location, table().get(1).cloned());
    }
    // A division code left over from a successful division must not label
    // an unrelated `unreachable`.
    let stale = with_trap_table(
        &trapping_module((1 << 8) | 5, &[Instruction::Unreachable]),
        &table(),
    );
    assert!(matches!(
        run_with_fuel(&stale, "entry", 1000),
        Err(RunError::Trap(_))
    ));
}

fn write_str_module(
    export_memory: bool,
    data_bytes: Option<(u32, &[u8])>,
    ptr: i32,
    len: i32,
) -> Vec<u8> {
    let mut module = Module::new();
    let mut types = TypeSection::new();
    types.ty().function([ValType::I32, ValType::I32], []);
    types.ty().function([], []);
    let mut imports = ImportSection::new();
    imports.import("memobits:console", "write_str", EntityType::Function(0));
    let mut functions = FunctionSection::new();
    functions.function(1);
    let mut memories = wasm_encoder::MemorySection::new();
    memories.memory(wasm_encoder::MemoryType {
        minimum: 1,
        maximum: Some(1),
        memory64: false,
        shared: false,
        page_size_log2: None,
    });
    let mut exports = ExportSection::new();
    exports.export("entry", ExportKind::Func, 1);
    if export_memory {
        exports.export(super::entry_abi::MEMORY_EXPORT, ExportKind::Memory, 0);
    }
    let mut code = CodeSection::new();
    let mut body = Function::new([]);
    body.instruction(&Instruction::I32Const(ptr));
    body.instruction(&Instruction::I32Const(len));
    body.instruction(&Instruction::Call(0));
    body.instruction(&Instruction::End);
    code.function(&body);
    module
        .section(&types)
        .section(&imports)
        .section(&functions)
        .section(&memories)
        .section(&exports)
        .section(&code);
    if let Some((offset, bytes)) = data_bytes {
        let mut data = wasm_encoder::DataSection::new();
        data.active(
            0,
            &wasm_encoder::ConstExpr::i32_const(offset as i32),
            bytes.to_vec(),
        );
        module.section(&data);
    }
    module.finish()
}

#[test]
fn write_str_traps_on_oob_overflow_invalid_utf8_and_missing_memory() {
    let capabilities = [super::HostCapability::ConsoleWriteStr];
    let options = RunOptions::default();

    // Out-of-bounds range (memory is 1 page = 65536 bytes).
    let oob = write_str_module(true, None, 65530, 16);
    assert!(matches!(
        super::run_with_capabilities(&oob, "entry", &options, &capabilities),
        Err(RunError::Trap(ref msg)) if msg.contains("out of bounds")
    ));
    #[cfg(feature = "wasmtime")]
    assert!(matches!(
        super::exec_with_capabilities(&oob, "entry", &options, &capabilities),
        Err(RunError::Trap(ref msg)) if msg.contains("out of bounds")
    ));

    // Pointer + length overflow.
    let overflow = write_str_module(true, None, -1, 1);
    assert!(matches!(
        super::run_with_capabilities(&overflow, "entry", &options, &capabilities),
        Err(RunError::Trap(ref msg)) if msg.contains("overflow")
    ));
    #[cfg(feature = "wasmtime")]
    assert!(matches!(
        super::exec_with_capabilities(&overflow, "entry", &options, &capabilities),
        Err(RunError::Trap(ref msg)) if msg.contains("overflow")
    ));

    // Invalid UTF-8 bytes in linear memory.
    let invalid_utf8 = write_str_module(true, Some((16, &[0xff, 0xfe])), 16, 2);
    assert!(matches!(
        super::run_with_capabilities(&invalid_utf8, "entry", &options, &capabilities),
        Err(RunError::Trap(ref msg)) if msg.contains("invalid UTF-8")
    ));
    #[cfg(feature = "wasmtime")]
    assert!(matches!(
        super::exec_with_capabilities(&invalid_utf8, "entry", &options, &capabilities),
        Err(RunError::Trap(ref msg)) if msg.contains("invalid UTF-8")
    ));

    // Missing exported linear memory.
    let no_memory = write_str_module(false, None, 0, 0);
    assert!(matches!(
        super::run_with_capabilities(&no_memory, "entry", &options, &capabilities),
        Err(RunError::Trap(ref msg)) if msg.contains("exported linear memory")
    ));
    #[cfg(feature = "wasmtime")]
    assert!(matches!(
        super::exec_with_capabilities(&no_memory, "entry", &options, &capabilities),
        Err(RunError::Trap(ref msg)) if msg.contains("exported linear memory")
    ));

    // Empty slice at offset 0 succeeds without writing anything.
    let empty = write_str_module(true, None, 0, 0);
    assert_eq!(
        super::run_with_capabilities(&empty, "entry", &options, &capabilities),
        Ok(RunValue::Unit)
    );
    #[cfg(feature = "wasmtime")]
    assert_eq!(
        super::exec_with_capabilities(&empty, "entry", &options, &capabilities),
        Ok(RunValue::Unit)
    );

    // Capability not granted -> UnsupportedImport before execution.
    assert_eq!(
        super::run_with_capabilities(&empty, "entry", &options, &[]),
        Err(RunError::UnsupportedImport {
            module: "memobits:console".into(),
            name: "write_str".into(),
        })
    );
    #[cfg(feature = "wasmtime")]
    assert_eq!(
        super::exec_with_capabilities(&empty, "entry", &options, &[]),
        Err(RunError::UnsupportedImport {
            module: "memobits:console".into(),
            name: "write_str".into(),
        })
    );
}

#[test]
fn event_turns_retain_globals_reset_fuel_and_stop_on_failure() {
    use wasm_encoder::{ConstExpr, GlobalSection, GlobalType};
    let mut module = Module::new();
    let mut ty = TypeSection::new();
    ty.ty().function([], [ValType::I32]);
    let mut functions = FunctionSection::new();
    functions.function(0);
    let mut globals = GlobalSection::new();
    globals.global(
        GlobalType {
            val_type: ValType::I32,
            mutable: true,
            shared: false,
        },
        &ConstExpr::i32_const(0),
    );
    let mut exports = ExportSection::new();
    exports.export("main", ExportKind::Func, 0);
    let mut body = Function::new([]);
    for op in [
        Instruction::GlobalGet(0),
        Instruction::I32Const(1),
        Instruction::I32Add,
        Instruction::GlobalSet(0),
        Instruction::GlobalGet(0),
        Instruction::End,
    ] {
        body.instruction(&op);
    }
    let mut code = CodeSection::new();
    code.function(&body);
    module
        .section(&ty)
        .section(&functions)
        .section(&globals)
        .section(&exports)
        .section(&code);
    let bytes = module.finish();
    let host = super::Host::default();
    let options = RunOptions { fuel: Some(100) };
    macro_rules! check {
        ($run:path) => {{
            let mut count = 0;
            let result = $run(&bytes, "main", &options, &host, |value| {
                count += 1;
                assert_eq!(value, count);
                Ok(count < 200)
            });
            assert_eq!(result, Ok(200));
            assert_eq!(
                $run(&bytes, "main", &options, &host, |value| {
                    assert_eq!(value, 1);
                    Err("cancelled".into())
                }),
                Err(RunError::Trap("cancelled".into()))
            );
            assert_eq!(
                $run(
                    &bytes,
                    "main",
                    &RunOptions { fuel: Some(0) },
                    &host,
                    |_| panic!("out of fuel")
                ),
                Err(RunError::FuelExhausted)
            );
        }};
    }
    check!(super::run_turns_with_host);
    #[cfg(feature = "wasmtime")]
    check!(super::exec_turns_with_host);
}
