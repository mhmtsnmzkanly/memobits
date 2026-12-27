//! Execute only freshly compiled training Core. No host capabilities are linked.
use memobits_ir::{FunctionId, Program};
use memobits_wasm::{training_counter, CompileOptions};
use wasmi::{Config, Engine, Linker, Module, Store, StoreLimitsBuilder, Val};

const FUEL: u64 = 1_000_000_000;
const MEMORY_BYTES: usize = 64 * 1024 * 1024;

pub(super) fn collect(
    program: &Program,
    entry: FunctionId,
    options: &CompileOptions,
) -> Result<Vec<u64>, String> {
    let compiled = memobits_wasm::compile_training(program, entry, options).map_err(|errors| {
        errors
            .into_iter()
            .map(|error| error.message)
            .collect::<Vec<_>>()
            .join("\n")
    })?;
    run(&compiled.bytes, program.functions.len(), FUEL)
}

fn run(bytes: &[u8], functions: usize, fuel: u64) -> Result<Vec<u64>, String> {
    let mut config = Config::default();
    config.consume_fuel(true);
    let engine = Engine::new(&config);
    let module = Module::new(&engine, bytes).map_err(|error| error.to_string())?;
    if module.imports().len() != 0 {
        return Err("profile training does not allow imports".into());
    }
    let limits = StoreLimitsBuilder::new().memory_size(MEMORY_BYTES).build();
    let mut store = Store::new(&engine, limits);
    store.limiter(|limits| limits);
    store.set_fuel(fuel).map_err(|error| error.to_string())?;
    let instance = Linker::new(&engine)
        .instantiate_and_start(&mut store, &module)
        .map_err(|error| format!("profile training instantiation failed: {error}"))?;
    let main = instance
        .get_func(&store, memobits_entry_abi::ENTRY_EXPORT)
        .ok_or("missing profile training entry")?;
    let mut results = main
        .ty(&store)
        .results()
        .iter()
        .copied()
        .map(Val::default_for_ty)
        .collect::<Vec<_>>();
    main.call(&mut store, &[], &mut results)
        .map_err(|error| format!("profile training failed: {error}"))?;

    let mut counts = vec![0; functions];
    for (id, count) in counts.iter_mut().enumerate() {
        let name = training_counter(FunctionId(id as u32));
        if let Some(counter) = instance.get_global(&store, &name) {
            *count = counter
                .get(&store)
                .i64()
                .and_then(|n| n.try_into().ok())
                .ok_or_else(|| format!("invalid profile counter {name}"))?;
        }
    }
    Ok(counts)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn missing_counters_are_zero_and_wide_counts_survive() {
        let bytes = wat::parse_str(
            r#"(module
          (global (export "__mb_training_1") i64 (i64.const 4294967297))
          (func (export "main") (result i64) i64.const 1))"#,
        )
        .unwrap();
        assert_eq!(run(&bytes, 3, 1000).unwrap(), [0, 4294967297, 0]);
    }

    #[test]
    fn no_profile_on_import_trap_or_budget_failure() {
        for (body, reason) in [
            (
                r#"(import "host" "read" (func)) (func (export "main"))"#,
                "imports",
            ),
            (r#"(func (export "main") unreachable)"#, "training failed"),
            (r#"(func (export "main") (loop br 0))"#, "training failed"),
            (
                r#"(memory 1025) (func (export "main"))"#,
                "instantiation failed",
            ),
        ] {
            let bytes = wat::parse_str(format!("(module {body})")).unwrap();
            let error = run(&bytes, 1, 1000).unwrap_err();
            assert!(error.contains(reason), "{error}");
        }
    }
}
