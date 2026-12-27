//! Paired warm execution of trusted local Core probes. Set MB_OPT_PROBES to
//! an absolute directory containing NAME.before.wasm and NAME.after.wasm.
use memobits_entry_abi::{
    Family, Metadata, Scalar, ENTRY_EXPORT, MEMORY_EXPORT, RESULT_ALIGNMENT, SECTION,
};
use std::{collections::BTreeSet, env, fs, path::PathBuf, time::Instant};

fn metadata(bytes: &[u8]) -> Metadata<'_> {
    let meta = wasmparser::Parser::new(0)
        .parse_all(bytes)
        .find_map(|payload| match payload.unwrap() {
            wasmparser::Payload::CustomSection(s) if s.name() == SECTION => {
                Metadata::decode(s.data())
            }
            _ => None,
        })
        .expect("missing or invalid entry metadata");
    assert_eq!((meta.family, meta.success), (Family::Result, Scalar::I32));
    meta
}

fn check(meta: Metadata<'_>, (address, size): (i32, i32), data: &[u8]) {
    let address = address as u32;
    assert!(address >= RESULT_ALIGNMENT && address.is_multiple_of(RESULT_ALIGNMENT));
    assert_eq!(size as u32, meta.size);
    let result = &data[address as usize..address.checked_add(meta.size).unwrap() as usize];
    assert_eq!(result[0], 0, "expected Ok");
    let start = meta.payload_offset as usize;
    assert_eq!(&result[start..start + 4], &42i32.to_le_bytes());
}

fn interpreted(bytes: &[u8]) -> (u64, impl FnMut() -> u128 + '_) {
    let meta = metadata(bytes);
    let engine = wasmi::Engine::default();
    let module = wasmi::Module::new(&engine, bytes).unwrap();
    let mut store = wasmi::Store::new(&engine, ());
    let instance = wasmi::Linker::new(&engine)
        .instantiate_and_start(&mut store, &module)
        .unwrap();
    let main = instance
        .get_typed_func::<(), (i32, i32)>(&store, ENTRY_EXPORT)
        .unwrap();
    let memory = instance.get_memory(&store, MEMORY_EXPORT).unwrap();
    let pages = memory.size(&store);
    (pages, move || {
        let start = Instant::now();
        let result = main.call(&mut store, ()).unwrap();
        let ns = start.elapsed().as_nanos();
        assert_eq!(memory.size(&store), pages);
        check(meta, result, memory.data(&store));
        ns
    })
}

fn compiled(bytes: &[u8]) -> (u64, impl FnMut() -> u128 + '_) {
    let meta = metadata(bytes);
    let engine = wasmtime::Engine::default();
    let module = wasmtime::Module::new(&engine, bytes).unwrap();
    let mut store = wasmtime::Store::new(&engine, ());
    let instance = wasmtime::Instance::new(&mut store, &module, &[]).unwrap();
    let main = instance
        .get_typed_func::<(), (i32, i32)>(&mut store, ENTRY_EXPORT)
        .unwrap();
    let memory = instance.get_memory(&mut store, MEMORY_EXPORT).unwrap();
    let pages = memory.size(&store);
    (pages, move || {
        let start = Instant::now();
        let result = main.call(&mut store, ()).unwrap();
        let ns = start.elapsed().as_nanos();
        assert_eq!(memory.size(&store), pages);
        check(meta, result, memory.data(&store));
        ns
    })
}

fn measure(
    case: &str,
    engine: &str,
    (pages, mut before): (u64, impl FnMut() -> u128),
    (after_pages, mut after): (u64, impl FnMut() -> u128),
) {
    assert_eq!(pages, after_pages, "{case} on {engine}");
    for _ in 0..3 {
        before();
        after();
    }
    let samples = 21;
    let mut a = Vec::new();
    let mut b = Vec::new();
    for i in 0..samples {
        if i % 2 == 0 {
            a.push(before());
            b.push(after());
        } else {
            b.push(after());
            a.push(before());
        }
    }
    println!("raw={case} engine={engine} before_ns={a:?} after_ns={b:?}");
    a.sort_unstable();
    b.sort_unstable();
    println!("case={case} engine={engine} pages={pages} warmups=3 samples={samples} before_ns={} after_ns={}", a[samples/2], b[samples/2]);
}

#[test]
fn paired_core_execution() {
    let Some(dir) = env::var_os("MB_OPT_PROBES").map(PathBuf::from) else {
        return;
    };
    let mut cases = BTreeSet::new();
    for file in fs::read_dir(&dir).unwrap() {
        let name = file.unwrap().file_name().into_string().unwrap();
        if let Some(case) = name
            .strip_suffix(".before.wasm")
            .or_else(|| name.strip_suffix(".after.wasm"))
        {
            cases.insert(case.to_owned());
        }
    }
    assert!(!cases.is_empty(), "no probe pairs in {}", dir.display());
    for case in cases {
        let read = |side: &str| {
            let path = dir.join(format!("{case}.{side}.wasm"));
            fs::read(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()))
        };
        let before = read("before");
        let after = read("after");
        macro_rules! paired {
            ($engine:literal, $setup:ident) => {{
                let start = Instant::now();
                let a = $setup(&before);
                let first = start.elapsed();
                let start = Instant::now();
                let b = $setup(&after);
                println!(
                    "setup={case} engine={} before_us={} after_us={}",
                    $engine,
                    first.as_micros(),
                    start.elapsed().as_micros()
                );
                measure(&case, $engine, a, b);
            }};
        }
        paired!("wasmi", interpreted);
        paired!("wasmtime", compiled);
    }
}
