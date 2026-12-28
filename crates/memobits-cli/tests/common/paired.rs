use memobits_entry_abi::{
    Family, Metadata, Scalar, ENTRY_EXPORT, MEMORY_EXPORT, RESULT_ALIGNMENT, SECTION,
};
use std::time::Instant;

pub(super) fn metadata(bytes: &[u8]) -> Metadata<'_> {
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

pub(super) fn check(meta: Metadata<'_>, (address, size): (i32, i32), data: &[u8]) {
    let address = address as u32;
    assert!(address >= RESULT_ALIGNMENT && address.is_multiple_of(RESULT_ALIGNMENT));
    assert_eq!(size as u32, meta.size);
    let result = &data[address as usize..address.checked_add(meta.size).unwrap() as usize];
    assert_eq!(result[0], 0, "expected Ok");
    let start = meta.payload_offset as usize;
    assert_eq!(&result[start..start + 4], &42i32.to_le_bytes());
}

pub(super) fn interpreted(bytes: &[u8]) -> (u64, impl FnMut() -> u128 + '_) {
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
