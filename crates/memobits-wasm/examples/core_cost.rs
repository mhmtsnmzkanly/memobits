//! Static instruction census for trusted benchmark artifacts.
use std::{env, fs};
use wasmparser::{FunctionBody, Operator, Parser, Payload, Validator};

#[derive(Default, Debug, PartialEq)]
struct Counts {
    locals: u64,
    calls: usize,
    indirect: usize,
    branches: usize,
    loads: usize,
    stores: usize,
    copies: usize,
    fills: usize,
}

fn count(body: &FunctionBody<'_>) -> wasmparser::Result<Counts> {
    use Operator::*;
    let mut c = Counts::default();
    for local in body.get_locals_reader()? {
        c.locals += u64::from(local?.0);
    }
    for op in body.get_operators_reader()? {
        match op? {
            Call { .. } | ReturnCall { .. } => c.calls += 1,
            CallIndirect { .. }
            | ReturnCallIndirect { .. }
            | CallRef { .. }
            | ReturnCallRef { .. } => c.indirect += 1,
            Br { .. } | BrIf { .. } | BrTable { .. } | If { .. } => c.branches += 1,
            I32Load { .. }
            | I64Load { .. }
            | F32Load { .. }
            | F64Load { .. }
            | I32Load8S { .. }
            | I32Load8U { .. }
            | I32Load16S { .. }
            | I32Load16U { .. }
            | I64Load8S { .. }
            | I64Load8U { .. }
            | I64Load16S { .. }
            | I64Load16U { .. }
            | I64Load32S { .. }
            | I64Load32U { .. } => c.loads += 1,
            I32Store { .. }
            | I64Store { .. }
            | F32Store { .. }
            | F64Store { .. }
            | I32Store8 { .. }
            | I32Store16 { .. }
            | I64Store8 { .. }
            | I64Store16 { .. }
            | I64Store32 { .. } => c.stores += 1,
            MemoryCopy { .. } => c.copies += 1,
            MemoryFill { .. } => c.fills += 1,
            _ => {}
        }
    }
    Ok(c)
}

fn census(bytes: &[u8]) -> wasmparser::Result<Vec<(usize, usize, Counts)>> {
    Validator::new().validate_all(bytes)?;
    let mut index = 0;
    let mut rows = Vec::new();
    for payload in Parser::new(0).parse_all(bytes) {
        match payload? {
            Payload::ImportSection(imports) => {
                for import in imports.into_imports() {
                    if matches!(
                        import?.ty,
                        wasmparser::TypeRef::Func(_) | wasmparser::TypeRef::FuncExact(_)
                    ) {
                        index += 1;
                    }
                }
            }
            Payload::CodeSectionEntry(body) => {
                rows.push((index, body.as_bytes().len(), count(&body)?));
                index += 1;
            }
            _ => {}
        }
    }
    Ok(rows)
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let data = fs::read(env::args_os().nth(1).ok_or("supply a Core module")?)?;
    if !Parser::is_core_wasm(&data) {
        return Err("expected Core Wasm".into());
    }
    let rows = census(&data)?;
    println!("index,body_bytes,locals,direct,indirect,branches,scalar_loads,scalar_stores,memory_copy,memory_fill");
    for (i, size, c) in rows {
        println!(
            "{i},{size},{},{},{},{},{},{},{},{}",
            c.locals, c.calls, c.indirect, c.branches, c.loads, c.stores, c.copies, c.fills
        );
    }
    Ok(())
}

#[test]
fn counts_sites_once_and_offsets_imports() {
    let data = wat::parse_str(
        r#"(module
      (import "h" "a" (func))
      (memory 1)
      (func (local i32 i32)
        call 0
        i32.const 0 i32.const 0 i32.load8_u i32.store
        i32.const 0 i32.const 1 i32.const 2 memory.copy
        i32.const 1 if nop end))"#,
    )
    .unwrap();
    let rows = census(&data).unwrap();
    assert_eq!(rows.len(), 1);
    assert_eq!(rows[0].0, 1);
    assert_eq!(
        rows[0].2,
        Counts {
            locals: 2,
            calls: 1,
            branches: 1,
            loads: 1,
            stores: 1,
            copies: 1,
            ..Counts::default()
        }
    );
    assert!(census(&data[..data.len() - 1]).is_err());
}
