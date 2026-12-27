//! Instance-local signatures. No package type names, fields or transferable
//! record layouts are published for private guest owners.
use super::errors::{CliError, CliResult};
use memobits_ir::{Access, FunctionId, Primitive, Program, Type};
use serde_json::{json, Value};
use std::collections::BTreeMap;
use wasm_encoder::{Encode, Section};

pub(super) fn attach(
    mut bytes: Vec<u8>,
    program: &Program,
    exports: &BTreeMap<String, FunctionId>,
) -> CliResult<Vec<u8>> {
    for part in wasmparser::Parser::new(0).parse_all(&bytes) {
        if matches!(
            part.map_err(|e| CliError::export(e.to_string()))?,
            wasmparser::Payload::ImportSection(_)
        ) {
            return Err(CliError::export(
                "sessions require an import-free Core library",
            ));
        }
    }
    let extents = memobits_wasm::session_extents(program).map_err(CliError::export)?;
    fn describe(ty: &Type, extents: &[(u32, u32)]) -> CliResult<Value> {
        Ok(match ty {
            Type::Primitive(Primitive::Unit) => Value::Null,
            Type::Primitive(Primitive::U8) => json!("u8"),
            Type::Primitive(Primitive::U32) => json!("u32"),
            Type::Primitive(Primitive::I32) => json!("i32"),
            Type::Primitive(Primitive::F32) => json!("f32"),
            Type::Primitive(Primitive::F64) => json!("f64"),
            Type::List(inner) => json!({"list":describe(inner,extents)?}),
            Type::Array { element, len } => {
                json!({"array":{"element":describe(element,extents)?, "length":len}})
            }
            Type::Struct(id) => {
                let (size, align) = extents[id.0 as usize];
                json!({"owner":id.0,"size":size,"align":align})
            }
            _ => return Err(CliError::export("unsupported session value")),
        })
    }
    let mut functions = vec![];
    for (alias, id) in exports {
        let sig = &program.functions[id.0 as usize].signature;
        let mut parameters = vec![];
        for p in &sig.parameters {
            let access = match p.access {
                Access::Owned => "owned",
                Access::Borrow => "borrow",
                Access::Share => "share",
            };
            parameters.push(json!({"access":access,"ty":describe(&p.ty,&extents)?}));
        }
        functions.push(json!({"alias":alias,"signature":{"parameters":parameters,"result":describe(&sig.result,&extents)?}}));
    }
    let data = json!({"format_version":1,"exports": functions}).to_string();
    let section = wasm_encoder::CustomSection {
        name: "memobits.session.interface".into(),
        data: data.as_bytes().into(),
    };
    bytes.push(section.id());
    section.encode(&mut bytes);
    Ok(bytes)
}
