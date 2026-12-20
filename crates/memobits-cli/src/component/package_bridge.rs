//! A caller imports a trampoline before its own memory exists. Once both
//! modules exist, an active element installs the copy adapter in a private
//! single-slot table. Neither guest receives a reference to the other memory.
use super::*;
use memobits_package_abi::{
    FunctionSignature, ParameterAccess, ValueType, PACKAGE_MEMORY_EXPORT, PACKAGE_RELEASE_EXPORT,
    PACKAGE_RESERVE_EXPORT,
};

pub(super) struct Bridge {
    table: u32,
    callee: u32,
    adapter: u32,
}

fn module(c: &mut ComponentBuilder, source: &str) -> Result<u32, String> {
    let bytes = wat::parse_str(source).map_err(|e| e.to_string())?;
    Ok(c.core_module_raw(None, &bytes))
}

fn core_type(ty: &ValueType) -> Result<&'static str, String> {
    use ValueType::*;
    match ty {
        I64 | U64 => Ok("i64"),
        F32 => Ok("f32"),
        F64 => Ok("f64"),
        Unit | Bool | Char | I8 | I16 | I32 | U8 | U16 | U32 | String => Ok("i32"),
        _ if ty.is_owned_aggregate() => Ok("i32"),
        _ => Err("unsupported cross-memory transfer, use internal source or build --core".into()),
    }
}

impl Bridge {
    pub(super) fn prepare(
        c: &mut ComponentBuilder,
        callee: u32,
        name: &str,
        sig: &FunctionSignature,
        interface: &memobits_package_abi::PackageInterface,
    ) -> Result<(u32, Self), String> {
        let mut copies = package_values::Copies::new(interface);
        let mut params = String::new();
        let mut forward = String::new();
        let mut locals = String::new();
        let mut call = String::new();
        let mut cleanup = String::new();
        for (i, param) in sig.parameters.iter().enumerate() {
            if param.access != ParameterAccess::Owned {
                return Err(
                    "unsupported cross-memory reference, use internal source or build --core"
                        .into(),
                );
            }
            params.push_str(&format!(" (param {})", core_type(&param.ty)?));
            forward.push_str(&format!(" local.get {i}"));
            if param.ty.is_owned_aggregate() {
                let size = copies.size(&param.ty)?;
                let id = copies.define(&param.ty)?;
                locals.push_str(&format!(" (local $a{i} i32)"));
                call.push_str(&format!(
                    " local.get {i} i32.const {size} call $cell local.tee $a{i} call $c_src_{id} local.get $a{i}"
                ));
                cleanup.push_str(&format!(" local.get $a{i} call $free_cell"));
            } else {
                call.push_str(&format!(" local.get {i}"));
            }
        }
        match &sig.result {
            Some(ty) if ty.is_owned_aggregate() => {
                let size = copies.size(ty)?;
                let id = copies.define(ty)?;
                let index = sig.parameters.len();
                params.push_str(" (param i32)");
                forward.push_str(&format!(" local.get {index}"));
                locals.push_str(" (local $out i32)");
                call.push_str(&format!(" i32.const {size} call $cell local.tee $out local.get $out i32.const 255 i32.const {size} memory.fill $dst"));
                cleanup.push_str(&format!(" local.get $out local.get {index} call $c_dst_{id} local.get $out call $free_cell"));
            }
            Some(ty) => params.push_str(&format!(" (result {})", core_type(ty)?)),
            None => {}
        }
        let trampoline = module(
            c,
            &format!(
                r#"(module
            (type $sig (func {params}))
            (table (export "slot") 1 1 funcref)
            (func (export "call") (type $sig) {forward} i32.const 0 call_indirect (type $sig)))"#
            ),
        )?;
        let table = c.core_instantiate(None, trampoline, []);
        let func = c.core_alias_export(None, table, "call", ExportKind::Func);
        let imports = |side: &str| {
            format!(
                r#"
            (import "{side}" "{PACKAGE_MEMORY_EXPORT}" (memory ${side} 0))
            (import "{side}" "{PACKAGE_RESERVE_EXPORT}" (func $reserve_{side} (param i32) (result i32)))
            (import "{side}" "{PACKAGE_RELEASE_EXPORT}" (func $release_{side} (param i32)))"#
            )
        };
        let range = |side: &str| {
            format!(
                r#"
            (func $range_{side} (param i32 i32) (local $end i64)
                local.get 0 i64.extend_i32_u local.get 1 i64.extend_i32_u i64.add
                local.tee $end i64.const 4294967295 i64.gt_u if unreachable end
                local.get $end memory.size ${side} i64.extend_i32_u i64.const 16 i64.shl
                i64.gt_u if unreachable end)"#
            )
        };
        // Package export names have already passed identifier validation.
        let adapter = module(
            c,
            &format!(
                r#"(module
            (import "link" "slot" (table 1 1 funcref))
            (import "dst" "{name}" (func $invoke {params}))
            {} {}
            {} {}
            {} {}
            (func $cell (param i32) (result i32) (local $b i32)
                local.get 0 call $reserve_dst local.tee $b i32.eqz if unreachable end
                local.get $b i32.const -9 i32.gt_u if unreachable end
                local.get $b i32.const 8 i32.add)
            (func $free_cell (param i32) local.get 0 i32.const 8 i32.sub call $release_dst)
            (func $bridge {params} {locals} {call} call $invoke {cleanup})
            (elem (i32.const 0) $bridge))"#,
                imports("src"),
                imports("dst"),
                range("src"),
                range("dst"),
                copies.emit("src", "dst"),
                copies.emit("dst", "src")
            ),
        )?;
        Ok((
            func,
            Self {
                table,
                callee,
                adapter,
            },
        ))
    }

    pub(super) fn connect(self, c: &mut ComponentBuilder, caller: u32) {
        c.core_instantiate(
            None,
            self.adapter,
            [
                ("link", ModuleArg::Instance(self.table)),
                ("src", ModuleArg::Instance(caller)),
                ("dst", ModuleArg::Instance(self.callee)),
            ],
        );
    }
}
