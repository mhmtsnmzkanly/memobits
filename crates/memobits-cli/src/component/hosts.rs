//! Lower host interfaces before instantiating the guest. The memory owner
//! supplies only the destination chosen by the guest for this transfer.
use super::*;
use memobits_runner::wit::{self, Operation, ValueType};
use wasm_encoder::{CanonicalOption, InstanceType};
use wasmparser::{Parser, Payload, TypeRef};

struct Memory {
    instance: u32,
    index: u32,
    realloc: u32,
    min: u64,
    max: u64,
}

impl Memory {
    fn new(c: &mut ComponentBuilder, ty: wasmparser::MemoryType) -> Result<Self, String> {
        let min = ty.initial;
        let max = ty.maximum.ok_or("missing guest memory maximum")?;
        let source = format!(
            r#"(module
            (memory (export "memory") {min} {max})
            (global $ptr (mut i32) (i32.const 0))
            (global $limit (mut i32) (i32.const 0))
            (func (export "prepare") (param i32 i32)
                local.get 0 global.set $ptr local.get 1 global.set $limit)
            (func (export "realloc") (param i32 i32 i32 i32) (result i32)
                local.get 0 local.get 1 i32.or if unreachable end
                local.get 3 global.get $limit i32.gt_u if unreachable end
                global.get $ptr))"#
        );
        let module = c.core_module_raw(None, &wat::parse_str(source).map_err(|e| e.to_string())?);
        let instance = c.core_instantiate(None, module, []);
        let index = c.core_alias_export(None, instance, "memory", ExportKind::Memory);
        let realloc = c.core_alias_export(None, instance, "realloc", ExportKind::Func);
        Ok(Self {
            instance,
            index,
            realloc,
            min,
            max,
        })
    }

    fn adapter(
        &self,
        c: &mut ComponentBuilder,
        op: &Operation,
        lowered: u32,
    ) -> Result<u32, String> {
        // Canonical results use the first 12 bytes of the reserved 16-byte
        // prefix. No guest code runs while the host owns the transfer slot.
        let buffer = matches!(op.result, Some(ValueType::Bytes | ValueType::Line));
        let prefix = if buffer { 0 } else { op.core_arity() - 2 };
        let params = " i32".repeat(prefix + 2);
        let args = (0..prefix)
            .map(|i| format!("local.get {i} "))
            .collect::<String>();
        let result = if buffer { "(result i32)" } else { "" };
        let push = if buffer { "local.get 1" } else { &args };
        let param_types = " i32".repeat(if buffer { 2 } else { prefix + 1 });
        let finish = match op.result {
            Some(ValueType::Line) => {
                "i32.const 0 i32.load8_u if (result i32) i32.const 8 i32.load else i32.const -1 end"
            }
            Some(ValueType::Bytes) => "i32.const 4 i32.load",
            _ => "i32.const 4 i32.load local.get $len i32.ne if unreachable end",
        };
        let end = prefix + 1;
        let min = self.min;
        let max = self.max;
        let source = format!(
            r#"(module
            (import "slot" "memory" (memory {min} {max}))
            (import "slot" "prepare" (func $prepare (param i32 i32)))
            (import "host" "invoke" (func $invoke (param {param_types})))
            (func (export "call") (param {params}) {result} (local $len i32)
                local.get {prefix} local.get {end} local.tee $len call $prepare
                {push} i32.const 0 call $invoke {finish}))"#
        );
        let module = c.core_module_raw(None, &wat::parse_str(source).map_err(|e| e.to_string())?);
        let host = c.core_instantiate_exports(None, [("invoke", ExportKind::Func, lowered)]);
        let instance = c.core_instantiate(
            None,
            module,
            [
                ("slot", ModuleArg::Instance(self.instance)),
                ("host", ModuleArg::Instance(host)),
            ],
        );
        Ok(c.core_alias_export(None, instance, "call", ExportKind::Func))
    }
}

fn value(ty: ValueType, interface: &mut InstanceType) -> ComponentValType {
    use PrimitiveValType as P;
    ComponentValType::Primitive(match ty {
        ValueType::U32 => P::U32,
        ValueType::S32 => P::S32,
        ValueType::S64 => P::S64,
        ValueType::Text => P::String,
        ValueType::Bytes | ValueType::Line => {
            let index = interface.type_count();
            interface.ty().defined_type().list(P::U8);
            if ty == ValueType::Line {
                interface
                    .ty()
                    .defined_type()
                    .option(ComponentValType::Type(index));
                return ComponentValType::Type(index + 1);
            }
            return ComponentValType::Type(index);
        }
    })
}

#[derive(Default)]
pub(super) struct Interfaces {
    pub operations: BTreeMap<&'static str, BTreeMap<&'static str, &'static Operation>>,
    instances: BTreeMap<&'static str, u32>,
}

pub(super) fn instantiate<'a>(
    shared: &mut Interfaces,
    c: &mut ComponentBuilder,
    core: &'a [u8],
    mut arguments: Vec<(&'a str, ModuleArg)>,
) -> Result<u32, String> {
    let module = c.core_module_raw(None, core);
    let mut imports_by_module = BTreeMap::<&str, BTreeMap<&str, &Operation>>::new();
    let mut memory = None;
    let mut types = Vec::new();
    let mut callbacks = BTreeMap::new();
    for payload in Parser::new(0).parse_all(core) {
        match payload.map_err(|e| e.to_string())? {
            Payload::TypeSection(section) => {
                for ty in section.into_iter_err_on_gc_types() {
                    types.push(ty.map_err(|e| e.to_string())?);
                }
            }
            Payload::ImportSection(imports) => {
                for import in imports.into_imports() {
                    let import = import.map_err(|e| e.to_string())?;
                    if import.module.starts_with("memobits:package:") {
                        continue;
                    }
                    if let ("memobits:adapter", "memory", TypeRef::Memory(ty)) =
                        (import.module, import.name, import.ty)
                    {
                        let slot = Memory::new(c, ty)?;
                        arguments.push((import.module, ModuleArg::Instance(slot.instance)));
                        memory = Some(slot);
                        continue;
                    }
                    let TypeRef::Func(index) = import.ty else {
                        return Err("unsupported component host import".into());
                    };
                    if import.module == "memobits:custom" && import.name != "granted" {
                        callbacks.insert(
                            import.name,
                            types
                                .get(index as usize)
                                .ok_or("missing callback signature")?
                                .clone(),
                        );
                        imports_by_module.entry(import.module).or_default();
                        continue;
                    }
                    let op = wit::from_core(import.module, import.name).ok_or_else(|| {
                        format!(
                            "unsupported component host import '{}.{}'",
                            import.module, import.name
                        )
                    })?;
                    if imports_by_module
                        .entry(op.module)
                        .or_default()
                        .insert(op.name, op)
                        .is_some()
                    {
                        return Err("duplicate component host import".into());
                    }
                }
            }
            _ => {}
        }
    }
    for (name, imports) in imports_by_module {
        let mut interface = InstanceType::new();
        for op in shared
            .operations
            .get(name)
            .into_iter()
            .flat_map(|ops| ops.values())
        {
            let params = op
                .parameters()
                .map(|(n, t)| (n, value(t, &mut interface)))
                .collect::<Vec<_>>();
            let result = op.result.map(|t| value(t, &mut interface));
            let index = interface.type_count();
            interface.ty().function().params(params).result(result);
            interface.export(op.member, ComponentTypeRef::Func(index));
        }
        let custom = name == "memobits:custom";
        let interface_name = if custom {
            wit::CUSTOM_INTERFACE
        } else {
            imports.first_key_value().unwrap().1.interface
        };
        let mut members = Vec::new();
        if custom {
            for (&raw, ty) in &callbacks {
                let member = wit::callback_name(raw);
                let params = ty
                    .params()
                    .iter()
                    .enumerate()
                    .map(|(i, ty)| Ok((format!("arg{i}"), callback_type(*ty)?)))
                    .collect::<Result<Vec<_>, String>>()?;
                let result = ty
                    .results()
                    .first()
                    .copied()
                    .map(callback_type)
                    .transpose()?;
                let index = interface.type_count();
                interface
                    .ty()
                    .function()
                    .params(params.iter().map(|(name, ty)| (name.as_str(), *ty)))
                    .result(result);
                interface.export(&member, ComponentTypeRef::Func(index));
                members.push((raw, member));
            }
        }
        let host = *shared.instances.entry(interface_name).or_insert_with(|| {
            let ty = c.type_instance(None, &interface);
            c.import(interface_name, ComponentTypeRef::Instance(ty))
        });
        let mut lowered = Vec::new();
        for op in imports.values() {
            let func = c.alias_export(host, op.member, ComponentExportKind::Func);
            let mut options = Vec::new();
            if op.memory() {
                let slot = memory.as_ref().ok_or("missing host adapter memory")?;
                options.push(CanonicalOption::Memory(slot.index));
                if op.indirect() {
                    options.push(CanonicalOption::Realloc(slot.realloc));
                }
            }
            let mut index = c.lower_func(None, func, options);
            if op.indirect() {
                index = memory.as_ref().unwrap().adapter(c, op, index)?;
            }
            lowered.push((op.name, ExportKind::Func, index));
        }
        for (raw, member) in members {
            let func = c.alias_export(host, &member, ComponentExportKind::Func);
            lowered.push((raw, ExportKind::Func, c.lower_func(None, func, [])));
        }
        arguments.push((
            name,
            ModuleArg::Instance(c.core_instantiate_exports(None, lowered)),
        ));
    }
    Ok(c.core_instantiate(None, module, arguments))
}

fn callback_type(ty: wasmparser::ValType) -> Result<ComponentValType, String> {
    use wasmparser::ValType::*;
    Ok(ComponentValType::Primitive(match ty {
        I32 => PrimitiveValType::S32,
        I64 => PrimitiveValType::S64,
        F32 => PrimitiveValType::F32,
        F64 => PrimitiveValType::F64,
        _ => return Err("unsupported custom callback type".into()),
    }))
}
