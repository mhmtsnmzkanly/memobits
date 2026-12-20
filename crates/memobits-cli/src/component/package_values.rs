//! Generate a pair of memory-specific copy functions from the validated
//! package layout. Copy only active fields and live elements, never padding.
use memobits_package_abi::{value_storage_size, PackageInterface, ValueType};

pub(super) struct Copies<'a> {
    interface: &'a PackageInterface,
    functions: Vec<(ValueType, String)>,
}

impl<'a> Copies<'a> {
    pub(super) fn new(interface: &'a PackageInterface) -> Self {
        Self {
            interface,
            functions: Vec::new(),
        }
    }

    pub(super) fn size(&self, ty: &ValueType) -> Result<u32, String> {
        value_storage_size(ty, &self.interface.types, &self.interface.enums)
    }

    pub(super) fn emit(&self, from: &str, to: &str) -> String {
        self.functions
            .iter()
            .map(|(_, s)| s.replace("FROM", from).replace("TO", to))
            .collect()
    }

    fn field(&mut self, offset: u32, ty: &ValueType) -> Result<String, String> {
        let id = self.define(ty)?;
        Ok(format!(" local.get $a i32.const {offset} i32.add local.get $b i32.const {offset} i32.add call $c_FROM_{id}"))
    }

    pub(super) fn define(&mut self, ty: &ValueType) -> Result<usize, String> {
        if let Some(i) = self.functions.iter().position(|(t, _)| t == ty) {
            return Ok(i);
        }
        let id = self.functions.len();
        self.functions.push((ty.clone(), String::new()));
        let size = self.size(ty)?;
        let body = match ty {
            ValueType::String => {
                self.functions[id].1 = include_str!("package_copy.wat")
                    .replace("$copy_FROM", &format!("$c_FROM_{id}"));
                return Ok(id);
            }
            ValueType::Record { module, name } => {
                let record = self
                    .interface
                    .types
                    .iter()
                    .find(|t| &t.module == module && &t.name == name)
                    .ok_or("missing record")?;
                let mut body = String::new();
                for field in &record.fields {
                    body.push_str(&self.field(field.offset, &field.ty)?);
                }
                body
            }
            ValueType::Enum { module, name } => {
                let en = self
                    .interface
                    .enums
                    .iter()
                    .find(|t| &t.module == module && &t.name == name)
                    .ok_or("missing enum")?;
                let load = match en.tag_size {
                    1 => "i32.load8_u",
                    2 => "i32.load16_u",
                    4 => "i32.load",
                    _ => return Err("invalid enum tag size".into()),
                };
                let mut body = format!("local.get $a {load} $FROM local.tee $tag i32.const {} i32.ge_u if unreachable end
                    local.get $b local.get $a i32.const {} memory.copy $TO $FROM",en.variants.len(),en.tag_size);
                for (index, variant) in en.variants.iter().enumerate() {
                    if variant.fields.is_empty() {
                        continue;
                    }
                    body.push_str(&format!(" local.get $tag i32.const {index} i32.eq if"));
                    for field in &variant.fields {
                        body.push_str(&self.field(field.offset, &field.ty)?);
                    }
                    body.push_str(" end");
                }
                body
            }
            ValueType::List(element) | ValueType::Array { element, .. } => {
                let stride = self.size(element)?;
                if stride == 0 {
                    return Err("zero-sized package element".into());
                }
                let transfer = if element.is_owned_aggregate() {
                    let child = self.define(element)?;
                    format!("block $done loop $next
                        local.get $i local.get $bytes i32.ge_u br_if $done
                        local.get $p local.get $i i32.add local.get $q local.get $i i32.add call $c_FROM_{child}
                        local.get $i i32.const {stride} i32.add local.set $i br $next end end")
                } else {
                    "local.get $q local.get $p local.get $bytes memory.copy $TO $FROM".into()
                };
                if matches!(ty, ValueType::List(_)) {
                    include_str!("package_list.wat")
                        .replace("STRIDE", &stride.to_string())
                        .replace("TRANSFER", &transfer)
                } else {
                    format!("local.get $a local.set $p local.get $b local.set $q i32.const {size} local.set $bytes {transfer}")
                }
            }
            _ if !ty.is_owned_aggregate()
                && !matches!(ty, ValueType::BorrowedStringOptionField { .. }) =>
            {
                format!("local.get $b local.get $a i32.const {size} memory.copy $TO $FROM")
            }
            _ => {
                return Err(
                    "unsupported cross-memory view, use internal source or build --core".into(),
                )
            }
        };
        self.functions[id].1 = format!(
            "(func $c_FROM_{id} (param $a i32) (param $b i32)
            (local $tag i32) (local $i i32) (local $p i32) (local $q i32)
            (local $bytes i32) (local $len i32) (local $old i32) (local $new i32)
            local.get $a i32.const {size} call $range_FROM
            local.get $b i32.const {size} call $range_TO
            {body})"
        );
        Ok(id)
    }
}
