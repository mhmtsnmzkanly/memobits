//! Canonical transport for owned lists of public records. Generate a
//! conversion helper per shape, with layout offsets from the record adapter.
use super::{
    abi_helpers::primitive_layout,
    record_adapter::{self, Adapter},
};
use memobits_ir::{Function, Primitive, Program, Type, TypeDefKind};
use memobits_resolve::Resolution;
use std::fmt::Write;

pub(super) fn required(f: &Function, p: &Program) -> bool {
    fn contains(ty: &Type, p: &Program) -> bool {
        match ty {
            Type::Array { element, .. } => contains(element, p),
            Type::Struct(id) => {
                matches!(
                    &p.types[id.0 as usize].kind,
                    TypeDefKind::Struct { fields } if fields.iter().any(|field| contains(&field.ty, p))
                )
            }
            Type::List(_) => memobits_wasm::abi::row_list(p, ty),
            _ => false,
        }
    }
    f.signature.parameters.iter().any(|v| contains(&v.ty, p)) || contains(&f.signature.result, p)
}

fn scalar(p: Primitive) -> &'static str {
    match p {
        Primitive::I64 | Primitive::U64 => "i64",
        Primitive::F32 => "f32",
        Primitive::F64 => "f64",
        _ => "i32",
    }
}

struct Shape {
    ty: Type,
    guest: u32,
    canon: u32,
    flat: Vec<(u32, Primitive)>,
    body: String,
    dense: bool,
}

fn shape(ty: &Type, p: &Program, r: &Resolution, nodes: &mut Vec<Shape>) -> Result<usize, String> {
    // Each direction consumes its source, but the helper code and
    // canonical field offsets depend only on the type.
    if let Some(existing) = nodes.iter().position(|node| &node.ty == ty) {
        return Ok(existing);
    }
    // Only owner-free, padding-free, identical layouts may cross in bulk.
    // Equal sizes alone do not establish identical field offsets.
    let mut dense = true;
    let mut end = 0;
    let mut flat = vec![];
    let mut body = String::new();
    let (guest, canon) = match ty {
        Type::Primitive(k) if *k != Primitive::Unit => {
            let width = primitive_layout(*k).0;
            flat.push((0, *k));
            write!(body,"(if (i32.ne (local.get $mode) (i32.const 2)) (then (memory.copy (local.get $dst) (local.get $src) (i32.const {width}))))").unwrap();
            (width, width)
        }
        Type::Struct(_) => {
            if !record_adapter::is_public(ty, p, r) {
                return Err("Component rows require public record types and fields".into());
            }
            let rec = record_adapter::record_with_resolution(ty, p, r)?;
            for field in &rec.fields {
                let child = shape(&field.ty, p, r, nodes)?;
                let g = field.guest_offset;
                let c = field.canonical_offset;
                dense &= nodes[child].dense && g == c && g == end;
                end = g
                    .checked_add(nodes[child].guest)
                    .ok_or("row layout overflow")?;
                flat.extend(nodes[child].flat.iter().map(|(off, k)| (c + off, *k)));
                write!(body,"(call $convert{child} (local.get $mode)
                  (i32.add (local.get $src) (select (i32.const {g}) (i32.const {c}) (i32.eq (local.get $mode) (i32.const 1))))
                  (i32.add (local.get $dst) (select (i32.const {c}) (i32.const {g}) (local.get $mode))))").unwrap();
            }
            dense &= end == rec.size && end == rec.canonical_size;
            (rec.size, rec.canonical_size)
        }
        Type::List(_) | Type::String => {
            let element = match ty {
                Type::List(t) => t.as_ref(),
                _ => &Type::Primitive(Primitive::U8),
            };
            let child = shape(element, p, r, nodes)?;
            dense = false;
            let visit = if nodes[child].dense {
                "(if (i32.ne (local.get $mode) (i32.const 2)) (then (memory.copy (local.get $to) (local.get $from) (local.get $bytes))))".to_string()
            } else {
                format!(
                    "(block (loop
                    (br_if 1 (i32.eqz (local.get $n)))
                    (call $convert{child} (local.get $mode) (local.get $from) (local.get $to))
                    (local.set $from (i32.add (local.get $from) (local.get $in)))
                    (local.set $to (i32.add (local.get $to) (local.get $out)))
                    (local.set $n (i32.sub (local.get $n) (i32.const 1))) (br 0)))"
                )
            };
            body = include_str!("row_sequence.wat")
                .replace("GUEST", &nodes[child].guest.to_string())
                .replace("CANON", &nodes[child].canon.to_string())
                .replace("VISIT", &visit);
            flat.extend([(0, Primitive::U32), (4, Primitive::U32)]);
            (12, 8)
        }
        _ => {
            return Err(
                "Component row signatures support scalars, strings, records and lists".into(),
            )
        }
    };
    nodes.push(Shape {
        ty: ty.clone(),
        guest,
        canon,
        flat,
        body,
        dense,
    });
    Ok(nodes.len() - 1)
}

pub(super) fn encode(f: &Function, p: &Program, r: &Resolution) -> Result<Adapter, String> {
    let mut nodes = vec![];
    let mut guest_sig = String::new();
    let mut params = String::new();
    let mut locals = String::new();
    let mut prepare = String::new();
    let mut args = String::new();
    let mut cleanup = String::new();
    let mut index = 0;
    let mut realloc = false;
    for (i, param) in f.signature.parameters.iter().enumerate() {
        if let Type::Primitive(k) = param.ty {
            let t = scalar(k);
            write!(guest_sig, "(param {t})").unwrap();
            write!(params, "(param {t})").unwrap();
            write!(args, "(local.get {index})").unwrap();
            index += 1;
            continue;
        }
        realloc = true;
        let id = shape(&param.ty, p, r, &mut nodes)?;
        let node = &nodes[id];
        guest_sig.push_str("(param i32)");
        write!(locals, "(local $g{i} i32)").unwrap();
        write!(prepare,"(local.set $g{i} (call $alloc (i32.const {}))) (local.set $c (call $alloc (i32.const {})))",node.guest,node.canon).unwrap();
        for (offset, k) in &node.flat {
            let t = scalar(*k);
            let suffix = match primitive_layout(*k).0 {
                1 => "8",
                2 => "16",
                _ => "",
            };
            write!(params, "(param {t})").unwrap();
            write!(
                prepare,
                "({t}.store{suffix} offset={offset} (local.get $c) (local.get {index}))"
            )
            .unwrap();
            index += 1;
        }
        write!(prepare,"(call $convert{id} (i32.const 0) (local.get $c) (local.get $g{i})) (call $free (local.get $c))").unwrap();
        write!(args, "(local.get $g{i})").unwrap();
        write!(cleanup, "(call $free (local.get $g{i}))").unwrap();
    }
    let mut post = String::new();
    let mut result = String::new();
    match f.signature.result.as_ref() {
        Type::Primitive(Primitive::Unit) => {}
        Type::Primitive(k) => {
            result = format!("(result {})", scalar(*k));
            guest_sig.push_str(&result);
        }
        ty => {
            let id = shape(ty, p, r, &mut nodes)?;
            let node = &nodes[id];
            if node.flat.len() < 2 {
                return Err("row adapter requires a multi-value aggregate result".into());
            }
            guest_sig.push_str("(param i32)");
            result.push_str("(result i32)");
            locals.push_str("(local $out i32)");
            write!(
                prepare,
                "(local.set $out (call $alloc (i32.const {})))",
                node.guest
            )
            .unwrap();
            args.push_str("(local.get $out)");
            write!(cleanup,"(local.set $c (call $alloc (i32.const {}))) (call $convert{id} (i32.const 1) (local.get $out) (local.get $c)) (call $free (local.get $out)) (local.get $c)",node.canon).unwrap();
            post = format!(
                r#"(func (export "post-return") (param i32) (call $convert{id} (i32.const 2) (local.get 0) (i32.const 0)) (call $free (local.get 0)))"#
            );
        }
    }
    let mut wat = format!(
        r#"(module (import "inner" "main" (func $guest {guest_sig}))
        {}
        (func (export "main") {params} {result} (local $c i32) {locals}
            {prepare} (call $guest {args}) {cleanup}) {post}"#,
        include_str!("rows.wat")
    );
    for (id, node) in nodes.iter().enumerate() {
        writeln!(
            wat,
            "(func $convert{id} (param $mode i32) (param $src i32) (param $dst i32)\n{}\n)",
            node.body
        )
        .unwrap();
    }
    wat.push(')');
    Ok(Adapter {
        bytes: wat::parse_str(&wat).map_err(|e| e.to_string())?,
        post_return: !post.is_empty(),
        realloc,
    })
}
