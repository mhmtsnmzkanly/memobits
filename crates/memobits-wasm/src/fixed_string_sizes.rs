//! Conservative allocation requests for statically known String operations.

use std::collections::HashMap;

use memobits_ir::{
    BinaryOp, Constant, Function, InstructionKind, Operand, Program, Source, UnaryOp, ValueId,
};

#[derive(Clone, Debug)]
struct StringFact<'a> {
    len: u32,
    /// Present only when the exact UTF-8 contents are known.
    bytes: Option<&'a [u8]>,
}

#[derive(Clone, Copy)]
struct IntFact(u64);

/// Return payload byte requests for known allocations in the selected functions.
/// Unknown operations and invalid or unprovable slice ranges are omitted.
pub(super) fn requests(program: &Program, functions: &[u32]) -> Vec<u64> {
    let mut requests = Vec::new();
    for &id in functions {
        if let Some(function) = program.functions.get(id as usize) {
            requests.extend(function_requests(function));
        }
    }
    requests
}

fn function_requests(function: &Function) -> Vec<u64> {
    let mut requests = Vec::new();
    let mut strings = HashMap::<ValueId, StringFact>::new();
    let mut integers = HashMap::<ValueId, IntFact>::new();
    let mut locals_string = HashMap::new();
    let mut locals_integer = HashMap::new();
    let mut value_roots = HashMap::new();

    for block in &function.blocks {
        // Locals may be assigned along mutually exclusive control-flow paths.
        // Without CFG dataflow, do not carry local facts over a block edge.
        locals_string.clear();
        locals_integer.clear();
        for instruction in &block.instructions {
            let output = instruction.output;
            match &instruction.kind {
                InstructionKind::Constant(Constant::String(text)) => {
                    if let Some(value) = output {
                        strings.insert(value, string_fact(text));
                    }
                }
                InstructionKind::Constant(Constant::Integer(text)) => {
                    if let (Some(value), Some(integer)) = (output, parse_integer(text)) {
                        integers.insert(value, IntFact(integer));
                    }
                }
                InstructionKind::Borrow { owner, .. } => {
                    if let Some(value) = output {
                        if let Some(fact) = string_fact_for(owner, &strings, &locals_string) {
                            strings.insert(value, fact);
                        }
                        let root = match owner.source {
                            Source::Local(local) => Some(local),
                            Source::Value(source) => value_roots.get(&source).copied(),
                            Source::Function(_) => None,
                        };
                        if let Some(root) = root {
                            value_roots.insert(value, root);
                        }
                    }
                }
                InstructionKind::Assign { target, value, .. } => {
                    if let Some(fact) = string_fact_for(value, &strings, &locals_string) {
                        locals_string.insert(*target, fact);
                    } else {
                        locals_string.remove(target);
                    }
                    if let Some(fact) = integer_fact_for(value, &integers, &locals_integer) {
                        locals_integer.insert(*target, fact);
                    } else {
                        locals_integer.remove(target);
                    }
                }
                InstructionKind::Copy { source } => {
                    if let Some(value) = output {
                        if let Some(fact) = string_fact_for(source, &strings, &locals_string) {
                            strings.insert(value, fact);
                        }
                        if let Some(fact) = integer_fact_for(source, &integers, &locals_integer) {
                            integers.insert(value, fact);
                        }
                    }
                }
                InstructionKind::Unary { op, operand } => {
                    if let (Some(value), Some(IntFact(input))) = (
                        output,
                        integer_fact_for(operand, &integers, &locals_integer),
                    ) {
                        let folded = match op {
                            UnaryOp::Plus => Some(input),
                            UnaryOp::Negate => 0u64.checked_sub(input),
                            _ => None,
                        };
                        if let Some(folded) = folded {
                            integers.insert(value, IntFact(folded));
                        }
                    }
                }
                InstructionKind::Binary { op, left, right } => {
                    let (Some(value), Some(IntFact(lhs)), Some(IntFact(rhs))) = (
                        output,
                        integer_fact_for(left, &integers, &locals_integer),
                        integer_fact_for(right, &integers, &locals_integer),
                    ) else {
                        continue;
                    };
                    let folded = match op {
                        BinaryOp::Add => lhs.checked_add(rhs),
                        BinaryOp::Subtract => lhs.checked_sub(rhs),
                        BinaryOp::Multiply => lhs.checked_mul(rhs),
                        _ => None,
                    };
                    if let Some(folded) = folded {
                        integers.insert(value, IntFact(folded));
                    }
                }
                InstructionKind::InitConcatString {
                    target,
                    strings: parts,
                } => {
                    let (Some(left), Some(right)) = (
                        string_fact_for(&parts[0], &strings, &locals_string),
                        string_fact_for(&parts[1], &strings, &locals_string),
                    ) else {
                        continue;
                    };
                    if let Some(total) = left.len.checked_add(right.len) {
                        requests.push(u64::from(total));
                        // Do not materialize concatenated contents: only the
                        // length is needed for subsequent known allocations.
                        locals_string.insert(
                            *target,
                            StringFact {
                                len: total,
                                bytes: None,
                            },
                        );
                    }
                }
                InstructionKind::AppendString { owner, suffix } => {
                    let root = match owner.source {
                        Source::Local(local) => Some(local),
                        Source::Value(value) => value_roots.get(&value).copied(),
                        Source::Function(_) => None,
                    };
                    let Some(root) = root else { continue };
                    let (Some(old), Some(extra)) = (
                        locals_string.get(&root).cloned(),
                        string_fact_for(suffix, &strings, &locals_string),
                    ) else {
                        locals_string.remove(&root);
                        continue;
                    };
                    if let Some(total) = old.len.checked_add(extra.len) {
                        // Append doubles capacity when it can, then retries
                        // with the exact length. Budget for the geometric try.
                        requests.push(u64::from(total).saturating_mul(2));
                        locals_string.insert(
                            root,
                            StringFact {
                                len: total,
                                bytes: None,
                            },
                        );
                    } else {
                        locals_string.remove(&root);
                    }
                }
                InstructionKind::Store { reference, .. } => {
                    if let Source::Value(value) = reference.source {
                        if let Some(root) = value_roots.get(&value) {
                            locals_string.remove(root);
                        }
                    }
                }
                InstructionKind::StringLen { source } => {
                    if let (Some(value), Some(fact)) =
                        (output, string_fact_for(source, &strings, &locals_string))
                    {
                        integers.insert(value, IntFact(u64::from(fact.len)));
                    }
                }
                InstructionKind::StringSlice { source, start, end } => {
                    let (Some(source_fact), Some(IntFact(start)), Some(IntFact(end)), Some(value)) = (
                        string_fact_for(source, &strings, &locals_string),
                        integer_fact_for(start, &integers, &locals_integer),
                        integer_fact_for(end, &integers, &locals_integer),
                        output,
                    ) else {
                        continue;
                    };
                    let (Ok(start), Ok(end)) = (u32::try_from(start), u32::try_from(end)) else {
                        continue;
                    };
                    if start > end || end > source_fact.len {
                        continue;
                    }
                    let Some(bytes) = source_fact.bytes else {
                        continue;
                    };
                    let (Some(start_ix), Some(end_ix)) =
                        (usize::try_from(start).ok(), usize::try_from(end).ok())
                    else {
                        continue;
                    };
                    let Some(slice) = bytes.get(start_ix..end_ix) else {
                        continue;
                    };
                    let Ok(text) = std::str::from_utf8(bytes) else {
                        continue;
                    };
                    if !text.is_char_boundary(start_ix) || !text.is_char_boundary(end_ix) {
                        continue;
                    }
                    requests.push(u64::from(end - start));
                    strings.insert(value, string_fact_bytes(slice));
                }
                InstructionKind::ValidateUtf8 {
                    source,
                    length,
                    construct_string: true,
                } => {
                    let (Some(IntFact(length)), Some(value), Some(max)) = (
                        integer_fact_for(length, &integers, &locals_integer),
                        output,
                        array_reference_len(function, source),
                    ) else {
                        continue;
                    };
                    if let Ok(length) = u32::try_from(length) {
                        if length <= max {
                            requests.push(u64::from(length));
                            let _ = value;
                        }
                    }
                }
                _ => {}
            }
        }
    }
    requests
}

fn string_fact(text: &str) -> StringFact<'_> {
    string_fact_bytes(text.as_bytes())
}

fn string_fact_bytes(bytes: &[u8]) -> StringFact<'_> {
    StringFact {
        len: u32::try_from(bytes.len()).unwrap_or(u32::MAX),
        bytes: Some(bytes),
    }
}

fn string_fact_for<'a>(
    operand: &Operand,
    values: &HashMap<ValueId, StringFact<'a>>,
    locals: &HashMap<memobits_ir::LocalId, StringFact<'a>>,
) -> Option<StringFact<'a>> {
    match operand.source {
        Source::Value(value) => values.get(&value).cloned(),
        Source::Local(local) => locals.get(&local).cloned(),
        Source::Function(_) => None,
    }
}

fn integer_fact_for(
    operand: &Operand,
    values: &HashMap<ValueId, IntFact>,
    locals: &HashMap<memobits_ir::LocalId, IntFact>,
) -> Option<IntFact> {
    match operand.source {
        Source::Value(value) => values.get(&value).copied(),
        Source::Local(local) => locals.get(&local).copied(),
        Source::Function(_) => None,
    }
}

fn array_reference_len(function: &Function, operand: &Operand) -> Option<u32> {
    let ty = match operand.source {
        Source::Value(value) => function.values.get(value.0 as usize)?,
        Source::Local(local) => &function.locals.get(local.0 as usize)?.ty,
        Source::Function(_) => return None,
    };
    let memobits_ir::Type::Reference { inner, .. } = ty else {
        return None;
    };
    let memobits_ir::Type::Array { len, .. } = inner.as_ref() else {
        return None;
    };
    Some(*len)
}

fn parse_integer(text: &str) -> Option<u64> {
    let digits = text.replace('_', "");
    if let Some(hex) = digits.strip_prefix("0x") {
        u64::from_str_radix(hex, 16).ok()
    } else if let Some(binary) = digits.strip_prefix("0b") {
        u64::from_str_radix(binary, 2).ok()
    } else {
        digits.parse().ok()
    }
}
