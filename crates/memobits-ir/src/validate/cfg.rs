use crate::ids::{BlockId, FunctionId};
use crate::inst::{Edge, Terminator, TerminatorKind};
use crate::program::{Function, Program, ValidationError};
use crate::types::{Primitive, Type, TypeDef, TypeDefKind};
use crate::validate::{is_host_import, operand_type, push};
use std::collections::HashSet;

pub(crate) fn outgoing_edges(terminator: &TerminatorKind) -> Vec<&Edge> {
    match terminator {
        TerminatorKind::Goto(edge) => vec![edge],
        TerminatorKind::Branch {
            then_edge,
            else_edge,
            ..
        } => vec![then_edge, else_edge],
        TerminatorKind::Switch {
            targets, default, ..
        } => targets
            .iter()
            .map(|(_, edge)| edge)
            .chain(default.iter())
            .collect(),
        TerminatorKind::Return(_) | TerminatorKind::Unreachable => Vec::new(),
    }
}

pub(super) fn validate_edge(
    program: &Program,
    function: &Function,
    edge: &Edge,
    errors: &mut Vec<ValidationError>,
    id: FunctionId,
    block: BlockId,
) {
    let target = function.blocks.get(edge.target.0 as usize);
    if target.is_none() {
        push(
            errors,
            id,
            Some(block),
            format!("edge target {:?} is out of range", edge.target),
        );
    }
    if let Some(target) = target {
        if target.parameters.len() != edge.arguments.len() {
            push(
                errors,
                id,
                Some(block),
                "edge argument count differs from target block parameters",
            );
        }
        for (arg, parameter) in edge.arguments.iter().zip(&target.parameters) {
            let actual = operand_type(program, function, arg, errors, id, block);
            if let (Some(actual), Some(expected)) =
                (actual, function.values.get(parameter.0 as usize))
            {
                if &actual != expected {
                    push(
                        errors,
                        id,
                        Some(block),
                        "edge argument type differs from target block parameter",
                    );
                }
            }
        }
        for arg in edge.arguments.iter().skip(target.parameters.len()) {
            operand_type(program, function, arg, errors, id, block);
        }
    } else {
        for arg in &edge.arguments {
            operand_type(program, function, arg, errors, id, block);
        }
    }
}

pub(super) fn validate_terminator(
    program: &Program,
    function: &Function,
    terminator: &Terminator,
    errors: &mut Vec<ValidationError>,
    id: FunctionId,
    block: BlockId,
) {
    match &terminator.kind {
        TerminatorKind::Goto(edge) => validate_edge(program, function, edge, errors, id, block),
        TerminatorKind::Branch {
            condition,
            then_edge,
            else_edge,
        } => {
            let ty = operand_type(program, function, condition, errors, id, block);
            if ty.is_some_and(|ty| ty != Type::Primitive(Primitive::Bool)) {
                push(errors, id, Some(block), "branch condition must be Bool");
            }
            validate_edge(program, function, then_edge, errors, id, block);
            validate_edge(program, function, else_edge, errors, id, block);
        }
        TerminatorKind::Switch {
            tag,
            ty,
            targets,
            default,
        } => {
            let actual = operand_type(program, function, tag, errors, id, block);
            if actual.is_some_and(|actual| actual != Type::Primitive(Primitive::U32)) {
                push(errors, id, Some(block), "switch tag must be u32");
            }
            let variants = match program.types.get(ty.0 as usize) {
                Some(TypeDef {
                    kind: TypeDefKind::Enum { variants },
                    ..
                }) => Some(variants.len()),
                _ => {
                    push(
                        errors,
                        id,
                        Some(block),
                        format!("switch type {:?} is out of range or names a struct", ty),
                    );
                    None
                }
            };
            let mut seen = HashSet::new();
            for (variant, edge) in targets {
                if !seen.insert(*variant) {
                    push(
                        errors,
                        id,
                        Some(block),
                        format!("switch lists variant {variant} more than once"),
                    );
                }
                if variants.is_some_and(|count| *variant as usize >= count) {
                    push(
                        errors,
                        id,
                        Some(block),
                        format!("switch variant {variant} is out of range"),
                    );
                }
                validate_edge(program, function, edge, errors, id, block);
            }
            if let Some(count) = variants {
                if default.is_none() && (0..count as u32).any(|variant| !seen.contains(&variant)) {
                    push(
                        errors,
                        id,
                        Some(block),
                        "switch must list every variant or have a default",
                    );
                }
            }
            if let Some(edge) = default {
                validate_edge(program, function, edge, errors, id, block);
            }
        }
        TerminatorKind::Return(value) => {
            let actual = value
                .as_ref()
                .map(|value| operand_type(program, function, value, errors, id, block));
            let expected = function.signature.result.as_ref();
            match actual {
                None if expected != &Type::Primitive(Primitive::Unit)
                    && !is_host_import(function) =>
                {
                    push(errors, id, Some(block), "non-Unit return requires a value")
                }
                Some(Some(actual)) if &actual != expected => push(
                    errors,
                    id,
                    Some(block),
                    "return value type differs from function result",
                ),
                _ => {}
            }
        }
        TerminatorKind::Unreachable => {}
    }
}
