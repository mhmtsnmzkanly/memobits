//! Reuse primitive query results within one basic block.
use memobits_ir::{
    Access, Instruction, InstructionKind as I, Operand, Program, Source, UseMode, ValueId,
};

/// Only recognize reads through a fresh shared loan. The group contains
/// no assignment, call, cleanup or other change to the owner.
pub(super) fn owner(borrow: &Instruction, read: Operand) -> Option<Source> {
    let I::Borrow {
        owner,
        access: Access::Borrow,
        ..
    } = borrow.kind
    else {
        return None;
    };
    (read.mode == UseMode::Read && read.source == Source::Value(borrow.output?))
        .then_some(owner.source)
}

type Rule = fn(&[Instruction]) -> Option<ValueId>;

pub(super) fn queries(
    program: &[memobits_ir::Function],
    rule: Rule,
) -> impl Iterator<Item = &Instruction> {
    program.iter().flat_map(|f| &f.blocks).flat_map(move |b| {
        b.instructions
            .iter()
            .enumerate()
            .filter_map(move |(i, inst)| rule(&b.instructions[..=i]).map(|_| inst))
    })
}

pub(super) fn reuse(program: &mut Program, rule: Rule) {
    for block in program.functions.iter_mut().flat_map(|f| &mut f.blocks) {
        // Work backwards so a run of three queries becomes a chain of copies.
        for i in (0..block.instructions.len()).rev() {
            rewrite(&mut block.instructions, i, rule);
        }
    }
}

pub(super) fn rewrite(code: &mut [Instruction], i: usize, rule: Rule) {
    if let Some(id) = code.get(..=i).and_then(rule) {
        let inst = &mut code[i];
        inst.kind = I::Copy {
            source: Operand {
                source: Source::Value(id),
                mode: UseMode::Read,
                span: inst.span,
            },
        };
    }
}

pub(super) fn repeated(code: &[Instruction]) -> Option<ValueId> {
    if let [.., first, second] = code {
        if let (I::ListLen { source: x }, I::ListLen { source: y }) = (&first.kind, &second.kind) {
            return (x.mode == memobits_ir::UseMode::Read
                && x.mode == y.mode
                && x.source == y.source)
                .then_some(first.output?);
        }
    }
    let [.., a, first, b, second] = code else {
        return None;
    };
    let (x, y) = match (&first.kind, &second.kind) {
        (I::ListLen { source: x }, I::ListLen { source: y })
        | (I::ListCapacity { source: x }, I::ListCapacity { source: y }) => (*x, *y),
        _ => return None,
    };
    (owner(a, x)? == owner(b, y)?).then_some(first.output?)
}

pub(super) fn count(program: &[memobits_ir::Function]) -> usize {
    queries(program, repeated).count()
}
pub(super) fn apply(program: &mut Program) {
    reuse(program, repeated)
}

#[cfg(test)]
pub(super) fn pair(make: fn(Operand) -> I) -> Vec<Instruction> {
    use memobits_ir::{LoanId, LocalId};
    let mut code = Vec::new();
    for i in [0, 2] {
        let owner = Operand {
            source: Source::Local(LocalId(0)),
            mode: UseMode::Borrow,
            span: None,
        };
        code.push(Instruction {
            span: None,
            output: Some(ValueId(i)),
            kind: I::Borrow {
                owner,
                loan: LoanId(i),
                access: Access::Borrow,
            },
        });
        code.push(Instruction {
            span: None,
            output: Some(ValueId(i + 1)),
            kind: make(Operand {
                source: Source::Value(ValueId(i)),
                mode: UseMode::Read,
                span: None,
            }),
        });
    }
    code
}

#[test]
fn same_list_and_property_only() {
    let mut code = pair(|source| I::ListLen { source });
    assert_eq!(repeated(&code), Some(ValueId(1)));
    if let I::ListLen { source } = code[3].kind {
        code[3].kind = I::ListCapacity { source };
    }
    assert_eq!(repeated(&code), None);
    let mut code = pair(|source| I::ListCapacity { source });
    assert_eq!(repeated(&code), Some(ValueId(1)));
    code.insert(
        2,
        Instruction {
            span: None,
            output: None,
            kind: I::ListClear {
                target: memobits_ir::LocalId(0),
            },
        },
    );
    assert_eq!(repeated(&code), None);
}
