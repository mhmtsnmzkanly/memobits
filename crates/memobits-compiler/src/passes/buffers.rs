//! Reuse UTF-8 byte lengths and boolean prefix/suffix scans.
use super::collections::{owner, queries, reuse};
use memobits_ir::{Instruction, InstructionKind as I, Program, StringSearchMode, ValueId};

pub(super) fn repeated(code: &[Instruction]) -> Option<ValueId> {
    if let [.., first, second] = code {
        if let (I::StringLen { source: x }, I::StringLen { source: y }) =
            (&first.kind, &second.kind)
        {
            return (x.mode == memobits_ir::UseMode::Read
                && x.mode == y.mode
                && x.source == y.source)
                .then_some(first.output?);
        }
    }
    let [.., a, first, b, second] = code else {
        return None;
    };
    if let (I::StringLen { source: x }, I::StringLen { source: y }) = (&first.kind, &second.kind) {
        return (owner(a, *x)? == owner(b, *y)?).then_some(first.output?);
    }
    let [.., a, n, first, b, m, second] = code else {
        return None;
    };
    let I::StringSearch {
        source: x,
        needle: p,
        start: None,
        mode: left,
    } = first.kind
    else {
        return None;
    };
    let I::StringSearch {
        source: y,
        needle: q,
        start: None,
        mode: right,
    } = second.kind
    else {
        return None;
    };
    (matches!(left, StringSearchMode::Prefix | StringSearchMode::Suffix)
        && left == right
        && owner(a, x)? == owner(b, y)?
        && owner(n, p)? == owner(m, q)?)
    .then_some(first.output?)
}

pub(super) fn counts(program: &[memobits_ir::Function]) -> (usize, usize) {
    queries(program, repeated).fold((0, 0), |(sites, scans), inst| {
        (
            sites + 1,
            scans + usize::from(matches!(inst.kind, I::StringSearch { .. })),
        )
    })
}
pub(super) fn apply(program: &mut Program) {
    reuse(program, repeated)
}

#[test]
fn distinct_string_owners_are_independent() {
    let mut code = super::collections::pair(|source| I::StringLen { source });
    assert_eq!(repeated(&code), Some(ValueId(1)));
    if let I::Borrow { ref mut owner, .. } = code[2].kind {
        owner.source = memobits_ir::Source::Local(memobits_ir::LocalId(1));
    }
    assert_eq!(repeated(&code), None);
}

#[test]
fn both_scan_operands_and_mode_must_match() {
    use memobits_ir::{LoanId, LocalId, Operand, Source, UseMode};
    let mut code = Vec::new();
    for start in [0, 3] {
        for offset in [0, 1] {
            code.push(Instruction {
                span: None,
                output: Some(ValueId(start + offset)),
                kind: I::Borrow {
                    access: memobits_ir::Access::Borrow,
                    loan: LoanId(start + offset),
                    owner: Operand {
                        source: Source::Local(LocalId(offset)),
                        mode: UseMode::Borrow,
                        span: None,
                    },
                },
            });
        }
        let read = |id| Operand {
            source: Source::Value(ValueId(id)),
            mode: UseMode::Read,
            span: None,
        };
        code.push(Instruction {
            span: None,
            output: Some(ValueId(start + 2)),
            kind: I::StringSearch {
                source: read(start),
                needle: read(start + 1),
                start: None,
                mode: StringSearchMode::Prefix,
            },
        });
    }
    assert_eq!(repeated(&code), Some(ValueId(2)));
    if let I::StringSearch { ref mut mode, .. } = code[5].kind {
        *mode = StringSearchMode::Suffix;
    }
    assert_eq!(repeated(&code), None);
    if let I::StringSearch { ref mut mode, .. } = code[2].kind {
        *mode = StringSearchMode::Suffix;
    }
    assert_eq!(repeated(&code), Some(ValueId(2)));
    if let I::Borrow { ref mut owner, .. } = code[4].kind {
        owner.source = Source::Local(LocalId(2));
    }
    assert_eq!(repeated(&code), None);
}
