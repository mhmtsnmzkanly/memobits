#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub(super) enum LoanKey {
    Site(u32),
    Parameter(u32),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub(super) enum Root {
    Local(u32),
    Value(u32),
    // Checked calls reject overlap whenever either parameter is exclusive.
    // Read-only parameters may alias, but neither can mutate their roots.
    Parameter(u32),
    External,
}

/// One projection step below a root: a struct field, a payload field of an
/// enum variant, an array element with a known constant index, or an array
/// element with an unknown index.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub(super) enum Step {
    Field(u32),
    /// Payload field `.1` of variant `.0`.
    Variant(u32, u32),
    Const(u128),
    Dynamic,
}

/// A memory location: a root and the projection path from it. A path that is a
/// prefix of another names an enclosing location, which overlaps it.
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub(super) struct Place {
    pub(super) root: Root,
    pub(super) path: Vec<Step>,
}

impl Place {
    pub(super) fn whole(root: Root) -> Self {
        Self {
            root,
            path: Vec::new(),
        }
    }
}

/// Conservative step overlap: only provably different steps are disjoint.
/// Distinct fields never overlap, distinct constant indices never overlap, and
/// a dynamic index may equal any index. Payload fields of one variant are
/// distinct storage, but different variants of an enum share the same storage,
/// so they overlap.
pub(super) fn steps_may_overlap(left: Step, right: Step) -> bool {
    match (left, right) {
        (Step::Field(a), Step::Field(b)) => a == b,
        (Step::Variant(va, fa), Step::Variant(vb, fb)) => va != vb || fa == fb,
        (Step::Const(a), Step::Const(b)) => a == b,
        _ => true,
    }
}

pub(super) fn places_may_overlap(left: &Place, right: &Place) -> bool {
    if left.root == Root::External && right.root == Root::External {
        return true;
    }
    left.root == right.root
        && left
            .path
            .iter()
            .zip(&right.path)
            .all(|(a, b)| steps_may_overlap(*a, *b))
}
