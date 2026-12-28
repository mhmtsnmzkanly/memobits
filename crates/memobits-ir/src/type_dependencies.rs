//! Reverse edges from nominal definitions to the types that contain them.
//! Build only on a table edit. The old, validated graph suffices: the first
//! definition where a path could diverge is itself a changed root.
use crate::{
    ErrorAncestry, Function, InstructionKind, Program, Signature, TerminatorKind, Type,
    TypeDefKind, TypeId,
};

pub(crate) struct Changes {
    affected: Vec<bool>,
}

impl Changes {
    pub(crate) fn new(old: &Program, new: &Program) -> Self {
        if old.types == new.types {
            return Self { affected: vec![] };
        }
        let mut parents = vec![Vec::new(); old.types.len()];
        let mut affected = vec![false; old.types.len().max(new.types.len())];
        affected[old.types.len()..].fill(true);
        let mut pending = Vec::new();
        for (index, def) in old.types.iter().enumerate() {
            if new.types.get(index) != Some(def) {
                affected[index] = true;
                pending.push(index);
                continue;
            }
            let mut edge = |id: TypeId| {
                if let Some(users) = parents.get_mut(id.0 as usize) {
                    users.push(index);
                } else if !affected[index] {
                    affected[index] = true;
                    pending.push(index);
                }
                true
            };
            if let Some(ErrorAncestry::Derived(parent)) = def.error_ancestry {
                edge(parent);
            }
            match &def.kind {
                TypeDefKind::Struct { fields } => {
                    for field in fields {
                        visit(&field.ty, &mut edge);
                    }
                }
                TypeDefKind::Enum { variants } => {
                    for ty in variants.iter().flat_map(|v| &v.payload) {
                        visit(ty, &mut edge);
                    }
                }
            }
        }
        while let Some(child) = pending.pop() {
            for &parent in &parents[child] {
                if !affected[parent] {
                    affected[parent] = true;
                    pending.push(parent);
                }
            }
        }
        if !affected.contains(&true) {
            affected.clear();
        }
        Self { affected }
    }

    pub(crate) fn is_empty(&self) -> bool {
        self.affected.is_empty()
    }

    fn stable(&self, id: TypeId) -> bool {
        self.affected.get(id.0 as usize) == Some(&false)
    }

    pub(crate) fn unchanged_signature(&self, signature: &Signature) -> bool {
        self.is_empty() || visit_signature(signature, &mut |id| self.stable(id))
    }

    pub(crate) fn unchanged(&self, function: &Function) -> bool {
        self.is_empty()
            || (self.unchanged_signature(&function.signature)
                && function
                    .locals
                    .iter()
                    .map(|l| &l.ty)
                    .chain(&function.values)
                    .all(|ty| visit(ty, &mut |id| self.stable(id)))
                && function.blocks.iter().all(|block| {
                    if let TerminatorKind::Switch { ty, .. } = &block.terminator.kind {
                        if !self.stable(*ty) {
                            return false;
                        }
                    }
                    block.instructions.iter().all(|i| match &i.kind {
                        InstructionKind::StructNew { ty, .. }
                        | InstructionKind::EnumNew { ty, .. }
                        | InstructionKind::ClosureOwned { enum_ty: ty, .. } => self.stable(*ty),
                        _ => true,
                    })
                }))
    }
}

fn visit_signature(sig: &Signature, check: &mut impl FnMut(TypeId) -> bool) -> bool {
    sig.parameters.iter().all(|p| visit(&p.ty, check)) && visit(&sig.result, check)
}

fn visit(ty: &Type, check: &mut impl FnMut(TypeId) -> bool) -> bool {
    match ty {
        Type::Struct(id) | Type::Enum(id) => check(*id),
        Type::List(inner)
        | Type::Box(inner)
        | Type::Reference { inner, .. }
        | Type::Array { element: inner, .. } => visit(inner, check),
        Type::Function(sig) => visit_signature(sig, check),
        Type::Primitive(_) | Type::String | Type::EmbeddedBytes => true,
    }
}
