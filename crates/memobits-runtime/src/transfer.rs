//! Release ordering for Core package calls. The adapters own all engine handles.
use memobits_package_abi::{
    FunctionSignature, PackageEnum, PackageType, ParameterAccess, ValueType,
};

/// One immutable layout table per linked dependency, shared by all adapters.
pub(super) struct Layouts {
    pub types: Vec<PackageType>,
    pub enums: Vec<PackageEnum>,
}

#[derive(Default)]
pub(super) struct Parameters {
    pub strings: Vec<usize>,
    pub lists: Vec<(usize, ValueType)>,
    pub records: Vec<(usize, ValueType)>,
    pub references: Vec<(usize, ValueType)>,
}

impl Parameters {
    /// Preserve the preparation and rollback order of each parameter group.
    pub fn plan(signature: &FunctionSignature) -> Self {
        let mut plan = Self::default();
        for (index, parameter) in signature.parameters.iter().enumerate() {
            let ty = &parameter.ty;
            if parameter.access != ParameterAccess::Owned {
                plan.references.push((index, ty.clone()));
                continue;
            }
            match ty {
                ValueType::String => plan.strings.push(index),
                ValueType::List(_) => plan.lists.push((index, ty.clone())),
                ValueType::Record { .. } | ValueType::Enum { .. } | ValueType::Array { .. } => {
                    plan.records.push((index, ty.clone()))
                }
                _ => {}
            }
        }
        plan
    }
}

pub(super) enum Release<'a> {
    Block(u32),
    Contents(u32, &'a ValueType),
}

struct Input<'a> {
    descriptor: u32,
    block: u32,
    ty: &'a ValueType,
    transferred: bool,
}

pub(super) struct Transfer<'a> {
    strings: Vec<(u32, u32)>,
    inputs: Vec<Input<'a>>,
}

pub(super) struct ResultCell {
    pub block: u32,
    pub view: Option<u32>,
}

pub(super) struct View {
    pub view_descriptor: u32,
    pub view_block: u32,
    pub caller_view: u32,
    pub caller_source: u32,
    pub callee_source: u32,
}

pub(super) fn view_source(ty: &ValueType) -> Option<usize> {
    ty.borrowed_string_option()
        .map(|v| v.0)
        .or_else(|| ty.borrowed_string_record().map(|v| v.0))
        .or_else(|| ty.borrowed_string_array().map(|v| v.0))
        .or_else(|| ty.borrowed_string_enum().map(|v| v.0))
        .map(|source| source as usize)
}

impl<'a> Transfer<'a> {
    pub fn new(strings: usize, inputs: usize) -> Self {
        Self {
            strings: Vec::with_capacity(strings),
            inputs: Vec::with_capacity(inputs),
        }
    }

    pub fn string(&mut self, data: u32, cell: u32) {
        self.strings.push((data, cell));
    }

    pub fn input(&mut self, descriptor: u32, block: u32, ty: &'a ValueType, transferred: bool) {
        self.inputs.push(Input {
            descriptor,
            block,
            ty,
            transferred,
        });
    }

    pub fn prepared<T, E>(
        self,
        result: Result<T, E>,
        release: impl FnMut(Release<'_>) -> Result<(), E>,
    ) -> Result<(Self, T), E> {
        match result {
            Ok(value) => Ok((self, value)),
            Err(error) => {
                self.rollback(release)?;
                Err(error)
            }
        }
    }

    // Before entry even the inputs intended for transfer are still ours.
    // A malformed nested descriptor must not prevent releasing its outer block.
    fn rollback<E>(self, mut release: impl FnMut(Release<'_>) -> Result<(), E>) -> Result<(), E> {
        for input in self.inputs {
            if input.ty.is_owned_aggregate() {
                let _ = release(Release::Contents(input.descriptor, input.ty));
            }
            release(Release::Block(input.block))?;
        }
        for (data, cell) in self.strings {
            release(Release::Block(cell))?;
            release(Release::Block(data))?;
        }
        Ok(())
    }

    fn release_inputs<E>(
        &mut self,
        mut release: impl FnMut(Release<'_>) -> Result<(), E>,
    ) -> Result<(), E> {
        for input in self.inputs.drain(..) {
            let contents = if !input.transferred && input.ty.is_owned_aggregate() {
                release(Release::Contents(input.descriptor, input.ty))
            } else {
                Ok(())
            };
            // Attempt both, reporting the contents error first.
            let block = release(Release::Block(input.block));
            contents?;
            block?;
        }
        Ok(())
    }

    pub fn after_call<E>(
        &mut self,
        call: Result<(), E>,
        result: Option<ResultCell>,
        mut release: impl FnMut(Release<'_>) -> Result<(), E>,
    ) -> Result<(), E> {
        for (_, cell) in self.strings.drain(..) {
            release(Release::Block(cell))?;
        }
        if let Err(error) = call {
            self.release_inputs(&mut release)?;
            if let Some(cell) = result {
                release(Release::Block(cell.block))?;
                if let Some(view) = cell.view {
                    release(Release::Block(view))?;
                }
            }
            return Err(error);
        }
        if !result.is_some_and(|cell| cell.view.is_some()) {
            self.release_inputs(release)?;
        }
        Ok(())
    }

    // Always attempt both cleanup stages. Block and deferred input failures
    // override copy/rehome errors, which in turn override contents errors.
    pub fn finish_aggregate<E>(
        self,
        descriptor: u32,
        ty: &ValueType,
        cell: ResultCell,
        copied: Result<(), E>,
        mut release: impl FnMut(Release<'_>) -> Result<(), E>,
    ) -> Result<(), E> {
        let contents = release(Release::Contents(descriptor, ty));
        if let Some(view) = cell.view {
            self.finish_borrow(cell.block, view, release)?;
        } else {
            release(Release::Block(cell.block))?;
        }
        copied.and(contents)
    }

    // Keep source storage alive until the adapter has attempted to rehome the view.
    pub fn finish_borrow<E>(
        mut self,
        block: u32,
        view: u32,
        mut release: impl FnMut(Release<'_>) -> Result<(), E>,
    ) -> Result<(), E> {
        release(Release::Block(block))?;
        release(Release::Block(view))?;
        self.release_inputs(release)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parameters_keep_original_indices_and_do_not_duplicate_references() {
        use memobits_package_abi::Parameter;
        use ParameterAccess::{Borrow, Owned, Share};
        let list = ValueType::List(Box::new(ValueType::String));
        let array = ValueType::Array {
            element: Box::new(ValueType::String),
            length: 2,
        };
        let signature = FunctionSignature {
            parameters: [
                (Owned, ValueType::String),
                (Borrow, list.clone()),
                (Owned, array.clone()),
                (Owned, list.clone()),
                (Share, array.clone()),
                (Owned, ValueType::String),
            ]
            .into_iter()
            .map(|(access, ty)| Parameter { access, ty })
            .collect(),
            result: None,
        };
        let plan = Parameters::plan(&signature);
        assert_eq!(plan.strings, [0, 5]);
        assert_eq!(plan.lists, [(3, list.clone())]);
        assert_eq!(plan.records, [(2, array.clone())]);
        assert_eq!(plan.references, [(1, list), (4, array)]);
    }

    fn pending() -> Transfer<'static> {
        let mut transfer = Transfer::new(2, 2);
        transfer.string(1, 2);
        transfer.string(3, 4);
        static NESTED: std::sync::LazyLock<ValueType> =
            std::sync::LazyLock::new(|| ValueType::List(Box::new(ValueType::String)));
        transfer.input(13, 5, &NESTED, true);
        transfer.input(14, 6, &NESTED, false);
        transfer
    }

    // Descriptors and block IDs are disjoint so each trace identifies both.
    fn record(trace: &mut Vec<u32>, failures: &[u32], action: Release<'_>) -> Result<(), u32> {
        let id = match action {
            Release::Contents(descriptor, _) => descriptor,
            Release::Block(block) => block,
        };
        trace.push(id);
        if failures.contains(&id) {
            Err(id)
        } else {
            Ok(())
        }
    }

    fn borrowed() -> ResultCell {
        ResultCell {
            block: 7,
            view: Some(8),
        }
    }

    #[test]
    fn rollback_attempts_all_contents_and_stops_at_first_block_failure() {
        let mut trace = vec![];
        pending()
            .rollback(|a| record(&mut trace, &[13, 14], a))
            .unwrap();
        assert_eq!(trace, [13, 5, 14, 6, 2, 1, 4, 3]);
        trace.clear();
        assert_eq!(
            pending().rollback(|a| record(&mut trace, &[13, 5], a)),
            Err(5)
        );
        assert_eq!(trace, [13, 5]);
        trace.clear();
        assert_eq!(pending().rollback(|a| record(&mut trace, &[2], a)), Err(2));
        assert_eq!(trace, [13, 5, 14, 6, 2]);
    }

    #[test]
    fn preparation_error_reclaims_current_copy_and_prior_inputs_once() {
        for (failures, expected, order) in [
            (&[][..], 99, &[13, 5, 14, 6, 2, 1, 4, 3][..]),
            (&[14, 6], 6, &[13, 5, 14, 6]),
        ] {
            let mut trace = Vec::new();
            let result = pending().prepared(Err::<(), _>(99), |a| record(&mut trace, failures, a));
            assert_eq!(result.err(), Some(expected));
            assert_eq!(trace, order);
        }
    }

    #[test]
    fn preparation_success_keeps_inputs_pending_for_entry() {
        let mut trace = Vec::new();
        let (transfer, output) = pending()
            .prepared(Ok(7), |a| record(&mut trace, &[], a))
            .unwrap();
        assert_eq!(output, 7);
        assert!(trace.is_empty());
        transfer.rollback(|a| record(&mut trace, &[], a)).unwrap();
        assert_eq!(trace, [13, 5, 14, 6, 2, 1, 4, 3]);
    }

    #[test]
    fn ordinary_return_keeps_transferred_contents_and_drops_borrows() {
        assert_eq!(view_source(&ValueType::String), None);
        let mut trace = vec![];
        pending()
            .after_call(Ok(()), None, |a| record(&mut trace, &[], a))
            .unwrap();
        assert_eq!(trace, [2, 4, 5, 14, 6]);
    }

    #[test]
    fn borrowed_result_keeps_inputs_until_rehome_then_releases_cells_first() {
        assert_eq!(
            view_source(&ValueType::BorrowedStringOption {
                source_parameter: 4
            }),
            Some(4)
        );
        let mut trace = vec![];
        let mut transfer = pending();
        transfer
            .after_call(Ok(()), Some(borrowed()), |a| record(&mut trace, &[], a))
            .unwrap();
        assert_eq!(trace, [2, 4]);
        transfer
            .finish_borrow(7, 8, |a| record(&mut trace, &[], a))
            .unwrap();
        assert_eq!(trace, [2, 4, 7, 8, 5, 14, 6]);
    }

    #[test]
    fn result_block_failure_overrides_copy_then_contents_errors() {
        let ty = ValueType::List(Box::new(ValueType::String));
        for (copied, failures, expected) in [
            (Ok(()), &[][..], Ok(())),
            (Ok(()), &[15], Err(15)),
            (Err(99), &[15], Err(99)),
            (Err(99), &[15, 7], Err(7)),
        ] {
            let mut trace = vec![];
            let result = Transfer::new(0, 0).finish_aggregate(
                15,
                &ty,
                ResultCell {
                    block: 7,
                    view: None,
                },
                copied,
                |a| record(&mut trace, failures, a),
            );
            assert_eq!(trace, [15, 7]);
            assert_eq!(result, expected);
        }
    }

    #[test]
    fn failed_rehome_still_releases_result_and_borrowed_inputs() {
        let mut trace = vec![];
        let mut transfer = pending();
        transfer
            .after_call(Ok(()), Some(borrowed()), |a| record(&mut trace, &[], a))
            .unwrap();
        let result = transfer.finish_aggregate(
            15,
            &ValueType::BorrowedStringOptionRecord {
                source_parameter: 0,
                depth: 1,
                module: "api".into(),
                name: "View".into(),
                field_path: vec![0],
            },
            borrowed(),
            Err(99),
            |a| record(&mut trace, &[15, 14], a),
        );
        assert_eq!(trace, [2, 4, 15, 7, 8, 5, 14, 6]);
        assert_eq!(result, Err(14));
    }

    #[test]
    fn trap_releases_inputs_before_result_and_cleanup_errors_take_precedence() {
        for (failures, error, expected) in [
            (&[][..], 99, &[2, 4, 5, 14, 6, 7, 8][..]),
            (&[14, 6], 14, &[2, 4, 5, 14, 6]),
            (&[6], 6, &[2, 4, 5, 14, 6]),
            (&[7], 7, &[2, 4, 5, 14, 6, 7]),
            (&[4], 4, &[2, 4]),
        ] {
            let mut trace = vec![];
            assert_eq!(
                pending().after_call(Err(99), Some(borrowed()), |a| record(
                    &mut trace, failures, a
                )),
                Err(error)
            );
            assert_eq!(trace, expected);
        }
    }
}

/// Keep common package calls on the current invocation's stack. These are
/// engine values, never slices into linear memory, even across re-entry.
pub(super) fn argument_copy<'a, T: Clone>(
    source: &[T],
    inline: &'a mut [T; 4],
    spill: &'a mut Vec<T>,
) -> &'a mut [T] {
    if let Some(dst) = inline.get_mut(..source.len()) {
        dst.clone_from_slice(source);
        dst
    } else {
        spill.clear();
        spill.extend_from_slice(source);
        spill
    }
}

#[test]
fn package_arguments_are_private_and_spill_only_above_four() {
    let mut inline = [0; 4];
    let mut spill = Vec::new();
    for n in 0..=8 {
        let input: Vec<_> = (0..n).collect();
        let tmp = argument_copy(&input, &mut inline, &mut spill);
        assert_eq!(tmp, input);
        tmp.fill(99);
        assert!(input.iter().all(|v| *v < 8));
        assert_eq!(spill.capacity() == 0, n <= 4);
    }
}
