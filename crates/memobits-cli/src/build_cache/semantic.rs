//! Fingerprint resolved declarations separately from ordinary function bodies.
//! Only the CLI's private, compiler-specific build directory can supply IR.
use super::{fingerprint, Inputs, Key};
use memobits_diagnostics::Span;
use memobits_ir::{FunctionId, Program};
use memobits_project::Project;
use memobits_resolve::Resolution;
use memobits_syntax::ItemKind;
use std::{
    collections::HashMap,
    hash::Hash,
    io::{self, Write},
};

pub(super) struct Index {
    declarations: Key,
    pub(super) reused: usize,
    layout: Option<Key>,
    // Declaration order gives every candidate a dense slot. A record still
    // has to match its full key and span before it can be reused.
    slots: HashMap<Span, Option<usize>>,
    keys: Vec<(Key, Span)>,
    replay: Vec<Option<(FunctionId, std::ops::Range<usize>)>>,
}

fn layout(program: &Program) -> Key {
    let mut hash = Inputs::default();
    program.types.hash(&mut hash);
    for f in &program.functions {
        (&f.path, &f.signature).hash(&mut hash);
    }
    hash.key()
}

impl Index {
    pub(super) fn new(context: Key, r: &Resolution) -> Self {
        let mut declarations = Inputs::default();
        context.hash(&mut declarations);
        let mut slots = HashMap::new();
        let mut keys = Vec::new();
        for (name, module) in &r.modules {
            (
                name,
                module.id,
                &module.path,
                &module.qualified_overrides,
                module.syntax.items.len(),
            )
                .hash(&mut declarations);
            for item in &module.syntax.items {
                if let ItemKind::Function {
                    public,
                    constant: false,
                    external: false,
                    test,
                    name,
                    generic_parameters,
                    bounds,
                    parameters,
                    result,
                    return_source,
                    default_result,
                    body,
                } = &item.kind
                {
                    if generic_parameters.is_empty() {
                        (
                            true,
                            item.span.start,
                            public,
                            test,
                            name,
                            bounds,
                            parameters,
                            result,
                            return_source,
                            default_result,
                        )
                            .hash(&mut declarations);
                        // Synthetic declarations may share anchors. Never
                        // use ambiguous spans as a source identity.
                        slots
                            .entry(item.span)
                            .and_modify(|k| *k = None)
                            .or_insert(Some(keys.len()));
                        // A default result is also checked with the body,
                        // even when its expression precedes the block.
                        let extent = if default_result.is_some() {
                            item.span
                        } else {
                            body.span
                        };
                        keys.push((fingerprint((item.span, body)), extent));
                        continue;
                    }
                }
                (false, item).hash(&mut declarations);
            }
        }
        Self {
            declarations: declarations.key(),
            reused: 0,
            layout: None,
            replay: Vec::new(),
            slots,
            keys,
        }
    }

    pub(super) fn restore(
        &mut self,
        project: &Project,
        r: &Resolution,
        bytes: &[u8],
    ) -> Option<Program> {
        let (table, mut data) = bytes
            .strip_prefix(&self.declarations)?
            .split_at_checked(32)?;
        let mut matched = 0;
        let mut replay = vec![None; self.keys.len()];
        while !data.is_empty() {
            let offset = bytes.len() - data.len();
            let (header, rest) = data.split_at_checked(44)?;
            let id = FunctionId(u32::from_le_bytes(header[..4].try_into().ok()?));
            let len = u32::from_le_bytes(header[4..8].try_into().ok()?) as usize;
            let slot = u32::from_le_bytes(header[8..12].try_into().ok()?) as usize;
            let (_, tail) = rest.split_at_checked(len)?;
            data = tail;
            if self.keys.get(slot)?.0[..] != header[12..] {
                continue;
            }
            if replay[slot].is_some() {
                return None;
            }
            replay[slot] = Some((id, offset..bytes.len() - tail.len()));
            matched += 1;
        }
        if matched == 0 {
            return None;
        }
        // Decode only after the checker has identified the current item and
        // its function slot. It checks the decoded span, signature and name.
        let (program, count) =
            memobits_analysis::relower_trusted_owned_bodies(project, r, |item, id| {
                let slot = (*self.slots.get(&item.span)?)?;
                let (prior, range) = replay[slot].as_ref()?;
                if *prior != id {
                    return None;
                }
                postcard::from_bytes(&bytes[range.start + 44..range.end]).ok()
            })?;
        let stamp = layout(&program);
        if table != stamp {
            return None;
        }
        self.layout = Some(stamp);
        // Retain raw records only when all candidates were accepted.
        if count == matched {
            self.replay = replay;
        }
        self.reused = count;
        Some(program)
    }

    pub(super) fn encode(
        &self,
        program: &Program,
        output: &mut Vec<u8>,
        limit: usize,
        previous: &[u8],
    ) {
        if self.keys.len() < 2 || limit < 64 {
            return;
        }
        let start = output.len();
        output.extend(self.declarations);
        output.extend(self.layout.unwrap_or_else(|| layout(program)));
        let end = start + limit;
        let origins = memobits_analysis::TypeOrigins::new(program);
        // Lowering can create multiple functions at a single declaration
        // anchor (for example a host adapter). Duplicate records would
        // invalidate the entire next snapshot, including unrelated bodies.
        let mut multiplicity = vec![0u8; self.keys.len()];
        for function in &program.functions {
            if let Some(&Some(slot)) = self.slots.get(&function.span) {
                multiplicity[slot] = multiplicity[slot].saturating_add(1);
            }
        }
        for (id, body) in memobits_analysis::independent_registrations(program) {
            let Some(&Some(slot)) = self.slots.get(&body.span) else {
                continue;
            };
            // First use can register a type even in a non-generic function.
            // Rechecking that body recreates the type IDs before validation.
            let (key, extent) = &self.keys[slot];
            if multiplicity[slot] != 1 || origins.contains(*extent) {
                continue;
            }
            if let Some((_, range)) = self
                .replay
                .get(slot)
                .and_then(Option::as_ref)
                .filter(|(old, _)| *old == id)
            {
                if range.len() > end - output.len() {
                    break;
                }
                output.extend_from_slice(&previous[range.clone()]);
                continue;
            }
            if end - output.len() < 44 {
                break;
            }
            let offset = output.len();
            output.extend(id.0.to_le_bytes());
            output.extend(0u32.to_le_bytes());
            output.extend((slot as u32).to_le_bytes());
            output.extend_from_slice(key);
            if postcard::to_io(body, Bounded { output, end }).is_err() {
                output.truncate(offset);
                break;
            }
            let size = (output.len() - offset - 44) as u32;
            output[offset + 4..offset + 8].copy_from_slice(&size.to_le_bytes());
        }
        if output.len() == start + 64 {
            output.truncate(start);
        }
    }
}

struct Bounded<'a> {
    output: &'a mut Vec<u8>,
    end: usize,
}
impl Write for Bounded<'_> {
    fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
        if bytes.len() > self.end - self.output.len() {
            return Err(io::ErrorKind::WriteZero.into());
        }
        self.output.extend_from_slice(bytes);
        Ok(bytes.len())
    }
    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}
