//! Fingerprint resolved declarations separately from ordinary function bodies.
//! Only the CLI's private, compiler-specific build directory can supply IR.
use super::{fingerprint, Inputs, Key};
use memobits_diagnostics::Span;
use memobits_ir::{Function, FunctionId, Program};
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
    replay: HashMap<FunctionId, std::ops::Range<usize>>,
    keys: HashMap<Span, Option<Key>>,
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
        let mut keys = HashMap::new();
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
                        keys.entry(item.span)
                            .and_modify(|k| *k = None)
                            .or_insert_with(|| Some(fingerprint((item.span, body))));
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
            replay: HashMap::new(),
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
        let keys: std::collections::HashSet<_> = self.keys.values().flatten().collect();
        let mut stable = HashMap::new();
        let mut replay = HashMap::new();
        while !data.is_empty() {
            let offset = bytes.len() - data.len();
            let (header, rest) = data.split_at_checked(40)?;
            let id = FunctionId(u32::from_le_bytes(header[..4].try_into().ok()?));
            let len = u32::from_le_bytes(header[4..8].try_into().ok()?) as usize;
            let key: Key = header[8..].try_into().ok()?;
            let (encoded, tail) = rest.split_at_checked(len)?;
            data = tail;
            if !keys.contains(&key) {
                continue;
            }
            let body: Function = postcard::from_bytes(encoded).ok()?;
            if self.keys.get(&body.span) != Some(&Some(key)) || stable.insert(id, body).is_some() {
                return None;
            }
            replay.insert(id, offset..bytes.len() - tail.len());
        }
        if stable.is_empty() {
            return None;
        }
        let (program, count) =
            memobits_analysis::relower_trusted_bodies(project, r, |_, id| stable.get(&id))?;
        let stamp = layout(&program);
        if table != stamp {
            return None;
        }
        self.layout = Some(stamp);
        // Retain raw records only when all candidates were accepted.
        if count == replay.len() {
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
        for (id, body) in memobits_analysis::independent_registrations(program) {
            let Some(Some(key)) = self.keys.get(&body.span) else {
                continue;
            };
            if let Some(range) = self.replay.get(&id) {
                if range.len() > end - output.len() {
                    break;
                }
                output.extend_from_slice(&previous[range.clone()]);
                continue;
            }
            if end - output.len() < 40 {
                break;
            }
            let offset = output.len();
            output.extend(id.0.to_le_bytes());
            output.extend(0u32.to_le_bytes());
            output.extend_from_slice(key);
            if postcard::to_io(body, Bounded { output, end }).is_err() {
                output.truncate(offset);
                break;
            }
            let size = (output.len() - offset - 40) as u32;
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
