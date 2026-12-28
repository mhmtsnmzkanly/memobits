//! The only cache evidence needed before graph construction. The same opened
//! generation supplies later artifact and body lookups after resolution.
use super::{open_cache, BodyCache, CliError, CliResult, Digest, Key, Sha256, FILE, MAGIC};
use std::{
    fs::File,
    io::{self, Read},
    path::{Path, PathBuf},
};

pub(super) const HEADER: usize = MAGIC.len() + 56;
const FRAMING: usize = 32 + 4 + 32; // Compiler, export length, checksum.
const MAX_SYNTAX: usize = 8 * 1024 * 1024 + FRAMING;

pub(crate) struct Inputs {
    pub(crate) exports: memobits_project::ExportCache,
    pub(crate) modules: memobits_resolve::ModuleCache,
    pub(super) path: PathBuf,
    pub(super) compiler: Key,
    pub(super) previous: Option<Generation>,
}

pub(super) struct Generation {
    pub file: File,
    pub header: [u8; HEADER],
    pub rest: usize,
}

/// Keep trees in their original storage until the final generation is sized.
pub(super) struct Snapshot<'a> {
    compiler: Key,
    exports: Vec<u8>,
    modules: Option<&'a memobits_resolve::ModuleCache>,
}

impl Snapshot<'_> {
    pub(super) fn len(&self) -> usize {
        FRAMING + self.exports.len() + self.modules.map_or(0, |m| m.trusted_snapshot_len())
    }

    pub(super) fn append_to(self, output: &mut Vec<u8>) {
        let start = output.len();
        output.extend(self.compiler);
        output.extend((self.exports.len() as u32).to_le_bytes());
        output.extend(self.exports);
        if let Some(modules) = self.modules {
            modules.append_trusted_snapshot(output);
        }
        output.extend(Sha256::digest(&output[start..]));
    }
}

impl Inputs {
    pub(crate) fn open(dir: &Path) -> CliResult<Self> {
        let mut inputs = Self {
            exports: Default::default(),
            modules: Default::default(),
            path: dir.join(FILE),
            compiler: Sha256::digest(env!("MB_BACKEND_ID").as_bytes()).into(),
            previous: None,
        };
        match inputs.read() {
            Ok(previous) => inputs.previous = previous,
            Err(e) if e.kind() == io::ErrorKind::UnexpectedEof => {}
            Err(e) => return Err(CliError::file(inputs.path.display(), e)),
        }
        Ok(inputs)
    }

    fn read(&mut self) -> io::Result<Option<Generation>> {
        let Some(mut file) = open_cache(&self.path)? else {
            return Ok(None);
        };
        let len = file.metadata()?.len();
        if len > BodyCache::MAX_BYTES as u64 {
            return Ok(None);
        }
        let mut header = [0; HEADER];
        file.read_exact(&mut header)?;
        if !header.starts_with(MAGIC) {
            return Ok(None);
        }
        let size = u32::from_le_bytes(header[HEADER - 4..].try_into().unwrap()) as usize;
        if size > MAX_SYNTAX {
            return Ok(None);
        }
        let Some(rest) = (len as usize).checked_sub(HEADER + size + 32) else {
            return Ok(None);
        };
        if size > 0 {
            let mut data = vec![0; size];
            file.read_exact(&mut data)?;
            self.restore(&data);
        }
        Ok(Some(Generation { file, header, rest }))
    }

    fn restore(&mut self, data: &[u8]) {
        if data.len() < FRAMING {
            return;
        }
        let (payload, checksum) = data.split_at(data.len() - 32);
        let Some(body) = payload.strip_prefix(&self.compiler[..]) else {
            return;
        };
        if body.len() < 4 || Sha256::digest(payload)[..] != *checksum {
            return;
        }
        let len = u32::from_le_bytes(body[..4].try_into().unwrap()) as usize;
        if let Some((exports, modules)) = body[4..].split_at_checked(len) {
            self.exports =
                memobits_project::ExportCache::from_trusted_snapshot(exports).unwrap_or_default();
            self.modules =
                memobits_resolve::ModuleCache::from_trusted_snapshot(modules).unwrap_or_default();
        }
    }

    pub(super) fn report(&self) {
        eprintln!(
            "Syntax reused: {} export indexes, {} module trees",
            self.exports.hits(),
            self.modules.hits()
        );
        let moved = self.modules.rebased();
        if moved != 0 {
            eprintln!("Source IDs reassigned: {moved} module trees");
        }
    }

    pub(super) fn snapshot(&self, budget: usize) -> Option<Snapshot<'_>> {
        if self.exports.is_empty() && self.modules.is_empty() {
            return None;
        }
        let payload = budget.min(MAX_SYNTAX).checked_sub(FRAMING)?;
        let exports = self.exports.trusted_snapshot();
        let room = payload.checked_sub(exports.len())?;
        Some(Snapshot {
            compiler: self.compiler,
            exports,
            modules: (self.modules.trusted_snapshot_len() <= room).then_some(&self.modules),
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use memobits_project::{PackageGraph, Project};

    #[test]
    fn syntax_budget_keeps_complete_sections_and_excludes_the_generation_prefix() {
        let mut inputs = Inputs {
            exports: Default::default(),
            modules: Default::default(),
            path: Default::default(),
            compiler: [7; 32],
            previous: None,
        };
        assert!(inputs.snapshot(MAX_SYNTAX).is_none());
        let root =
            Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples/topics/module-imports");
        let project = Project::load(root, None).unwrap();
        let graph = PackageGraph::load(project).unwrap();
        let result = inputs.modules.resolve(
            &graph.compilation(),
            memobits_resolve::Target::Application,
            &Default::default(),
        );
        assert!(result.diagnostics.is_empty(), "{:?}", result.diagnostics);
        let exports = inputs.exports.trusted_snapshot();
        let modules = inputs.modules.trusted_snapshot();
        assert!(!modules.is_empty());
        let minimum = FRAMING + exports.len();
        let full = minimum + modules.len();
        assert!(inputs.snapshot(minimum - 1).is_none());
        for budget in [minimum, full - 1, full] {
            let frame = inputs.snapshot(budget).unwrap();
            let mut expected = inputs.compiler.to_vec();
            expected.extend((exports.len() as u32).to_le_bytes());
            expected.extend_from_slice(&exports);
            if budget == full {
                expected.extend_from_slice(&modules);
            }
            expected.extend(Sha256::digest(&expected));
            assert_eq!(frame.len(), expected.len());
            let mut bytes = vec![1; HEADER];
            frame.append_to(&mut bytes);
            assert_eq!(&bytes[..HEADER], &[1; HEADER]);
            assert_eq!(&bytes[HEADER..], expected);
        }
    }
}
