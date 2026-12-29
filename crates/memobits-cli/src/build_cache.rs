//! Explicit trusted build storage. Source execution never consults this file.
mod semantic;
mod syntax;
use super::errors::{CliError, CliResult};
use memobits_compiler::passes::OptimizationCache;
use memobits_project::{BinaryPackageArtifact, Project};
use memobits_resolve::Resolution;
use memobits_wasm::{BodyCache, BuildFingerprint as Inputs};
use sha2::{Digest, Sha256};
use std::{
    fs,
    hash::Hash,
    io::{self, Read, Seek, SeekFrom},
    path::Path,
};
pub(super) use syntax::Inputs as SyntaxInputs;

type Key = [u8; 32];

fn fingerprint(input: impl Hash) -> Key {
    let mut digest = Inputs::default();
    input.hash(&mut digest);
    digest.key()
}

pub(super) struct Revision {
    context: Key,
    pub(super) exact: Key,
}
pub(super) fn revision_key(
    project: &Project,
    r: &Resolution,
    deps: &[BinaryPackageArtifact],
    library: bool,
    output_flags: [bool; 10],
    profile: Option<Key>,
) -> Revision {
    let context = fingerprint((
        env!("MB_BACKEND_ID"),
        project,
        &r.package,
        &r.module_packages,
        &r.module_namespaces,
        &r.module_preludes,
        &r.binary_imports,
        &r.module_imports,
        deps,
        library,
    ));
    let mut hash = Inputs::default();
    context.hash(&mut hash);
    // The checked bodies precede optimization and packaging. Only the
    // executable depends on these switches and the training profile.
    output_flags.hash(&mut hash);
    profile.hash(&mut hash);
    for (name, module) in &r.modules {
        (
            name,
            module.id,
            &module.path,
            &module.qualified_overrides,
            &module.text,
        )
            .hash(&mut hash);
        // Match resource expansion in the resolver. Modules without a
        // source file can also contain synthesized syntax.
        if module.text.contains("embed_")
            || module.text.is_empty()
            || module.path.as_os_str().is_empty()
        {
            module.syntax.hash(&mut hash);
        }
    }
    Revision {
        context,
        exact: hash.key(),
    }
}

pub(super) struct Store {
    pub(super) bodies: BodyCache,
    pub(super) plans: Option<OptimizationCache>,
    syntax: SyntaxInputs,
    revision: Revision,
    semantic: Vec<u8>,
    index: Option<semantic::Index>,
    hit: Option<(Vec<u8>, usize, usize)>,
}

const MAX_SEMANTIC: usize = 8 * 1024 * 1024;
const MAGIC: &[u8] = b"MB-build-6";
pub(super) const FILE: &str = "memobits-v1.bodies";

impl Store {
    pub(super) fn open(
        syntax: SyntaxInputs,
        revision: Revision,
        optimize: bool,
    ) -> CliResult<Self> {
        let mut store = Self {
            syntax,
            revision,
            semantic: Vec::new(),
            index: None,
            bodies: BodyCache::default(),
            plans: optimize.then(OptimizationCache::default),
            hit: None,
        };
        if let Err(error) = store.restore() {
            // A truncated generation is a miss, other I/O errors are real.
            if error.kind() != io::ErrorKind::UnexpectedEof {
                return Err(CliError::file(store.syntax.path.display(), error));
            }
        }
        Ok(store)
    }

    fn restore(&mut self) -> io::Result<()> {
        let Some(syntax::Generation {
            mut file,
            header,
            rest,
        }) = self.syntax.previous.take()
        else {
            return Ok(());
        };
        let fields = &header[MAGIC.len()..];
        let field = |i: usize| u32::from_le_bytes(fields[i..i + 4].try_into().unwrap()) as usize;
        let size = field(36);
        let body_size = field(44);
        let plan_size = field(48);
        if size > rest || body_size > rest - size || plan_size > rest - size - body_size {
            return Ok(());
        }
        // Exact hits skip the code and IR snapshots. Edits seek past the executable.
        if size != 0 && fields[..32] == self.revision.exact {
            let mut artifact = vec![0; size];
            file.read_exact(&mut artifact)?;
            let mut checksum = [0; 32];
            file.read_exact(&mut checksum)?;
            let digest = Sha256::new()
                .chain_update(header)
                .chain_update(&artifact)
                .finalize();
            if digest[..] == checksum {
                self.hit = Some((artifact, field(32), field(40)));
            }
            return Ok(());
        }
        file.seek(SeekFrom::Current((size + 32) as i64))?;
        let mut snapshot = vec![0; body_size];
        file.read_exact(&mut snapshot)?;
        if let Some(bodies) = BodyCache::from_trusted_snapshot(&snapshot, self.syntax.compiler) {
            self.bodies = bodies;
        }
        drop(snapshot);
        // The plan section is optional. Its checksum is verified by decode.
        // Keep compiler identity separate from artifact and semantic keys.
        if plan_size > 0 && self.plans.is_some() && plan_size <= MAX_SEMANTIC + 72 {
            let mut data = vec![0; plan_size];
            file.read_exact(&mut data)?;
            if let Some(plans) = data
                .strip_prefix(&self.syntax.compiler[..])
                .and_then(OptimizationCache::decode)
            {
                self.plans = Some(plans);
            }
        } else {
            file.seek(SeekFrom::Current(plan_size as i64))?;
        }
        // Semantic evidence has an independent checksum and declaration key.
        // A damaged Wasm section need not discard matching checked bodies.
        if let Some(size) = (rest - size - body_size - plan_size)
            .checked_sub(32)
            .filter(|&n| n <= MAX_SEMANTIC)
        {
            let mut data = vec![0; size];
            file.read_exact(&mut data)?;
            let mut checksum = [0; 32];
            file.read_exact(&mut checksum)?;
            if Sha256::digest(&data)[..] == checksum {
                self.semantic = data;
            }
        }
        Ok(())
    }

    pub(super) fn lower(
        &mut self,
        project: &Project,
        r: &Resolution,
    ) -> Option<memobits_ir::Program> {
        let mut index = semantic::Index::new(self.revision.context, r);
        let program = index.restore(project, r, &self.semantic);
        if program.is_none() {
            self.semantic = Vec::new();
        }
        self.index = Some(index);
        program
    }

    pub(super) fn take_artifact(&mut self) -> Option<(Vec<u8>, usize)> {
        let (bytes, exports, count) = self.hit.take()?;
        self.syntax.report();
        eprintln!("Build cache hit. Wasm bodies reused: {count}/{count}");
        Some((bytes, exports))
    }

    pub(super) fn commit(
        self,
        artifact: &[u8],
        exports: usize,
        program: &memobits_ir::Program,
    ) -> CliResult<()> {
        self.syntax.report();
        if let Some(index) = &self.index {
            if index.reused > 0 {
                eprintln!("Checked bodies reused: {}", index.reused);
            }
        }
        let body_count = self.bodies.len();
        eprintln!("Wasm bodies reused: {}/{body_count}", self.bodies.hits());
        let Some(snapshot) = self.bodies.snapshot(self.syntax.compiler) else {
            return Ok(());
        };
        // Do not retain decoded bodies while allocating the final generation.
        drop(self.bodies);
        let Some(remaining) =
            BodyCache::MAX_BYTES.checked_sub(syntax::HEADER + 32 + snapshot.len())
        else {
            return Ok(());
        };
        let artifact = if artifact.len() <= remaining {
            artifact
        } else {
            &[]
        };
        let plan = self
            .plans
            .map(|cache| cache.encode())
            .filter(|data| data.len() + 32 <= remaining - artifact.len());
        let plan_size = plan.as_ref().map_or(0, |p| p.len() + 32);
        let syntax_budget = remaining - artifact.len() - plan_size;
        let frame = self.syntax.snapshot(syntax_budget);
        let syntax_size = frame.as_ref().map_or(0, syntax::Snapshot::len);
        // Reused records usually fill a similar budget on the next edit.
        let prior = (self.semantic.len() + 32).min(syntax_budget - syntax_size);
        let mut bytes = Vec::with_capacity(
            syntax::HEADER + syntax_size + artifact.len() + 32 + snapshot.len() + plan_size + prior,
        );
        bytes.extend_from_slice(MAGIC);
        bytes.extend(self.revision.exact);
        bytes.extend((exports as u32).to_le_bytes());
        bytes.extend((artifact.len() as u32).to_le_bytes());
        bytes.extend((body_count as u32).to_le_bytes());
        bytes.extend((snapshot.len() as u32).to_le_bytes());
        bytes.extend((plan_size as u32).to_le_bytes());
        bytes.extend((syntax_size as u32).to_le_bytes());
        debug_assert_eq!(bytes.len(), syntax::HEADER);
        let checksum = Sha256::new()
            .chain_update(&bytes)
            .chain_update(artifact)
            .finalize();
        if let Some(frame) = frame {
            frame.append_to(&mut bytes);
        }
        drop(self.syntax.modules);
        drop(self.syntax.exports);
        debug_assert_eq!(bytes.len(), syntax::HEADER + syntax_size);
        bytes.extend_from_slice(artifact);
        bytes.extend(checksum);
        bytes.extend_from_slice(&snapshot);
        drop(snapshot);
        if let Some(plan) = plan {
            bytes.extend(self.syntax.compiler);
            bytes.extend(plan);
        }
        if let Some(index) = self.index {
            let start = bytes.len();
            let budget = BodyCache::MAX_BYTES
                .saturating_sub(start + 32)
                .min(MAX_SEMANTIC);
            index.encode(program, &mut bytes, budget, &self.semantic);
            if bytes.len() > start {
                bytes.extend(Sha256::digest(&bytes[start..]));
            }
        }
        super::artifacts::write_atomically(&self.syntax.path, &bytes)
    }
}

fn open_cache(path: &Path) -> io::Result<Option<fs::File>> {
    match fs::symlink_metadata(path) {
        Ok(m) if !m.is_file() => {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "expected a regular cache file",
            ))
        }
        Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(None),
        Err(e) => return Err(e),
        _ => {}
    }
    fs::File::open(path).map(Some)
}
