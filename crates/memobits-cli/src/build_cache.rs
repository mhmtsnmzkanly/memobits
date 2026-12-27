//! Explicit trusted build storage. Source execution never consults this file.
mod semantic;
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
    path::{Path, PathBuf},
};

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
    flags: [bool; 10],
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
        flags,
    ));
    let mut hash = Inputs::default();
    context.hash(&mut hash);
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
    path: PathBuf,
    compiler: Key,
    revision: Revision,
    semantic: Vec<u8>,
    index: Option<semantic::Index>,
    hit: Option<(Vec<u8>, usize, usize)>,
}

const MAX_SEMANTIC: usize = 8 * 1024 * 1024;
const MAGIC: &[u8] = b"MB-build-5";
pub(super) const FILE: &str = "memobits-v1.bodies";

impl Store {
    pub(super) fn open(dir: &Path, revision: Revision, optimize: bool) -> CliResult<Self> {
        let path = dir.join(FILE);
        let compiler = Sha256::digest(env!("MB_BACKEND_ID").as_bytes()).into();
        let mut store = Self {
            path,
            compiler,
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
                return Err(CliError::file(store.path.display(), error));
            }
        }
        Ok(store)
    }

    fn restore(&mut self) -> io::Result<()> {
        let Some(mut file) = open_cache(&self.path)? else {
            return Ok(());
        };
        let len = file.metadata()?.len();
        if len > BodyCache::MAX_BYTES as u64 {
            return Ok(());
        }
        self.read_sections(&mut file, len as usize)
    }

    fn read_sections(&mut self, file: &mut (impl Read + Seek), len: usize) -> io::Result<()> {
        let mut header = [0; MAGIC.len() + 52];
        file.read_exact(&mut header)?;
        let Some(fields) = header.strip_prefix(MAGIC) else {
            return Ok(());
        };
        let field = |i: usize| u32::from_le_bytes(fields[i..i + 4].try_into().unwrap()) as usize;
        let size = field(36);
        let body_size = field(44);
        let plan_size = field(48);
        let Some(rest) = len.checked_sub(header.len() + 32) else {
            return Ok(());
        };
        if size > rest || body_size > rest - size || plan_size > rest - size - body_size {
            return Ok(());
        }
        // Exact hits never read the snapshots. Edits seek past the executable.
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
        file.seek(SeekFrom::Start((header.len() + size + 32) as u64))?;
        let mut snapshot = vec![0; body_size];
        file.read_exact(&mut snapshot)?;
        if let Some(bodies) = BodyCache::from_trusted_snapshot(&snapshot, self.compiler) {
            self.bodies = bodies;
        }
        drop(snapshot);
        // The plan section is optional. Its checksum is verified by decode.
        // Keep compiler identity separate from artifact and semantic keys.
        if plan_size > 0 && self.plans.is_some() && plan_size <= MAX_SEMANTIC + 72 {
            let mut data = vec![0; plan_size];
            file.read_exact(&mut data)?;
            if let Some(plans) = data
                .strip_prefix(&self.compiler[..])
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

    pub(super) fn artifact(&self) -> Option<(&[u8], usize)> {
        let (bytes, exports, count) = self.hit.as_ref()?;
        eprintln!("Build cache hit. Wasm bodies reused: {count}/{count}");
        Some((bytes, *exports))
    }

    pub(super) fn commit(
        self,
        artifact: &[u8],
        exports: usize,
        program: &memobits_ir::Program,
    ) -> CliResult<()> {
        if let Some(index) = &self.index {
            if index.reused > 0 {
                eprintln!("Checked bodies reused: {}", index.reused);
            }
        }
        eprintln!(
            "Wasm bodies reused: {}/{}",
            self.bodies.hits(),
            self.bodies.len()
        );
        let Some(snapshot) = self.bodies.snapshot(self.compiler) else {
            return Ok(());
        };
        let mut bytes = MAGIC.to_vec();
        bytes.extend(self.revision.exact);
        bytes.extend((exports as u32).to_le_bytes());
        let Some(remaining) =
            BodyCache::MAX_BYTES.checked_sub(bytes.len() + 16 + 32 + snapshot.len())
        else {
            return Ok(());
        };
        let artifact = if artifact.len() <= remaining {
            artifact
        } else {
            &[]
        };
        bytes.extend((artifact.len() as u32).to_le_bytes());
        bytes.extend((self.bodies.len() as u32).to_le_bytes());
        bytes.extend((snapshot.len() as u32).to_le_bytes());
        let plan = self
            .plans
            .map(|cache| cache.encode())
            .filter(|data| data.len() + 32 <= remaining - artifact.len());
        let plan_size = plan.as_ref().map_or(0, |p| p.len() + 32);
        bytes.extend((plan_size as u32).to_le_bytes());
        // Reused records usually fill a similar budget on the next edit.
        let prior = (self.semantic.len() + 32).min(remaining - artifact.len());
        bytes.reserve(artifact.len() + 32 + snapshot.len() + plan_size + prior);
        bytes.extend_from_slice(artifact);
        bytes.extend(Sha256::digest(&bytes));
        bytes.extend_from_slice(&snapshot);
        drop(snapshot);
        if let Some(plan) = plan {
            bytes.extend(self.compiler);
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
        super::artifacts::write_atomically(&self.path, &bytes)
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
