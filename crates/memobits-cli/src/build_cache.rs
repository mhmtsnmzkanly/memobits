//! Explicit trusted build storage. Source execution never consults this file.
mod semantic;
use super::errors::{CliError, CliResult};
use memobits_project::{BinaryPackageArtifact, Project};
use memobits_resolve::Resolution;
use memobits_wasm::{BodyCache, BuildFingerprint as Inputs};
use sha2::{Digest, Sha256};
use std::{
    fs,
    hash::Hash,
    io::{self, Read},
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
    exact: Key,
}
pub(super) fn revision_key(
    project: &Project,
    r: &Resolution,
    deps: &[BinaryPackageArtifact],
    flags: [bool; 9],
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
    path: PathBuf,
    compiler: Key,
    revision: Revision,
    semantic: Vec<u8>,
    index: Option<semantic::Index>,
    hit: Option<(Vec<u8>, usize, usize)>,
}

const MAX_SEMANTIC: usize = 8 * 1024 * 1024;
const MAGIC: &[u8] = b"MB-build-3";

impl Store {
    pub(super) fn open(dir: &Path, revision: Revision) -> CliResult<Self> {
        let path = dir.join("memobits-v1.bodies");
        let compiler = Sha256::digest(env!("MB_BACKEND_ID").as_bytes()).into();
        let mut store = Self {
            path,
            compiler,
            revision,
            semantic: Vec::new(),
            index: None,
            bodies: BodyCache::default(),
            hit: None,
        };
        let data = load(&store.path).map_err(|e| CliError::file(store.path.display(), e))?;
        if let Some(bytes) = data {
            store.restore(&bytes);
        }
        Ok(store)
    }

    fn restore(&mut self, input: &[u8]) -> Option<()> {
        if input.len() > BodyCache::MAX_BYTES {
            return None;
        }
        let (header, tail) = input.strip_prefix(MAGIC)?.split_at_checked(48)?;
        let exports = u32::from_le_bytes(header[32..36].try_into().ok()?) as usize;
        let size = u32::from_le_bytes(header[36..40].try_into().ok()?) as usize;
        let count = u32::from_le_bytes(header[40..44].try_into().ok()?) as usize;
        let body_size = u32::from_le_bytes(header[44..48].try_into().ok()?) as usize;
        let (artifact, rest) = tail.split_at_checked(size)?;
        let (checksum, rest) = rest.split_at_checked(32)?;
        let (snapshot, semantic) = rest.split_at_checked(body_size)?;
        // Each section has an independent checksum. Only hash and decode
        // the executable or the edit evidence needed by this request.
        if !artifact.is_empty() && header[..32] == self.revision.exact {
            if &Sha256::digest(&input[..MAGIC.len() + header.len() + size])[..] != checksum {
                return None;
            }
            self.hit = Some((artifact.to_vec(), exports, count));
        } else {
            self.bodies = BodyCache::from_trusted_snapshot(snapshot, self.compiler)?;
            if let Some(len) = semantic
                .len()
                .checked_sub(32)
                .filter(|&len| len <= MAX_SEMANTIC)
            {
                let (data, checksum) = semantic.split_at(len);
                if &Sha256::digest(data)[..] == checksum {
                    self.semantic = data.to_vec();
                }
            }
        }
        Some(())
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
            BodyCache::MAX_BYTES.checked_sub(bytes.len() + 12 + 32 + snapshot.len())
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
        bytes.reserve(artifact.len() + 32 + snapshot.len());
        bytes.extend_from_slice(artifact);
        bytes.extend(Sha256::digest(&bytes));
        bytes.extend_from_slice(&snapshot);
        drop(snapshot);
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

fn load(path: &Path) -> io::Result<Option<Vec<u8>>> {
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
    let mut bytes = Vec::new();
    fs::File::open(path)?
        .take(BodyCache::MAX_BYTES as u64 + 1)
        .read_to_end(&mut bytes)?;
    Ok(Some(bytes))
}
