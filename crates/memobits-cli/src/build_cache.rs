//! Explicit trusted build storage. Source execution never consults this file.
use super::errors::{CliError, CliResult};
use memobits_project::{BinaryPackageArtifact, Project};
use memobits_resolve::Resolution;
use memobits_wasm::BodyCache;
use sha2::{Digest, Sha256};
use std::{
    fs,
    hash::{Hash, Hasher},
    io::{self, BufWriter, Read, Write},
    path::{Path, PathBuf},
};

type Key = [u8; 32];

// Combine small AST fields before hashing. Bound temporary space even for
// large embedded resources. The format is private to one compiler build.
struct Inputs(BufWriter<Sha256>);
impl Hasher for Inputs {
    fn write(&mut self, bytes: &[u8]) {
        self.0
            .write_all(&(bytes.len() as u64).to_le_bytes())
            .unwrap();
        self.0.write_all(bytes).unwrap();
    }
    fn finish(&self) -> u64 {
        let mut h = self.0.get_ref().clone();
        h.update(self.0.buffer());
        u64::from_le_bytes(h.finalize()[..8].try_into().unwrap())
    }
}

pub(super) fn revision_key(
    project: &Project,
    r: &Resolution,
    deps: &[BinaryPackageArtifact],
    flags: [bool; 9],
) -> Key {
    let mut digest = Inputs(BufWriter::new(Sha256::new()));
    // Include expanded syntax as well as source bytes. Embedded data can
    // change with no edit to the source, and traps use original locations.
    (
        env!("MB_BACKEND_ID"),
        project,
        &r.package,
        &r.module_packages,
        &r.module_namespaces,
        &r.module_preludes,
        &r.binary_imports,
        &r.modules,
        &r.module_imports,
        deps,
        flags,
    )
        .hash(&mut digest);
    digest.0.flush().unwrap();
    digest.0.get_ref().clone().finalize().into()
}

pub(super) struct Store {
    pub(super) bodies: BodyCache,
    path: PathBuf,
    compiler: Key,
    revision: Key,
    hit: Option<(Vec<u8>, usize, usize)>,
}

const MAGIC: &[u8] = b"MB-build-2";

impl Store {
    pub(super) fn open(dir: &Path, revision: Key) -> CliResult<Self> {
        let path = dir.join("memobits-v1.bodies");
        let compiler = Sha256::digest(env!("MB_BACKEND_ID").as_bytes()).into();
        let mut store = Self {
            path,
            compiler,
            revision,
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
        let (bytes, checksum) = input.split_at(input.len().checked_sub(32)?);
        if &Sha256::digest(bytes)[..] != checksum {
            return None;
        }
        let (header, tail) = bytes.strip_prefix(MAGIC)?.split_at_checked(44)?;
        let exports = u32::from_le_bytes(header[32..36].try_into().ok()?) as usize;
        let size = u32::from_le_bytes(header[36..40].try_into().ok()?) as usize;
        let count = u32::from_le_bytes(header[40..44].try_into().ok()?) as usize;
        let (artifact, snapshot) = tail.split_at_checked(size)?;
        if !artifact.is_empty() && header[..32] == self.revision {
            // Compiler identity is part of the revision. Skip decoding
            // the redundant body index and its trap tables on a full hit.
            self.hit = Some((artifact.to_vec(), exports, count));
        } else {
            self.bodies = BodyCache::from_trusted_snapshot(snapshot, self.compiler)?;
        }
        Some(())
    }

    pub(super) fn artifact(&self) -> Option<(&[u8], usize)> {
        let (bytes, exports, count) = self.hit.as_ref()?;
        eprintln!("Build cache hit. Wasm bodies reused: {count}/{count}");
        Some((bytes, *exports))
    }

    pub(super) fn commit(self, artifact: &[u8], exports: usize) -> CliResult<()> {
        eprintln!(
            "Wasm bodies reused: {}/{}",
            self.bodies.hits(),
            self.bodies.len()
        );
        let Some(snapshot) = self.bodies.snapshot(self.compiler) else {
            return Ok(());
        };
        let mut bytes = MAGIC.to_vec();
        bytes.extend(self.revision);
        bytes.extend((exports as u32).to_le_bytes());
        let Some(remaining) =
            BodyCache::MAX_BYTES.checked_sub(bytes.len() + 8 + 32 + snapshot.len())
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
        bytes.extend_from_slice(artifact);
        bytes.extend_from_slice(&snapshot);
        drop(snapshot);
        bytes.extend(Sha256::digest(&bytes));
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
