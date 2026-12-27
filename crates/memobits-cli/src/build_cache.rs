//! Explicit trusted build storage. Source execution never consults this file.
use super::errors::{CliError, CliResult};
use memobits_wasm::BodyCache;
use sha2::{Digest, Sha256};
use std::{
    fs,
    io::{self, Read},
    path::{Path, PathBuf},
};

pub(super) struct Store {
    pub(super) bodies: BodyCache,
    path: PathBuf,
    compiler: [u8; 32],
}

impl Store {
    pub(super) fn open(dir: &Path) -> CliResult<Self> {
        let path = dir.join("memobits-v1.bodies");
        let compiler = Sha256::digest(env!("MB_BACKEND_ID").as_bytes()).into();
        let bodies = load(&path, &compiler)
            .map_err(|e| CliError::file(path.display(), e))?
            .unwrap_or_default();
        Ok(Self {
            path,
            bodies,
            compiler,
        })
    }

    pub(super) fn commit(self) -> CliResult<()> {
        if self.bodies.hits() != self.bodies.len() {
            if let Some(bytes) = self.bodies.snapshot(self.compiler) {
                super::artifacts::write_atomically(&self.path, &bytes)?;
            } else {
                eprintln!("Body cache exceeds its size budget, skipping write");
            }
        }
        eprintln!(
            "Wasm bodies reused: {}/{}",
            self.bodies.hits(),
            self.bodies.len()
        );
        Ok(())
    }
}

fn load(path: &Path, compiler: &[u8; 32]) -> io::Result<Option<BodyCache>> {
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
    Ok(BodyCache::from_trusted_snapshot(&bytes, *compiler))
}
