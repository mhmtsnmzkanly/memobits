//! The only cache evidence needed before graph construction. The same opened
//! generation supplies later artifact and body lookups after resolution.
use super::{open_cache, BodyCache, CliError, CliResult, Digest, Key, Sha256, FILE, MAGIC};
use std::{
    fs::File,
    io::{self, Read},
    path::{Path, PathBuf},
};

pub(super) const HEADER: usize = MAGIC.len() + 56;
const MAX_SYNTAX: usize = 8 * 1024 * 1024 + 4 + 64;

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
        if data.len() < 68 {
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

    pub(super) fn snapshot(&self, budget: usize) -> Vec<u8> {
        let mut data = Vec::new();
        if budget < 68 || (self.exports.is_empty() && self.modules.is_empty()) {
            return data;
        }
        let exports = self.exports.trusted_snapshot();
        if exports.len() + 68 > budget {
            return data;
        }
        data.extend(self.compiler);
        data.extend((exports.len() as u32).to_le_bytes());
        data.extend(exports);
        let modules = self.modules.trusted_snapshot();
        if data.len() + modules.len() + 32 <= budget.min(MAX_SYNTAX) {
            data.extend(modules);
        }
        data.extend(Sha256::digest(&data));
        data
    }
}
