//! One generation of compiled function bodies. Module planning, validation,
//! adapters and artifact packaging always run again.
use super::*;
use sha2::{Digest, Sha256};
use std::hash::{Hash, Hasher};

pub(super) type Key = [u8; 32];
/// A private-build key. Batch tiny derived Hash writes into SHA-256 blocks
/// and distinguish consecutive fields without eight bytes per short field.
#[derive(Default)]
pub struct BuildFingerprint {
    state: Sha256,
    buffer: Vec<u8>,
}
impl BuildFingerprint {
    pub fn key(mut self) -> [u8; 32] {
        self.state.update(&self.buffer);
        self.state.finalize().into()
    }
}
impl Hasher for BuildFingerprint {
    fn write(&mut self, bytes: &[u8]) {
        if self.buffer.len() >= 8192 {
            self.state.update(&self.buffer);
            self.buffer.clear();
        }
        if bytes.len() < 255 {
            self.buffer.push(bytes.len() as u8);
        } else {
            self.buffer.push(255);
            self.buffer
                .extend_from_slice(&(bytes.len() as u64).to_le_bytes());
        }
        if bytes.len() >= 8192 {
            self.state.update(&self.buffer);
            self.buffer.clear();
            self.state.update(bytes);
        } else {
            self.buffer.extend_from_slice(bytes);
        }
    }
    fn finish(&self) -> u64 {
        let digest = self.state.clone().chain_update(&self.buffer).finalize();
        u64::from_le_bytes(digest[..8].try_into().unwrap())
    }
}
pub(super) fn key(input: impl Hash) -> Key {
    let mut hash = BuildFingerprint::default();
    input.hash(&mut hash);
    hash.key()
}

#[derive(Default)]
pub struct BodyCache {
    entries: BTreeMap<u32, Entry>,
    reused: usize,
    pub(super) function_names: bool,
}

struct Entry {
    key: Key,
    bytes: Vec<u8>,
    sites: Vec<Span>,
}

impl BodyCache {
    /// Include a standard Wasm function name section in subsequent emissions.
    /// This option does not affect body reuse and is omitted from snapshots.
    pub fn set_function_names(&mut self, enabled: bool) {
        self.function_names = enabled;
    }

    pub fn hits(&self) -> usize {
        self.reused
    }
    pub fn len(&self) -> usize {
        self.entries.len()
    }
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    pub(super) fn begin(&mut self, reachable: &BTreeSet<u32>, program: &Program) {
        self.reused = 0;
        self.entries.retain(|id, _| {
            reachable.contains(id) && host_import(&program.functions[*id as usize]).is_none()
        });
    }

    pub(super) fn replay(
        &mut self,
        id: u32,
        key: Key,
        code: &mut CodeSection,
        traps: &mut Traps,
    ) -> bool {
        let Some(saved) = self.entries.get(&id).filter(|s| s.key == key) else {
            return false;
        };
        code.raw(&saved.bytes);
        traps.spans.extend_from_slice(&saved.sites);
        self.reused += 1;
        true
    }
    pub(super) fn record(&mut self, id: u32, key: Key, bytes: Vec<u8>, sites: &[Span]) {
        self.entries.insert(
            id,
            Entry {
                key,
                bytes,
                sites: sites.to_vec(),
            },
        );
    }

    /// Snapshots are private to a trusted compiler installation. The caller
    /// supplies its executable identity. A checksum detects accidental damage.
    pub const MAX_BYTES: usize = 64 * 1024 * 1024;
    const MAGIC: &'static [u8] = b"MB-body-2";

    pub fn snapshot(&self, compiler: Key) -> Option<Vec<u8>> {
        // Include the compiler key and trailing digest before allocating.
        let mut size = Self::MAGIC.len() + 64;
        for entry in self.entries.values() {
            size = size
                .checked_add(44)?
                .checked_add(entry.bytes.len())?
                .checked_add(entry.sites.len().checked_mul(20)?)?;
            if size > Self::MAX_BYTES {
                return None;
            }
        }
        let mut out = Vec::with_capacity(size);
        out.extend_from_slice(Self::MAGIC);
        out.extend(compiler);
        for (&id, entry) in &self.entries {
            out.extend(id.to_le_bytes());
            out.extend(entry.key);
            out.extend((entry.bytes.len() as u32).to_le_bytes());
            out.extend((entry.sites.len() as u32).to_le_bytes());
            out.extend_from_slice(&entry.bytes);
            for site in &entry.sites {
                out.extend(site.source.0.to_le_bytes());
                out.extend((site.start as u64).to_le_bytes());
                out.extend((site.end as u64).to_le_bytes());
            }
        }
        out.extend(Sha256::digest(&out));
        debug_assert_eq!(out.len(), size);
        Some(out)
    }

    /// Only load snapshots from a trusted directory. Integrity checks do
    /// not authenticate a writer with access to executable build outputs.
    pub fn from_trusted_snapshot(input: &[u8], compiler: Key) -> Option<Self> {
        fn take<const N: usize>(data: &mut &[u8]) -> Option<[u8; N]> {
            let (bytes, rest) = data.split_at_checked(N)?;
            *data = rest;
            bytes.try_into().ok()
        }
        if input.len() > Self::MAX_BYTES {
            return None;
        }
        let (bytes, checksum) = input.split_at(input.len().checked_sub(32)?);
        if &Sha256::digest(bytes)[..] != checksum {
            return None;
        }
        let mut data = bytes.strip_prefix(Self::MAGIC)?.strip_prefix(&compiler)?;
        let mut entries = BTreeMap::new();
        while !data.is_empty() {
            let id = u32::from_le_bytes(take(&mut data)?);
            let key = take(&mut data)?;
            let len = u32::from_le_bytes(take(&mut data)?) as usize;
            let count = u32::from_le_bytes(take(&mut data)?) as usize;
            let (body, rest) = data.split_at_checked(len)?;
            data = rest;
            if len == 0 || count > data.len() / 20 || entries.contains_key(&id) {
                return None;
            }
            let mut sites = Vec::with_capacity(count);
            for _ in 0..count {
                let source = memobits_diagnostics::SourceId(u32::from_le_bytes(take(&mut data)?));
                let start = u64::from_le_bytes(take(&mut data)?).try_into().ok()?;
                let end = u64::from_le_bytes(take(&mut data)?).try_into().ok()?;
                if start > end {
                    return None;
                }
                sites.push(Span { source, start, end });
            }
            entries.insert(
                id,
                Entry {
                    key,
                    bytes: body.to_vec(),
                    sites,
                },
            );
        }
        Some(Self {
            entries,
            ..Self::default()
        })
    }
}

#[test]
fn snapshot_size_includes_sites_and_both_keys() {
    let mut cache = BodyCache::default();
    let compiler = [7; 32];
    let site = Span {
        source: memobits_diagnostics::SourceId(3),
        start: 2,
        end: 9,
    };
    for id in 0..2 {
        cache.entries.insert(
            id,
            Entry {
                key: [9; 32],
                bytes: vec![1; 17],
                sites: vec![site; 3],
            },
        );
    }
    let bytes = cache.snapshot(compiler).unwrap();
    assert_eq!(
        bytes.len(),
        BodyCache::MAGIC.len() + 64 + 2 * (44 + 17 + 60)
    );
    let restored = BodyCache::from_trusted_snapshot(&bytes, compiler).unwrap();
    assert_eq!(restored.snapshot(compiler).unwrap(), bytes);
    assert!(BodyCache::from_trusted_snapshot(&bytes, [0; 32]).is_none());
}
