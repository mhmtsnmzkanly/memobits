//! Reuse the result of parsing a declaration module for export validation.
//! Alias selection, paths, permissions and diagnostics stay with the loader.
use sha2::{Digest, Sha256};
use std::{collections::BTreeMap, sync::Arc};

type Key = [u8; 32];
pub(crate) type Visibility = BTreeMap<String, bool>;

/// Distinct source contents from the last successful cached graph load.
/// An entry stores only the visibility of the first declaration of each name.
#[derive(Default)]
pub struct ExportCache {
    entries: BTreeMap<Key, Arc<Visibility>>,
    hits: usize,
}

impl ExportCache {
    pub const MAX_BYTES: usize = 2 * 1024 * 1024;

    /// Distinct retained entries reused from the preceding generation.
    pub fn hits(&self) -> usize {
        self.hits
    }

    pub fn len(&self) -> usize {
        self.entries.len()
    }

    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    /// Private build data. The caller must bind these bytes to the compiler
    /// identity and protect them with the enclosing cache checksum.
    pub fn trusted_snapshot(&self) -> Vec<u8> {
        let mut bytes = (self.len() as u32).to_le_bytes().to_vec();
        for (key, declarations) in &self.entries {
            bytes.extend(key);
            bytes.extend((declarations.len() as u32).to_le_bytes());
            for (name, public) in declarations.iter() {
                bytes.extend((name.len() as u32).to_le_bytes());
                bytes.extend_from_slice(name.as_bytes());
                bytes.push(u8::from(*public));
            }
        }
        debug_assert!(bytes.len() <= Self::MAX_BYTES);
        bytes
    }

    /// Only use data from a trusted writer after checking compiler identity
    /// and integrity. Reject malformed records without trusting stored lengths
    /// for allocation.
    pub fn from_trusted_snapshot(mut bytes: &[u8]) -> Option<Self> {
        fn take<const N: usize>(input: &mut &[u8]) -> Option<[u8; N]> {
            let (value, rest) = input.split_first_chunk()?;
            *input = rest;
            Some(*value)
        }
        if bytes.len() > Self::MAX_BYTES {
            return None;
        }
        let mut entries = BTreeMap::new();
        let count = u32::from_le_bytes(take(&mut bytes)?);
        for _ in 0..count {
            let key: Key = take(&mut bytes)?;
            if entries.last_key_value().is_some_and(|(k, _)| k >= &key) {
                return None;
            }
            let mut declarations = Visibility::new();
            let names = u32::from_le_bytes(take(&mut bytes)?);
            if names == 0 {
                return None;
            }
            for _ in 0..names {
                let len = u32::from_le_bytes(take(&mut bytes)?) as usize;
                let (name, rest) = bytes.split_at_checked(len)?;
                let name = std::str::from_utf8(name).ok()?;
                let (&public, rest) = rest.split_first()?;
                if name.is_empty()
                    || public > 1
                    || declarations
                        .last_key_value()
                        .is_some_and(|(n, _)| n.as_str() >= name)
                {
                    return None;
                }
                declarations.insert(name.to_owned(), public == 1);
                bytes = rest;
            }
            entries.insert(key, Arc::new(declarations));
        }
        bytes.is_empty().then_some(Self { entries, hits: 0 })
    }
}

/// Keep the preceding generation intact until the graph has been validated.
pub(crate) struct ExportLoad<'a> {
    previous: &'a ExportCache,
    next: &'a mut ExportCache,
    remaining: usize,
}

impl<'a> ExportLoad<'a> {
    pub(crate) fn new(previous: &'a ExportCache, next: &'a mut ExportCache) -> Self {
        Self {
            previous,
            next,
            remaining: ExportCache::MAX_BYTES - 4,
        }
    }

    pub(crate) fn lookup(
        &mut self,
        text: &str,
        parse: impl FnOnce() -> Result<Visibility, String>,
    ) -> Result<Arc<Visibility>, String> {
        let key: Key = Sha256::digest(text.as_bytes()).into();
        if let Some(current) = self.next.entries.get(&key) {
            return Ok(Arc::clone(current));
        }
        let prior = self.previous.entries.get(&key);
        let declarations = match prior {
            Some(saved) => Arc::clone(saved),
            None => Arc::new(parse()?),
        };
        // Each record has a digest, a declaration count and length-prefixed
        // names with one byte of visibility each. Never cache partial maps.
        let size = declarations.keys().fold(36usize, |size, name| {
            size.saturating_add(5).saturating_add(name.len())
        });
        if let Some(remaining) = self.remaining.checked_sub(size) {
            self.remaining = remaining;
            self.next.hits += usize::from(prior.is_some());
            self.next.entries.insert(key, Arc::clone(&declarations));
        }
        Ok(declarations)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn snapshots_require_complete_ordered_entries() {
        let mut cache = ExportCache::default();
        ExportLoad::new(&ExportCache::default(), &mut cache)
            .lookup("fixture", || {
                Ok([("a".into(), true), ("b".into(), false)].into())
            })
            .unwrap();
        let bytes = cache.trusted_snapshot();
        let restore = ExportCache::from_trusted_snapshot;
        assert_eq!(restore(&bytes).unwrap().entries, cache.entries);
        for end in 0..bytes.len() {
            assert!(restore(&bytes[..end]).is_none());
        }
        let mut trailing = bytes.clone();
        trailing.push(0);
        assert!(restore(&trailing).is_none());
        let mut duplicate = bytes.clone();
        duplicate[0] = 2;
        duplicate.extend_from_slice(&bytes[4..]);
        assert!(restore(&duplicate).is_none());
        let mut bad = bytes.clone();
        let last = bad.len() - 1;
        bad[last] = 2;
        assert!(restore(&bad).is_none());
        for invalid_name in [0xff, b'a'] {
            let mut bad = bytes.clone();
            bad[last - 1] = invalid_name;
            assert!(restore(&bad).is_none());
        }
        let mut bad = bytes;
        bad[last - 5..last - 1].fill(0xff);
        assert!(restore(&bad).is_none());
    }

    #[test]
    fn capacity_is_checked_per_whole_module() {
        let old = ExportCache::default();
        let mut next = ExportCache::default();
        let mut load = ExportLoad::new(&old, &mut next);
        let name = "x".repeat(ExportCache::MAX_BYTES - 4 - 36 - 5);
        let large = load
            .lookup("large", || {
                Ok([("a".into(), true), (name.clone(), false)].into())
            })
            .unwrap();
        assert_eq!(large.len(), 2);
        assert!(load.next.is_empty());
        load.lookup("fits", || Ok([(name, true)].into())).unwrap();
        assert_eq!(next.len(), 1);
        let mut bytes = next.trusted_snapshot();
        assert_eq!(bytes.len(), ExportCache::MAX_BYTES);
        assert!(ExportCache::from_trusted_snapshot(&bytes).is_some());
        bytes.push(0);
        assert!(ExportCache::from_trusted_snapshot(&bytes).is_none());
    }
}
