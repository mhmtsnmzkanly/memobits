//! Single-generation storage for successful file parses. The caller validates
//! the compiler identity and checksum before restoring this private format.
use crate::{resolve_with_packages, ParseSource, Resolution, Target};
use memobits_diagnostics::SourceId;
use memobits_project::PackageCompilation;
use memobits_syntax::{parse, ParseResult};
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;
use std::io::{self, Write};
use std::path::PathBuf;

const HEADER: usize = 4 + 4 + 32; // Source ID, encoded length, SHA-256 of the current text.
const MAX_MODULES: usize = 4096;
const MAX_BYTES: usize = 6 << 20;

/// A file's raw syntax depends on the parser and the exact text. The
/// original source ID travels with the encoded bytes so every decode can
/// bind spans to the current file. Paths, namespaces and target-specific
/// filtering are applied anew by the loader. No overlays, synthetic modules,
/// expanded resources, warnings or errors are persisted.
///
/// Like source parsing and resolution, encoding and decoding walk nested
/// syntax recursively. Use the compiler worker stack for deep programs.
#[derive(Default)]
pub struct ModuleCache {
    entries: BTreeMap<[u8; 32], Entry>,
    size: usize,
    hits: usize,
    rebased: usize,
}

struct Entry {
    origin: SourceId,
    tree: Box<[u8]>,
}

impl Entry {
    fn decode(&self, source: SourceId) -> Option<ParseResult> {
        let ((module, loop_labels), []) = postcard::take_from_bytes(&self.tree).ok()? else {
            return None;
        };
        let parsed = ParseResult {
            module,
            loop_labels,
            diagnostics: Vec::new(),
            warnings: Vec::new(),
        };
        if self.origin == source {
            Some(parsed)
        } else {
            parsed.rebase_source(self.origin, source)
        }
    }
}

impl ModuleCache {
    /// Successful decodes, including repeated identical inputs in one resolve.
    pub fn hits(&self) -> usize {
        self.hits
    }

    /// Hits rebound from the encoded origin to a different source ID.
    pub fn rebased(&self) -> usize {
        self.rebased
    }

    pub fn len(&self) -> usize {
        self.entries.len()
    }

    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    /// Revisit every current input. Keep only reachable, eligible parses for
    /// the next build. Moving an encoded entry never clones the syntax tree.
    pub fn resolve(
        &mut self,
        compilation: &PackageCompilation,
        target: Target,
        sources: &BTreeMap<PathBuf, String>,
    ) -> Resolution {
        let mut build = Build {
            previous: std::mem::take(self),
            next: self,
        };
        resolve_with_packages(
            &compilation.project,
            target,
            Some(compilation),
            sources,
            Some(&mut build),
        )
    }

    /// Serialize at most 6 MiB for the caller's private compiler-specific cache.
    pub fn trusted_snapshot(&self) -> Vec<u8> {
        let mut bytes = Vec::new();
        self.append_trusted_snapshot(&mut bytes);
        bytes
    }

    /// Exact byte count of the private snapshot, including entry headers.
    pub fn trusted_snapshot_len(&self) -> usize {
        self.size
    }

    /// Append the same bytes as `trusted_snapshot` to a cache generation.
    /// The caller supplies compiler identification and integrity checks.
    pub fn append_trusted_snapshot(&self, bytes: &mut Vec<u8>) {
        bytes.reserve(self.size);
        for (digest, entry) in &self.entries {
            bytes.extend(entry.origin.0.to_le_bytes());
            bytes.extend((entry.tree.len() as u32).to_le_bytes());
            bytes.extend(digest);
            bytes.extend_from_slice(&entry.tree);
        }
    }

    /// Restore only a trusted, checksum-verified snapshot from this compiler.
    /// Check framing here and defer decoding until the text digest matches.
    pub fn from_trusted_snapshot(mut bytes: &[u8]) -> Option<Self> {
        if bytes.len() > MAX_BYTES {
            return None;
        }
        let mut cache = Self::default();
        while !bytes.is_empty() {
            let (header, rest) = bytes.split_at_checked(HEADER)?;
            let id = u32::from_le_bytes(header[..4].try_into().ok()?);
            let size = u32::from_le_bytes(header[4..8].try_into().ok()?) as usize;
            let digest: [u8; 32] = header[8..].try_into().ok()?;
            if size == 0
                || cache.entries.len() == MAX_MODULES
                || cache.entries.contains_key(&digest)
            {
                return None;
            }
            let (tree, tail) = rest.split_at_checked(size)?;
            cache.insert(
                digest,
                Entry {
                    origin: SourceId(id),
                    tree: tree.into(),
                },
            );
            bytes = tail;
        }
        Some(cache)
    }

    fn insert(&mut self, digest: [u8; 32], entry: Entry) {
        self.size += HEADER + entry.tree.len();
        self.entries.insert(digest, entry);
    }
}

struct Build<'a> {
    previous: ModuleCache,
    next: &'a mut ModuleCache,
}

impl ParseSource for Build<'_> {
    fn parse(&mut self, _: &str, source: SourceId, text: &str, from_disk: bool) -> ParseResult {
        let room = MAX_BYTES.saturating_sub(self.next.size + HEADER);
        if !from_disk || text.len() > MAX_BYTES || room == 0 || self.next.len() == MAX_MODULES {
            return parse(source, text);
        }
        let digest: [u8; 32] = Sha256::digest(text).into();
        if let Some(entry) = self.previous.entries.remove(&digest) {
            if let Some(result) = entry.decode(source) {
                self.next.hits += 1;
                self.next.rebased += usize::from(source != entry.origin);
                if entry.tree.len() <= room {
                    self.next.insert(digest, entry);
                }
                return result;
            }
        } else if let Some(entry) = self.next.entries.get(&digest) {
            // Identical files share encoded bytes, never a mutable AST.
            if let Some(result) = entry.decode(source) {
                self.next.hits += 1;
                self.next.rebased += usize::from(source != entry.origin);
                return result;
            }
            return parse(source, text);
        }

        let result = parse(source, text);
        if result.diagnostics.is_empty() && result.warnings.is_empty() {
            let writer = Bounded {
                bytes: Vec::new(),
                limit: room,
            };
            if let Ok(data) = postcard::to_io(&(&result.module, &result.loop_labels), writer) {
                self.next.insert(
                    digest,
                    Entry {
                        origin: source,
                        tree: data.bytes.into_boxed_slice(),
                    },
                );
            }
        }
        result
    }
}

struct Bounded {
    bytes: Vec<u8>,
    limit: usize,
}

impl Write for Bounded {
    fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
        if bytes.len() > self.limit - self.bytes.len() {
            return Err(io::ErrorKind::WriteZero.into());
        }
        self.bytes.extend_from_slice(bytes);
        Ok(bytes.len())
    }

    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn appending_a_snapshot_preserves_the_prefix_and_exact_framing() {
        let prefix = b"generation";
        let mut output = prefix.to_vec();
        let mut cache = ModuleCache::default();
        cache.append_trusted_snapshot(&mut output);
        assert_eq!(output.as_slice(), prefix);
        assert_eq!(cache.trusted_snapshot_len(), 0);

        let mut build = Build {
            previous: ModuleCache::default(),
            next: &mut cache,
        };
        assert!(build
            .parse("one", SourceId(7), "", true)
            .diagnostics
            .is_empty());
        assert!(build
            .parse("two", SourceId(3), " ", true)
            .diagnostics
            .is_empty());
        assert_eq!(cache.len(), 2);
        let snapshot = cache.trusted_snapshot();
        assert_eq!(cache.trusted_snapshot_len(), snapshot.len());
        output.reserve_exact(snapshot.len());
        let start = output.as_ptr();
        cache.append_trusted_snapshot(&mut output);
        assert_eq!(output.as_ptr(), start);
        assert_eq!(&output[..prefix.len()], prefix);
        assert_eq!(&output[prefix.len()..], snapshot);
        let restored = ModuleCache::from_trusted_snapshot(&output[prefix.len()..]).unwrap();
        assert_eq!(restored.len(), 2);
        assert_eq!(restored.trusted_snapshot(), snapshot);
    }

    #[test]
    fn guide_and_portable_modules_round_trip_with_labels_and_spans() {
        std::thread::Builder::new()
            .stack_size(256 << 20)
            .spawn(|| {
                let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"));
                for path in ["../../examples/guide", "../memobits-core/portable"] {
                    let project = memobits_project::Project::load(root.join(path), None).unwrap();
                    assert!(!project.modules.is_empty());
                    for (i, module) in project.modules.iter().enumerate() {
                        let source = SourceId(i as u32);
                        let text = std::fs::read_to_string(&module.path).unwrap();
                        let mut first = ModuleCache::default();
                        let raw = Build {
                            previous: ModuleCache::default(),
                            next: &mut first,
                        }
                        .parse("sample", source, &text, true);
                        assert!(raw.diagnostics.is_empty(), "{:?}", raw.diagnostics);
                        let mut second = ModuleCache::default();
                        let shifted = SourceId(u32::MAX - source.0);
                        let restored = Build {
                            previous: ModuleCache::from_trusted_snapshot(&first.trusted_snapshot())
                                .unwrap(),
                            next: &mut second,
                        }
                        .parse("sample", shifted, &text, true);
                        assert_eq!(
                            (second.hits(), second.rebased()),
                            (1, 1),
                            "{}",
                            module.path.display()
                        );
                        let cold = parse(shifted, &text);
                        assert_eq!(restored.module, cold.module);
                        assert_eq!(restored.loop_labels, cold.loop_labels);
                        assert_eq!(restored.warnings, cold.warnings);
                        assert_eq!(restored.diagnostics, cold.diagnostics);
                    }
                }
            })
            .unwrap()
            .join()
            .unwrap();
    }

    #[test]
    fn identical_files_share_one_encoded_origin_across_repeated_renumbering() {
        let text =
            "fn f() { loop outer: i in 0..3 { loop if true { continue outer; } break outer; } }";
        let mut cache = ModuleCache::default();
        for (i, id) in [127, 128, 128, 16384, 127].into_iter().enumerate() {
            let previous = ModuleCache::from_trusted_snapshot(&cache.trusted_snapshot()).unwrap();
            cache = ModuleCache::default();
            let mut build = Build {
                previous,
                next: &mut cache,
            };
            let source = SourceId(id);
            let mut first = build.parse("one", source, text, true);
            let cold = parse(source, text);
            assert_eq!(first.module, cold.module);
            assert_eq!(first.loop_labels, cold.loop_labels);
            first.module.items.clear();
            let other = SourceId(id + 1);
            let second = build.parse("two", other, text, true);
            let cold = parse(other, text);
            assert_eq!(second.module, cold.module);
            assert_eq!(second.loop_labels, cold.loop_labels);
            assert_eq!(cache.len(), 1);
            assert_eq!(cache.hits(), 1 + usize::from(i > 0));
            assert_eq!(cache.rebased(), 1 + usize::from(id != 127));
            assert_eq!(cache.size, cache.trusted_snapshot().len());
        }
    }

    #[test]
    fn rejecting_expanded_bytes_preserves_following_expression_tags() {
        use memobits_syntax::ExprKind;
        let expanded = ExprKind::EmbeddedBytes(std::sync::Arc::from([1, 2, 3]));
        assert!(postcard::to_allocvec(&expanded).is_err());
        for expr in [
            ExprKind::CharLiteral('λ'),
            ExprKind::Bool(false),
            ExprKind::Interpolation(vec![]),
            ExprKind::Path(vec!["name".into()]),
        ] {
            let bytes = postcard::to_allocvec(&expr).unwrap();
            let (decoded, tail) = postcard::take_from_bytes::<ExprKind>(&bytes).unwrap();
            assert!(tail.is_empty());
            assert_eq!(decoded, expr);
        }
    }

    #[test]
    fn bad_framing_is_rejected_and_an_invalid_tree_is_a_miss() {
        let mut bytes = vec![0; HEADER];
        assert!(ModuleCache::from_trusted_snapshot(&bytes).is_none());
        bytes[4..8].copy_from_slice(&1u32.to_le_bytes());
        bytes[8..].copy_from_slice(&Sha256::digest([]));
        assert!(ModuleCache::from_trusted_snapshot(&bytes).is_none());
        bytes.push(0xff);
        assert!(ModuleCache::from_trusted_snapshot(&bytes.repeat(2)).is_none());
        assert!(ModuleCache::from_trusted_snapshot(&vec![0; MAX_BYTES + 1]).is_none());
        let mut next = ModuleCache::default();
        let mut build = Build {
            previous: ModuleCache::from_trusted_snapshot(&bytes).unwrap(),
            next: &mut next,
        };
        let result = build.parse("sample", SourceId(0), "", true);
        assert!(result.diagnostics.is_empty());
        assert_eq!((next.hits(), next.len()), (0, 1));
    }

    #[test]
    fn exhausted_budget_does_not_publish_a_partial_tree() {
        let mut next = ModuleCache {
            size: MAX_BYTES - HEADER - 1,
            ..Default::default()
        };
        let mut build = Build {
            previous: ModuleCache::default(),
            next: &mut next,
        };
        let result = build.parse("sample", SourceId(0), "", true);
        assert!(result.diagnostics.is_empty());
        assert!(next.is_empty());
    }

    #[test]
    fn distinct_text_limit_survives_repeated_encoded_origins() {
        let mut bytes = Vec::new();
        let empty = parse(SourceId(0), "");
        let tree = postcard::to_allocvec(&(&empty.module, &empty.loop_labels)).unwrap();
        for i in 0..=MAX_MODULES {
            if i == MAX_MODULES {
                let full = ModuleCache::from_trusted_snapshot(&bytes).unwrap();
                assert_eq!(full.len(), MAX_MODULES);
                assert_eq!(full.trusted_snapshot().len(), bytes.len());
            }
            bytes.extend(0u32.to_le_bytes());
            bytes.extend((tree.len() as u32).to_le_bytes());
            bytes.extend(Sha256::digest(format!("// {i}")));
            bytes.extend_from_slice(&tree);
        }
        assert!(ModuleCache::from_trusted_snapshot(&bytes).is_none());
    }
}
