//! Function-local evidence only. Global selection, inlining and all verification
//! run on the current revision. Cached positions never authorize a rewrite.
use super::*;
use memobits_wasm::BuildFingerprint;
use std::{collections::HashMap, hash::Hash};

type Key = [u8; 32];
const LIMIT: usize = 8 * 1024 * 1024;
const MAGIC: &[u8] = b"MBPLAN01";

fn key(value: impl Hash) -> Key {
    let mut h = BuildFingerprint::default();
    value.hash(&mut h);
    h.key()
}

#[derive(Clone, Default)]
struct Evidence {
    sites: usize,
    scans: usize,
    positions: Vec<(u32, u32)>,
}

impl Evidence {
    fn collect(rule: Rule, f: &Function) -> Self {
        let mut facts = Self::default();
        if let Some(query) = query_rule(rule) {
            for (b, block) in f.blocks.iter().enumerate() {
                for (i, inst) in block.instructions.iter().enumerate() {
                    if query(&block.instructions[..=i]).is_some() {
                        facts.positions.push((b as u32, i as u32));
                        facts.scans +=
                            usize::from(matches!(inst.kind, InstructionKind::StringSearch { .. }));
                    }
                }
            }
            facts.sites = facts.positions.len();
        } else {
            facts.sites = rule.measure(std::slice::from_ref(f), None, 0).sites;
        }
        facts
    }
}

type Query = fn(&[Instruction]) -> Option<memobits_ir::ValueId>;
fn query_rule(rule: Rule) -> Option<Query> {
    match rule {
        Collections => Some(collections::repeated),
        Buffers => Some(buffers::repeated),
        _ => None,
    }
}

// One fingerprint per distinct function revision. The mask distinguishes
// missing facts from the common case of a cached zero-site decision.
const RULES: usize = ReturnCopy as usize + 1;
const HEADER: usize = 32 + 2 + 4 * (RULES + 1);

#[derive(Default)]
struct Revision {
    fingerprint: Key,
    mask: u16,
    sites: [u32; RULES],
    scans: u32,
    collections: Vec<(u32, u32)>,
    buffers: Vec<(u32, u32)>,
    used: bool,
}

impl Revision {
    fn size(&self) -> usize {
        HEADER + 8 * (self.collections.len() + self.buffers.len())
    }

    fn get(&self, rule: Rule) -> Option<Evidence> {
        if self.mask & (1 << rule as usize) == 0 {
            return None;
        }
        Some(Evidence {
            sites: self.sites[rule as usize] as usize,
            scans: if rule == Buffers {
                self.scans as usize
            } else {
                0
            },
            positions: match rule {
                Collections => self.collections.clone(),
                Buffers => self.buffers.clone(),
                _ => vec![],
            },
        })
    }

    fn insert(&mut self, rule: Rule, e: &Evidence) {
        self.mask |= 1 << rule as usize;
        self.sites[rule as usize] = e.sites as u32;
        match rule {
            Collections => self.collections.clone_from(&e.positions),
            Buffers => {
                self.buffers.clone_from(&e.positions);
                self.scans = e.scans as u32;
            }
            _ => {}
        }
    }
}

#[derive(Default)]
pub struct OptimizationCache {
    entries: Vec<Revision>,
    size: usize,
}

impl OptimizationCache {
    pub fn encode(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(self.size + MAGIC.len() + 32);
        out.extend_from_slice(MAGIC);
        for e in &self.entries {
            out.extend_from_slice(&e.fingerprint);
            out.extend_from_slice(&e.mask.to_le_bytes());
            for n in e.sites {
                out.extend_from_slice(&n.to_le_bytes());
            }
            out.extend_from_slice(&e.scans.to_le_bytes());
            for (b, i) in e.collections.iter().chain(&e.buffers) {
                out.extend_from_slice(&b.to_le_bytes());
                out.extend_from_slice(&i.to_le_bytes());
            }
        }
        let checksum = key(&out[..]);
        out.extend_from_slice(&checksum);
        out
    }

    pub fn decode(bytes: &[u8]) -> Option<Self> {
        if bytes.len() > LIMIT + MAGIC.len() + 32 {
            return None;
        }
        let (payload, checksum) = bytes.split_at(bytes.len().checked_sub(32)?);
        if key(payload) != checksum {
            return None;
        }
        let mut data = payload.strip_prefix(MAGIC)?;
        let mut cache = Self::default();
        fn take<const N: usize>(data: &mut &[u8]) -> Option<[u8; N]> {
            let bytes = data.get(..N)?.try_into().ok()?;
            *data = &data[N..];
            Some(bytes)
        }
        while !data.is_empty() {
            let mut e = Revision {
                fingerprint: take(&mut data)?,
                mask: u16::from_le_bytes(take(&mut data)?),
                ..Revision::default()
            };
            if e.mask >= 1 << RULES {
                return None;
            }
            for (i, n) in e.sites.iter_mut().enumerate() {
                *n = u32::from_le_bytes(take(&mut data)?);
                if *n as usize > MAX_UNITS || (*n != 0 && e.mask & (1 << i) == 0) {
                    return None;
                }
            }
            e.scans = u32::from_le_bytes(take(&mut data)?);
            if e.scans > e.sites[Buffers as usize] {
                return None;
            }
            for (rule, positions) in [(Collections, &mut e.collections), (Buffers, &mut e.buffers)]
            {
                let n = e.sites[rule as usize] as usize;
                if n > data.len() / 8 {
                    return None;
                }
                positions.reserve_exact(n);
                for _ in 0..n {
                    positions.push((
                        u32::from_le_bytes(take(&mut data)?),
                        u32::from_le_bytes(take(&mut data)?),
                    ));
                }
            }
            cache.size += e.size();
            cache.entries.push(e);
        }
        Some(cache)
    }
}

pub(super) struct Planning<'a> {
    cache: Option<&'a mut OptimizationCache>,
    counts: Option<&'a [u64]>,
    slots: Vec<Option<usize>>,
    index: HashMap<Key, usize>,
    types: Key,
    current: Vec<Evidence>,
    hits: usize,
    misses: usize,
}

impl<'a> Planning<'a> {
    pub(super) fn new(
        p: &Program,
        counts: Option<&'a [u64]>,
        cache: Option<&'a mut OptimizationCache>,
        log: &mut Vec<String>,
    ) -> Self {
        let counts = counts.filter(|c| {
            if c.len() != p.functions.len() {
                log.push("PGO ignored: function count mismatch".into());
                return false;
            }
            let cold = c.iter().filter(|&&n| n == 0).count();
            let repeated = c.iter().filter(|&&n| n > 1).count();
            log.push(format!(
                "PGO: local operation costs weighted by calls (cap 64), \
                 {cold} cold functions, {repeated} repeated functions, static inline costs"
            ));
            true
        });
        let (types, slots) = if cache.is_some() {
            (key(&p.types), vec![None; p.functions.len()])
        } else {
            ([0; 32], vec![])
        };
        let mut index = HashMap::new();
        if let Some(c) = cache.as_ref() {
            index.reserve(c.entries.len());
            for (i, e) in c.entries.iter().enumerate() {
                index.insert(e.fingerprint, i);
            }
        }
        Self {
            cache,
            counts,
            slots,
            index,
            types,
            current: vec![],
            hits: 0,
            misses: 0,
        }
    }

    fn facts(&mut self, rule: Rule, i: usize, f: &Function) -> Evidence {
        let Some(cache) = &mut self.cache else {
            return Evidence::collect(rule, f);
        };
        let slot = *self.slots[i].get_or_insert_with(|| {
            let fingerprint = key((self.types, i, f));
            if let Some(&slot) = self.index.get(&fingerprint) {
                return slot;
            }
            if cache.size + HEADER > LIMIT {
                return usize::MAX;
            }
            let slot = cache.entries.len();
            cache.entries.push(Revision {
                fingerprint,
                ..Revision::default()
            });
            self.index.insert(fingerprint, slot);
            cache.size += HEADER;
            slot
        });
        if let Some(entry) = cache.entries.get_mut(slot) {
            entry.used = true;
            if let Some(e) = entry.get(rule) {
                self.hits += 1;
                return e;
            }
        }
        self.misses += 1;
        let e = Evidence::collect(rule, f);
        if let Some(entry) = cache.entries.get_mut(slot) {
            let added = 8 * e.positions.len();
            if cache.size + added <= LIMIT {
                entry.insert(rule, &e);
                cache.size += added;
            }
        }
        e
    }

    pub(super) fn inspect(&mut self, rule: Rule, p: &Program, units: usize) -> Estimate {
        self.current.clear();
        // Caller fingerprints do not include transitive callee bodies.
        if rule == Prune {
            return Rule::pruning(p, self.counts, units);
        }
        if rule == InlineOperation || (self.cache.is_none() && self.counts.is_none()) {
            return rule.estimate(p, units);
        }
        let mut total = rule.measure(&[], None, units);
        for (i, f) in p.functions.iter().enumerate() {
            let e = self.facts(rule, i, f);
            // Even a checksummed cache can be supplied by another user.
            // Bound totals by the verified IR gate before weighting on wasm32.
            if e.sites > MAX_UNITS - total.sites {
                self.current.clear();
                return rule.estimate(p, units);
            }
            let weight = self.counts.map_or(1, |c| c[i].min(64) as usize);
            let part = rule.cost(e.sites, e.scans, 0, units);
            total.sites += part.sites;
            total.bytes += part.bytes;
            total.ops += part.ops * weight;
            total.extra += part.extra * weight;
            total.work = total.work.min(part.work);
            self.current.push(e);
        }
        total
    }

    pub(super) fn apply(&mut self, rule: Rule, p: &mut Program) {
        // Pruning can also compact unreachable blocks in non-witness functions.
        if self.current.is_empty() {
            self.slots.fill(None);
            rule.transform()(p);
            return;
        }

        for (i, e) in self.current.iter().enumerate() {
            if e.sites == 0 {
                continue;
            }
            if let Some(hash) = self.slots.get_mut(i) {
                *hash = None;
            }
            if let Some(query) = query_rule(rule) {
                for &(b, j) in e.positions.iter().rev() {
                    if let Some(block) = p.functions[i].blocks.get_mut(b as usize) {
                        collections::rewrite(&mut block.instructions, j as usize, query);
                    }
                }
            } else {
                let f = &mut p.functions[i];
                match rule {
                    Fold => scalar::fold_constants(f),
                    ReturnCopy => scalar::forward_return(f),
                    FixedIndex => bounds::prove(f),
                    ReuseScalar => repeated::reuse(f),
                    HoistInvariant => loops::hoist(f),
                    _ => unreachable!("whole-program or query rule"),
                }
            }
        }
    }

    pub(super) fn report(&mut self, log: &mut Vec<String>) {
        if let Some(cache) = &mut self.cache {
            cache.entries.retain_mut(|e| std::mem::take(&mut e.used));
            cache.size = cache.entries.iter().map(Revision::size).sum();
            log.push(format!(
                "Optimization cache: {} hits, {} misses (function-rule evidence)",
                self.hits, self.misses
            ));
        }
    }
}
