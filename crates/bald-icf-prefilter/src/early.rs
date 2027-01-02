use super::{Field, decode, fingerprint};
use bald_elf_types::Arch;
use bald_input_types::{FileRef, SectionId};
use std::sync::atomic::{AtomicU64, Ordering::Relaxed};

#[inline]
fn shared(word: u64, once: u64) -> bool {
    word & (once << 1) == once << 1
}

#[inline]
fn claim(old: u64, once: u64) -> u64 {
    once | ((old & once) << 1)
}

#[inline]
fn repair(previous: u64, once: u64, set: u64) -> u64 {
    ((previous & once) << 1) & !set
}

/// Hash candidates while their section headers are still in cache. When a
/// single input dominates, keep splitting that input into independent batches.
pub struct Early {
    arch: Arch,
    words: Vec<AtomicU64>,
    fields: Vec<Field>,
}

impl Early {
    pub fn new(arch: Arch, files: &[FileRef<'_>]) -> Self {
        let sections = files.iter().fold(0usize, |n, f| n.saturating_add(f.sections.len()));
        if sections < 65_536 || files.iter().any(|f| f.sections.len() > sections / 8) {
            return Self { arch, words: Vec::new(), fields: Vec::new() };
        }
        let count = (sections / 32).next_power_of_two();
        let words = (0..count).map(|_| AtomicU64::new(0)).collect();
        Self { arch, words, fields: (0..2048).map(|kind| decode(arch, kind)).collect() }
    }

    // Two saturating counters in one word. Collisions can keep an extra
    // candidate. The exact comparison still decides whether it can fold.
    #[inline]
    fn bucket(&self, hash: u64) -> (&AtomicU64, u64) {
        let word = &self.words[hash as usize & (self.words.len() - 1)];
        let bit = |v: u64| 1u64 << (2 * (v & 31));
        (word, bit(hash >> 32) | bit(hash >> 48))
    }

    fn observe(&self, hash: u64) {
        let (word, once) = self.bucket(hash);
        let old = word.load(Relaxed);
        if !shared(old, once) {
            let set = claim(old, once);
            let previous = word.fetch_or(set, Relaxed);
            // Another worker may have set a first bit between the load and
            // the fetch_or. Promote any such counter to repeated as well.
            let missed = repair(previous, once, set);
            if missed != 0 {
                word.fetch_or(missed, Relaxed);
            }
        }
    }

    #[inline]
    pub fn record(&self, hashes: &mut Vec<u64>, file: FileRef<'_>, section: usize, scratch: &mut Vec<u8>) {
        if self.words.is_empty() {
            return;
        }
        let hash = (|| {
            let bytes = file.section_bytes(section).ok()?;
            if bytes.len() < 16 {
                return None;
            }
            let relas = file.relas_for(section).ok()?;
            Some(fingerprint(self.arch, bytes, &relas, &self.fields, scratch))
        })()
        .unwrap_or(0);
        if hash != 0 {
            self.observe(hash);
        }
        hashes.push(hash);
    }

    // All workers have finished recording before any worker queries a counter.
    fn keep(&self, hash: u64) -> bool {
        if hash == 0 {
            return true;
        }
        let (word, once) = self.bucket(hash);
        shared(word.load(Relaxed), once)
    }

    pub fn select(&self, ids: &mut Vec<SectionId>, hashes: &mut Vec<u64>, eligible: impl Fn(SectionId) -> bool) {
        if self.words.is_empty() {
            ids.retain(|&id| eligible(id));
            return;
        }
        let mut out = 0;
        for i in 0..ids.len() {
            if self.keep(hashes[i]) && eligible(ids[i]) {
                ids[out] = ids[i];
                hashes[out] = hashes[i];
                out += 1;
            }
        }
        ids.truncate(out);
        hashes.truncate(out);
    }

    pub fn finish(
        self,
        par: &bald_par::Par,
        files: &[FileRef<'_>],
        ids: &mut [Vec<SectionId>],
        hashes: Vec<Vec<u64>>,
    ) -> Vec<u64> {
        if self.words.is_empty() {
            super::retain(par, files, ids, self.arch)
        } else {
            bald_parallel_write::par_flatten(par, hashes)
        }
    }
}

#[test]
fn concurrent_visits_keep_every_repeat_and_the_unknown_hash() {
    use rayon::prelude::*;
    let words = (0..4096).map(|_| AtomicU64::new(0)).collect();
    let filter = Early { arch: Arch::X86_64, words, fields: Vec::new() };
    let hash = |i: u64| i | ((i % 32) << 32) | (31 << 48);
    bald_test_support_par::par(|par| {
        par.into_iter(0..8192usize).for_each(|i| filter.observe(hash((i % 4096) as u64)));
    });
    assert!(filter.keep(0));
    for i in 0..4096 {
        assert!(filter.keep(hash(i)));
    }
    let one = 30u64 << 32;
    filter.observe(one);
    assert!(!filter.keep(one));
}
