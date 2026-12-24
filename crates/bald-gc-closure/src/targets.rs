//! The GC target of each global symbol that a file refers to.

use crate::GcTarget;
use bald_gc_pre::dense_idx;
use bald_gc_state::definition_section;
use bald_input_storage::LinkStorage;
use bald_input_types::{FileId, FileRef, InputSectionId, ObjectFile, SectionId, SymbolId};
use bald_parallel_write::prefetch_read;
use bald_resolve_types::Definition;
use rayon::iter::ParallelIterator;
use std::sync::atomic::{AtomicU64, Ordering};

/// Each global's GC target, filled the first time any file's referenced-symbol
/// bitmap reaches it: most referenced globals (libc, runtime and common
/// helpers) are named by many files, and a hit skips the definition and the
/// defining symbol's section index, two dependent misses. Words: 0 unknown,
/// `NO_TARGET` for a global with no input section, else the `GcTarget`.
pub struct TargetCache<'link>(&'link [AtomicU64]);

#[repr(transparent)]
struct CachedTarget(u64);
impl CachedTarget {
    const NO_TARGET: u64 = u64::MAX;
    #[inline]
    fn decode(self) -> Option<GcTarget> {
        match self.0 {
            0 => None,
            Self::NO_TARGET => Some(GcTarget::UNRESOLVED),
            raw => Some(GcTarget::from_raw(raw)),
        }
    }
    #[inline]
    fn resolved(target: GcTarget) -> Self {
        Self(if target.raw() == 0 { Self::NO_TARGET } else { target.raw() })
    }
}

impl<'link> TargetCache<'link> {
    pub fn new(par: &bald_par::Par, storage: &'link LinkStorage, len: usize) -> Self {
        // Arena slices are virgin zeroed pages, never recycled heap blocks
        // that would first be cleared serially: only referenced globals'
        // words are touched.
        let words = storage.with_arena(|arena| arena.slice_zeroed::<AtomicU64>(len));
        // Lookups read a slot before they write it. A first read of a virgin
        // page maps the shared zero page, and the write after it copies the
        // page and flushes every worker's TLB, while workers contend for the
        // page-table lock. Fault a large table in for writing first, one
        // span per worker.
        if len >= 1 << 16 {
            par.chunks_mut(words, 1 << 15).for_each(|span| {
                for word in span.iter().step_by(4096 / std::mem::size_of::<AtomicU64>()) {
                    word.store(0, Ordering::Relaxed);
                }
            });
        }
        Self(words)
    }

    #[inline]
    pub fn get(&self, slot: usize) -> Option<GcTarget> {
        CachedTarget(self.0.get(slot)?.load(Ordering::Relaxed)).decode()
    }

    #[inline]
    #[expect(clippy::len_without_is_empty, reason = "no caller asks whether a link has globals")]
    pub fn len(&self) -> usize {
        self.0.len()
    }

    #[inline]
    fn set(&self, slot: usize, target: GcTarget) {
        if let Some(word) = self.0.get(slot) {
            word.store(CachedTarget::resolved(target).0, Ordering::Relaxed);
        }
    }
}

/// How to find the definition of a file's symbol.
pub trait Definitions: Sync {
    /// The global slot of a symbol, which is also its place in the cache;
    /// `None` leaves the symbol without a target.
    fn slot(&self, file: FileId, symbol: usize) -> Option<usize>;
    fn definition(&self, slot: usize) -> &Definition;
}

/// The symbols of a file that edges refer to, from its bitmap, in order.
struct Referenced<'a> {
    words: &'a [u64],
    index: usize,
    bits: u64,
}

impl<'a> Referenced<'a> {
    fn new(words: &'a [u64]) -> Self {
        Self { words, index: 0, bits: words.first().copied().unwrap_or(0) }
    }

    #[inline]
    fn next(&mut self) -> Option<usize> {
        while self.bits == 0 {
            if self.index + 1 >= self.words.len() {
                return None;
            }
            self.index += 1;
            self.bits = self.words[self.index];
        }
        let bit = self.bits.trailing_zeros() as usize;
        self.bits &= self.bits - 1;
        Some(self.index * 64 + bit)
    }
}

/// How many symbols ahead a slot is found, to prefetch its cache word and
/// definition.
const AHEAD: usize = 8;
const NO_SLOT: usize = usize::MAX;

/// The target of each referenced symbol of a file, in their order.
/// `recorded[slot]`, when present and nonzero, is a section definition's
/// section index + 1 (`ResolveMid::def_sections`): its symbol is not read.
pub fn file_targets<D: Definitions>(
    files: &[FileRef<'_>],
    file: FileId,
    words: &[u64],
    definitions: &D,
    recorded: &[u32],
    cache: &TargetCache<'_>,
    out: &mut [GcTarget],
) {
    let symbols = files[file.index()].symbols.len();
    let mut ahead = Referenced::new(words);
    let mut ring = [NO_SLOT; AHEAD];
    let mut index = 0;
    while index < AHEAD {
        ring[index] = next_slot(&mut ahead, file, symbols, definitions, cache);
        index += 1;
    }
    index = 0;
    while index < out.len() {
        let slot = ring[index % AHEAD];
        ring[index % AHEAD] = next_slot(&mut ahead, file, symbols, definitions, cache);
        if slot != NO_SLOT {
            out[index] = slot_target(files, slot, definitions, recorded, cache);
        }
        index += 1;
    }
}

#[inline]
fn next_slot<D: Definitions>(
    ahead: &mut Referenced<'_>,
    file: FileId,
    symbols: usize,
    definitions: &D,
    cache: &TargetCache<'_>,
) -> usize {
    if let Some(symbol) = ahead.next()
        && symbol < symbols
        && let Some(slot) = definitions.slot(file, symbol)
    {
        if let Some(word) = cache.0.get(slot) {
            prefetch_read(word);
        }
        prefetch_read(definitions.definition(slot));
        slot
    } else {
        NO_SLOT
    }
}

/// The target of a global: the section that its definition names.
#[inline]
fn slot_target<D: Definitions>(
    files: &[FileRef<'_>],
    slot: usize,
    definitions: &D,
    recorded: &[u32],
    cache: &TargetCache<'_>,
) -> GcTarget {
    if let Some(target) = cache.get(slot) {
        return target;
    }
    let target = match defined_in(files, *definitions.definition(slot), recorded, slot) {
        Some(section) => GcTarget::resolved(section),
        None => GcTarget::UNRESOLVED,
    };
    cache.set(slot, target);
    target
}

#[inline]
fn defined_in(files: &[FileRef<'_>], definition: Definition, recorded: &[u32], slot: usize) -> Option<InputSectionId> {
    if let Definition::Section(r) = definition
        && slot < recorded.len()
        && recorded[slot] != 0
    {
        return Some(InputSectionId::new(r.file, SectionId::from_u32(recorded[slot] - 1)));
    }
    definition_section(files, definition)
}

/// The section that a symbol of `file`'s unwind records leads to. `targets`
/// is what [`file_targets`] made of the bits in `referenced`, and `rank`
/// counts those before each word.
#[inline]
pub fn record_target(
    obj: &ObjectFile<'_>,
    file: FileId,
    (referenced, rank): (&[u64], &[u32]),
    targets: &[GcTarget],
    symbol: SymbolId,
) -> Option<InputSectionId> {
    let index = symbol.index();
    if index >= obj.symbols.len() {
        return None;
    }
    if index < obj.first_global {
        return obj.sym_real_section(index).map(|section| InputSectionId::new(file, section));
    }
    // The records carry raw symbol indices, and the table is dense.
    let dense = dense_idx(referenced, rank, index) as usize;
    targets.get(dense).and_then(|target| target.section())
}
