#![forbid(unsafe_code)]

pub mod prep;

use anyhow::Result;
use rayon::prelude::*;

use bald_elf_abi::Sym;
use bald_input_types::{InputSectionId, InputSymbolId, ObjectFile, SectionId};
use bald_layout_merge_types::{FragMap, MergeFrag, OutputSection};
use bald_layout_placement::{DROPPED, Deletions, EH_FRAME_SEC, MERGE_SEC, Placement};
use bald_parallel_write::{prefetch_ahead, runs};
use bald_resolve_types::Global;

pub type NamedSymbol<'link> = (Sym, &'link [u8]);
pub type CachedSymbolOrigin = Option<InputSymbolId>;
pub type CompactedGlobalRecords<'link> = (Vec<NamedSymbol<'link>>, Vec<CachedSymbolOrigin>, usize);

#[cold]
fn unsupported_section_index(shndx: u16) -> anyhow::Error {
    bald_error::unsupported(format!("unsupported section index {shndx}"))
}

#[cold]
fn discarded_section(obj: &ObjectFile<'_>, shndx: usize) -> anyhow::Error {
    anyhow::anyhow!(
        "symbol defined in discarded section {}",
        String::from_utf8_lossy(obj.section_name(&obj.sections[shndx]))
    )
}

const MINIMUM_RECORD_RUN: usize = 1024;
#[inline]
pub fn collect_global_records<'link, T, F, P>(
    par: &bald_par::Par,
    (globals, values): (&mut [Global<'link>], &mut [bald_input_types::SymbolValue]),
    swept: &[u64],
    symbols_per_task: usize,
    resolve: F,
    prefetch: P,
) -> Result<Vec<Option<T>>>
where
    T: Send,
    F: Fn(usize, (&mut Global<'link>, &mut bald_input_types::SymbolValue)) -> Result<Option<T>> + Sync,
    P: Fn(&Global<'link>, PrefetchStage) + Sync,
{
    const FARTHEST: usize = 24;
    const FAR: usize = 16;
    const NEAR: usize = 8;
    let run = symbols_per_task.max(MINIMUM_RECORD_RUN);
    let err = bald_par::Mutex::new(None);
    // A shorter value slice could truncate the zip before all records are written.
    let values = values.get_mut(..globals.len()).expect("missing symbol values");
    let len = globals.len();
    let ahead_on = prefetch_ahead();
    // A global the GC sweep left in a dropped section (`gc_dead_globals`) is
    // a section definition whose value stays zero and which has no record:
    // neither its record nor its definition is read.
    let swept = |index: usize| swept.get(index / 64).is_some_and(|word| word & (1 << (index % 64)) != 0);
    let prefetch = |index: usize, global: &Global<'link>, stage| {
        if !swept(index) {
            prefetch(global, stage);
        }
    };
    let chunks = par.chunks_mut(globals, run).zip(par.chunks_mut(values, run));
    let records = chunks.enumerate().map(|(chunk_index, (chunk, values))| {
        let base = chunk_index * run;
        if ahead_on {
            for (index, global) in chunk.iter().enumerate().take(FARTHEST) {
                prefetch(base + index, global, PrefetchStage::Object);
            }
            for (index, global) in chunk.iter().enumerate().take(FAR) {
                prefetch(base + index, global, PrefetchStage::Symbol);
            }
            for (index, global) in chunk.iter().enumerate().take(NEAR) {
                prefetch(base + index, global, PrefetchStage::Placement);
            }
        }
        let values = &mut values[..chunk.len()];
        let (prefetch, swept, resolve, err) = (&prefetch, &swept, &resolve, &err);
        (0..chunk.len()).map(move |index| {
            if ahead_on {
                if let Some(ahead) = chunk.get(index + FARTHEST) {
                    prefetch(base + index + FARTHEST, ahead, PrefetchStage::Object);
                }
                if let Some(ahead) = chunk.get(index + FAR) {
                    prefetch(base + index + FAR, ahead, PrefetchStage::Symbol);
                }
                if let Some(ahead) = chunk.get(index + NEAR) {
                    prefetch(base + index + NEAR, ahead, PrefetchStage::Placement);
                }
            }
            if swept(base + index) {
                return None;
            }
            match resolve(base + index, (&mut chunk[index], &mut values[index])) {
                Ok(record) => record,
                Err(e) => {
                    err.with(|slot| *slot = Some(e));
                    None
                }
            }
        })
    });
    let records = runs::collect(records, |i| i.saturating_mul(run).min(len));
    let error = err.into_inner();
    if let Some(e) = error {
        return Err(e);
    }
    Ok(records)
}

/// Which of a global's scattered reads `collect_global_records` asks to
/// prefetch.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum PrefetchStage {
    /// The defining object's symbol-table field and placement-table entry.
    Object,
    /// The defining input symbol.
    Symbol,
    /// The placement of the symbol's section (the symbol is cached by now).
    Placement,
}

/// Stable parallel compaction shared by the general global-symbol record and
/// the narrower giant-table record. `split` projects either representation to
/// the final symbol plus its optional incremental-cache origin. Records
/// `local` selects (globals made `STB_LOCAL`) are placed first, as ELF wants
/// every local before `sh_info`; each group keeps resolution order, or the
/// order of `order`'s indices into `records` when it is not empty (read in
/// place, so no reordered copy of every record is made). Returns the
/// symbols, their origins and how many are local.
#[inline]
pub fn compact_global_records<'link, T, F, L>(
    par: &bald_par::Par,
    records: &[Option<T>],
    order: &[usize],
    record_origins: bool,
    local: L,
    split: F,
) -> CompactedGlobalRecords<'link>
where
    T: Copy + Sync,
    F: Fn(T, bool) -> (NamedSymbol<'link>, CachedSymbolOrigin) + Sync,
    L: Fn(&T) -> bool + Sync,
{
    const CCHUNK: usize = 4096;
    let len = if order.is_empty() { records.len() } else { order.len() };
    let chunks = SymbolChunks { records, order, local };
    let counts: Vec<_> = par.into_iter(0..len.div_ceil(CCHUNK)).map(|c| chunks.count::<CCHUNK>(c)).collect();
    // Keep both groups in input order. A run yields the symbol and its origin
    // together, so an origin cannot be written to a different position.
    let offsets = symbol_starts(&counts);
    let n_locals = offsets[counts.len()];
    let groups = par.into_iter(0..counts.len() * 2).map(|i| chunks.run::<_, _, CCHUNK>(i, &counts, &split));
    let offset = |i: usize| offsets[i];
    let pairs = runs::ordered(groups, &offset);
    let (syms, origins) =
        if record_origins { pairs.unzip() } else { (pairs.map(|(sym, _)| sym).collect(), Vec::new()) };
    (syms, origins, n_locals)
}

// Callers pass the matched section and placement already needed for dropped, merge, or symtab handling.
// This avoids decoding the section index and indexing the placement table twice for every defined symbol.
pub fn section_sym_value(
    obj: &ObjectFile,
    origin: InputSymbolId,
    placed: Option<(SectionId, &Placement)>,
    outsecs: &[OutputSection],
    merge: &[FragMap],
    deletions: &Deletions,
) -> Result<u64> {
    let sym = &obj.symbols[origin.sym.index()];
    if sym.is_abs() {
        return Ok(sym.st_value);
    }
    let (shndx, p) = match placed {
        Some((x, p)) => (x.index(), p),
        _ => return Err(unsupported_section_index(sym.st_shndx)),
    };
    if p.out_sec == MERGE_SEC {
        let fm = &merge[p.merge_map().index()];
        let base = outsecs[fm.outsec.index()].addr;
        // Every non-empty mergeable input starts with a fragment at offset zero, which section symbols
        // name. Answer this common value directly: other offsets can need the lazy fragment radix.
        if sym.st_value == 0
            && let Some(f) = fm.first_fragment()
            && f.in_off == 0
            && f.len != 0
        {
            return Ok(base + f.out_off as u64);
        }
        // A named symbol can point inside a tiny merge section. A direct walk is cheaper than
        // allocating a radix solely to choose between one or a handful of fragments.
        if bald_performance_policy::merge::PRODUCTION.direct_fragment_search(fm.fragment_count())
            && let Some((f, delta)) = last_fragment(fm.fragments(), sym.st_value)
            && (delta < f.len as u64 || (delta == f.len as u64 && sym.st_value == obj.sections[shndx].sh_size))
        {
            return Ok(base + f.out_off as u64 + delta);
        }
        return Ok(base + fm.map_offset(sym.st_value)?);
    }
    if p.out_sec == DROPPED || p.out_sec == EH_FRAME_SEC {
        return Err(discarded_section(obj, shndx));
    }
    let osec = &outsecs[p.out_sec.output_index()];
    // A symbol's position within a relaxed section moves down by the bytes
    // deleted before it (identity for every non-relaxed section).
    // A malformed st_value wraps.
    let value = osec.addr.wrapping_add(p.offset).wrapping_add(
        deletions
            .remap_symbol(InputSectionId::new(origin.file, SectionId::from_usize_unchecked(shndx)), sym.st_value.into())
            .get(),
    );
    Ok(if obj.elf32 { value as u32 as u64 } else { value })
}

/// The last fragment that starts at or before `value`, and how far `value` lies past its start.
fn last_fragment(frags: &[MergeFrag], value: u64) -> Option<(MergeFrag, u64)> {
    let mut left = frags.len();
    while left > 0 {
        left -= 1;
        let start = frags[left].in_off as u64;
        if start <= value {
            return Some((frags[left], value - start));
        }
    }
    None
}

// Both passes must traverse exactly the same selected records.
struct SymbolChunks<'a, T, L> {
    records: &'a [Option<T>],
    order: &'a [usize],
    local: L,
}

impl<T: Copy, L: Fn(&T) -> bool> SymbolChunks<'_, T, L> {
    /// The positions of chunk `c` of `N` positions.
    #[inline(always)]
    fn positions<const N: usize>(&self, c: usize) -> std::ops::Range<usize> {
        let len = if self.order.is_empty() { self.records.len() } else { self.order.len() };
        c * N..((c + 1) * N).min(len)
    }

    /// The record at position `p`, if it was not skipped.
    #[inline(always)]
    fn record(&self, p: usize) -> Option<&T> {
        self.records[if self.order.is_empty() { p } else { self.order[p] }].as_ref()
    }

    /// How many records and how many local ones are at position `p`.
    #[inline(always)]
    fn tally(&self, p: usize) -> (usize, usize) {
        match self.record(p) {
            Some(row) => (1, usize::from((self.local)(row))),
            None => (0, 0),
        }
    }

    #[inline(always)]
    fn count<const N: usize>(&self, c: usize) -> (usize, usize) {
        let (mut present, mut locals) = (0, 0);
        for p in self.positions::<N>(c) {
            let (record, local) = self.tally(p);
            present += record;
            locals += local;
        }
        (present, locals)
    }

    /// The record at position `p`, if it is in the group `local` or `whole`
    /// admits both groups.
    #[inline(always)]
    fn chosen(&self, p: usize, whole: bool, local: bool) -> Option<T> {
        match self.record(p) {
            Some(row) if whole || (self.local)(row) == local => Some(*row),
            _ => None,
        }
    }

    /// The next record of a run, moving `start` past it.
    #[inline(always)]
    fn take(&self, start: &mut usize, end: usize, whole: bool, local: bool) -> T {
        while *start < end {
            let p = *start;
            *start += 1;
            if let Some(row) = self.chosen(p, whole, local) {
                return row;
            }
        }
        panic!("symbol classification changed")
    }

    #[inline(always)]
    fn run<S, O, const N: usize>(
        &self,
        i: usize,
        counts: &[(usize, usize)],
        split: impl Fn(T, bool) -> (S, O),
    ) -> impl ExactSizeIterator<Item = (S, O)> {
        let Run { chunk, local, size, whole } = Run::of(i, counts);
        let std::ops::Range { mut start, end } = self.positions::<N>(chunk);
        (0..size).map(move |_| split(self.take(&mut start, end, whole, local), local))
    }
}

/// One group of one chunk. The local groups of all chunks come first.
struct Run {
    chunk: usize,
    local: bool,
    size: usize,
    /// All records of the chunk are in this group. Only mixed chunks need a
    /// second classification. Empty runs do not read the source, and uniform
    /// chunks only walk it once here.
    whole: bool,
}

impl Run {
    #[inline(always)]
    fn of(i: usize, counts: &[(usize, usize)]) -> Self {
        let local = i < counts.len();
        let chunk = if local { i } else { i - counts.len() };
        let (present, locals) = counts[chunk];
        let size = if local { locals } else { present - locals };
        Self { chunk, local, size, whole: size == present }
    }
}

#[inline(always)]
fn symbol_starts(counts: &[(usize, usize)]) -> Vec<usize> {
    let mut offsets = Vec::with_capacity(2 * counts.len() + 1);
    let mut next = 0;
    offsets.push(next);
    for local in [true, false] {
        for &(present, locals) in counts {
            next += if local { locals } else { present - locals };
            offsets.push(next);
        }
    }
    offsets
}
