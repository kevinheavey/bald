pub mod prep;

use anyhow::Result;
use rayon::prelude::*;

use bald_elf_abi::Sym;
use bald_input_types::{InputSectionId, InputSymbolId, ObjectFile, SectionId};
use bald_layout_merge_types::{FragMap, OutputSection};
use bald_layout_placement::{DROPPED, Deletions, EH_FRAME_SEC, MERGE_SEC, Placement};
use bald_parallel_write::{UninitVec, prefetch_ahead};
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
    let mut records = UninitVec::<Option<T>>::new(globals.len());
    let out = records.slots_mut();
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
    let chunks = par.chunks_mut(globals, run).zip(par.chunks_mut(values, run)).zip(par.chunks_mut(out, run));
    chunks.enumerate().for_each(|(chunk_index, ((chunk, values), slots))| {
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
        let slots = &mut slots[..chunk.len()];
        for index in 0..chunk.len() {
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
                slots[index].write(None);
                continue;
            }
            let record = match resolve(base + index, (&mut chunk[index], &mut values[index])) {
                Ok(record) => record,
                Err(e) => {
                    err.with(|slot| *slot = Some(e));
                    None
                }
            };
            slots[index].write(record);
        }
    });
    // SAFETY: all three slices have the same length and chunk size. Each worker
    // filled its entire output chunk, including swept and failed records.
    let records = unsafe { records.assume_init() };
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
    let chunks = SymbolChunks::<_, _, CCHUNK> { records, order, local };
    let counts: Vec<_> = par.into_iter(0..len.div_ceil(CCHUNK)).map(|c| chunks.count(c)).collect();
    let (starts, n_locals, n_globals) = symbol_starts(&counts);
    let mut syms = UninitVec::<NamedSymbol<'link>>::new(n_globals);
    let mut origins = UninitVec::<CachedSymbolOrigin>::new(if record_origins { n_globals } else { 0 });
    let sym_out = syms.writer();
    let origin_out = origins.writer();
    par.iter(&starts).enumerate().for_each(|(c, &start)| {
        // SAFETY: each chunk owns two disjoint runs sized by the same walk.
        chunks.scatter(
            c,
            start,
            &split,
            |i, sym| unsafe { sym_out.write(i, sym) },
            record_origins.then_some(|i, origin| unsafe { origin_out.write(i, origin) }),
        );
    });
    // SAFETY: every symbol slot was initialized exactly once above; origins
    // has the same property when enabled and is empty otherwise.
    let syms = unsafe { syms.assume_init() };
    let origins = unsafe { origins.assume_init() };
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
        _ => {
            // Copied to a local: `sym` is a packed ELF record, so the field
            // cannot be borrowed (which formatting would do).
            let shndx = sym.st_shndx;
            return Err(unsupported_section_index(shndx));
        }
    };
    if p.out_sec == MERGE_SEC {
        let fm = &merge[p.merge_map().index()];
        // Every non-empty mergeable input starts with a fragment at offset
        // zero. Section symbols name that offset, so answer the overwhelmingly
        // common zero value directly and keep the fragment radix lazy until a
        // caller actually needs an arbitrary offset.
        if sym.st_value == 0
            && let Some(f) = fm.first_fragment()
            && f.in_off == 0
            && f.len != 0
        {
            return Ok(outsecs[fm.outsec].addr + f.out_off as u64);
        }
        // A named symbol can point inside a tiny merge section. A direct walk
        // is cheaper than allocating a radix solely to choose between one or
        // a handful of fragments.
        if bald_performance_policy::merge::PRODUCTION.direct_fragment_search(fm.fragment_count())
            && let Some(f) = fm.fragments().iter().rev().find(|f| f.in_off as u64 <= sym.st_value)
        {
            let delta = sym.st_value - f.in_off as u64;
            if delta < f.len as u64 || (delta == f.len as u64 && sym.st_value == obj.sections[shndx].sh_size) {
                return Ok(outsecs[fm.outsec].addr + f.out_off as u64 + delta);
            }
        }
        return fm.map_addr(outsecs, sym.st_value);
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

// Both passes must traverse exactly the same selected records.
struct SymbolChunks<'a, T, L, const N: usize> {
    records: &'a [Option<T>],
    order: &'a [usize],
    local: L,
}

impl<T: Copy, L: Fn(&T) -> bool, const N: usize> SymbolChunks<'_, T, L, N> {
    #[inline(always)]
    fn entries(&self, c: usize) -> impl Iterator<Item = &T> {
        let len = if self.order.is_empty() { self.records.len() } else { self.order.len() };
        (c * N..((c + 1) * N).min(len))
            .filter_map(move |p| self.records[if self.order.is_empty() { p } else { self.order[p] }].as_ref())
    }

    #[inline(always)]
    fn count(&self, c: usize) -> (usize, usize) {
        self.entries(c).fold((0, 0), |(present, locals), row| (present + 1, locals + usize::from((self.local)(row))))
    }

    #[inline(always)]
    fn scatter<S, O>(
        &self,
        c: usize,
        (mut local_at, mut global_at): (usize, usize),
        split: impl Fn(T, bool) -> (S, O),
        mut symbol: impl FnMut(usize, S),
        mut origin: Option<impl FnMut(usize, O)>,
    ) {
        for row in self.entries(c) {
            let local = (self.local)(row);
            let next = if local { &mut local_at } else { &mut global_at };
            let i = *next;
            *next += 1;
            let (sym, source) = split(*row, local);
            symbol(i, sym);
            if let Some(write) = &mut origin {
                write(i, source);
            }
        }
    }
}

#[inline(always)]
fn symbol_starts(counts: &[(usize, usize)]) -> (Vec<(usize, usize)>, usize, usize) {
    let n_locals: usize = counts.iter().map(|&(_, locals)| locals).sum();
    let mut starts = Vec::with_capacity(counts.len());
    let (mut local_at, mut global_at) = (0usize, n_locals);
    for &(present, locals) in counts {
        starts.push((local_at, global_at));
        local_at += locals;
        global_at += present - locals;
    }
    (starts, n_locals, global_at)
}

#[cfg(kani)]
mod proofs;
