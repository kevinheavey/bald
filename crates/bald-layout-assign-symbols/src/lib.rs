#![forbid(unsafe_code)]

pub mod prep;

use anyhow::Result;
use rayon::prelude::*;

use bald_elf_abi::Sym;
use bald_input_types::{InputSectionId, InputSymbolId, ObjectFile, SectionId};
use bald_layout_merge_types::{FragMap, OutputSection};
use bald_layout_placement::{DROPPED, Deletions, EH_FRAME_SEC, MERGE_SEC, Placement};
use bald_parallel_write::prefetch_ahead;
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
include!("collect.rs");

#[cfg(kani)]
mod collect_proofs {
    include!("../tests/kani/collect.rs");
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
    // A single worker can classify each record just once. Keep references
    // in input order until the two runs can be written to the final vector.
    if !record_origins && (len <= CCHUNK || rayon::current_num_threads() == 1) {
        let (locals, globals): (Vec<&T>, Vec<&T>) =
            (0..len.div_ceil(CCHUNK)).flat_map(|c| chunks.entries(c)).partition(|&row| (chunks.local)(row));
        let n_locals = locals.len();
        let mut symbols = Vec::with_capacity(n_locals + globals.len());
        symbols.extend(locals.into_iter().map(|row| split(*row, true).0));
        symbols.extend(globals.into_iter().map(|row| split(*row, false).0));
        return (symbols, Vec::new(), n_locals);
    }
    let counts: Vec<_> = par.into_iter(0..len.div_ceil(CCHUNK)).map(|c| chunks.count(c)).collect();
    let n_locals = counts.iter().map(|&(_, locals)| locals).sum();
    let total = counts.iter().map(|&(present, _)| present).sum();
    if !record_origins {
        // Write each symbol directly into its final run. No intermediate
        // vector of references or second parallel map is needed.
        let empty: NamedSymbol<'link> =
            (Sym { st_name: 0, st_info: 0, st_other: 0, st_shndx: 0, st_value: 0, st_size: 0 }, &[]);
        // First-touch large output buffers across the same worker pool.
        let mut symbols: Vec<_> = par.into_iter(0..total).with_min_len(2048).map(|_| empty).collect();
        let parts: Vec<_> = partition_rows(&mut symbols, &counts, n_locals).collect();
        par.into_iter(parts).enumerate().for_each(|(c, part)| {
            chunks.scatter(c, part, |row, local| split(*row, local).0);
        });
        return (symbols, Vec::new(), n_locals);
    }
    // Keep both outputs aligned by projecting them from the same reference.
    let mut rows = vec![None; total];
    let parts: Vec<_> = partition_rows(&mut rows, &counts, n_locals).collect();
    par.into_iter(parts).enumerate().for_each(|(c, part)| chunks.scatter(c, part, |row, _| Some(row)));
    let (syms, origins) = par.into_iter(rows).enumerate().map(|(i, row)| split(*row.unwrap(), i < n_locals)).unzip();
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

impl<'a, T: Copy, L: Fn(&T) -> bool, const N: usize> SymbolChunks<'a, T, L, N> {
    #[inline(always)]
    fn entries(&self, c: usize) -> impl Iterator<Item = &'a T> {
        let len = if self.order.is_empty() { self.records.len() } else { self.order.len() };
        (c * N..((c + 1) * N).min(len))
            .filter_map(move |p| self.records[if self.order.is_empty() { p } else { self.order[p] }].as_ref())
    }

    #[inline(always)]
    fn count(&self, c: usize) -> (usize, usize) {
        self.entries(c).fold((0, 0), |(present, locals), row| (present + 1, locals + usize::from((self.local)(row))))
    }

    #[inline(always)]
    fn scatter<U>(
        &self,
        c: usize,
        (mut locals, mut globals): (&mut [U], &mut [U]),
        project: impl Fn(&'a T, bool) -> U,
    ) {
        for row in self.entries(c) {
            let local = (self.local)(row);
            let out = if local { &mut locals } else { &mut globals };
            *out.split_off_first_mut().unwrap() = project(row, local);
        }
    }
}

// Each chunk owns a run in each half, in input order within both halves.
fn partition_rows<'a, T>(
    rows: &'a mut [T],
    counts: &'a [(usize, usize)],
    n_locals: usize,
) -> impl Iterator<Item = (&'a mut [T], &'a mut [T])> {
    let (mut locals, mut globals) = rows.split_at_mut(n_locals);
    counts.iter().map(move |&(present, local)| {
        (locals.split_off_mut(..local).unwrap(), globals.split_off_mut(..present - local).unwrap())
    })
}

#[cfg(kani)]
mod proofs;
