//! Apply the relocations of one x86-64 section.
#![forbid(unsafe_code)]

mod parts;
mod row;
mod scalar;

use anyhow::Result;
use bald_elf_types::{SHF_ALLOC, SHF_EXECINSTR};
use bald_input_types::{ObjectFile, SymbolId, SymbolValue, symbol_flags};
use bald_layout_placement::SectionDels;
use bald_layout_types::X86JumpFlip;
use bald_output_apply_merge::{MergeLayout, MergeSlot, MergeState};
use bald_output_apply_routing::{KeptTwinCache, discarded, tls::DtpRelocations};
use bald_output_apply_types::{DynamicLayout, Job, RelocationLayout};
use bald_output_debug_relocs::Tombstones;
use bald_reloc_records::Relocations;
use bald_resolve_types::Resolution;

/// A contiguous share of one section's relocations: table indices
/// `first..end`, writing the section's bytes from `base` on.
#[derive(Clone, Copy, PartialEq, Eq)]
struct Part {
    base: usize,
    first: usize,
    end: usize,
}
const WHOLE: Part = Part { base: 0, first: 0, end: usize::MAX };

/// Apply one section's relocations to its bytes.
pub fn apply<'link>(
    par: &bald_par::Par,
    job: &Job,
    dst: &mut [u8],
    obj: &ObjectFile<'link>,
    resolution: &Resolution<'link>,
    layout: &RelocationLayout<'_, 'link>,
    src: &'link [u8],
) -> Result<()> {
    let discarded = match parts::split(job, dst.len(), obj, layout) {
        Some(parts) => parts::apply(par, job, dst, obj, resolution, layout, src, &parts)?,
        None => dispatch(job, dst, obj, resolution, layout, src, WHOLE)?,
    };
    if discarded {
        bald_output_debug_relocs::preserve_section(job, dst, obj, layout, src)?;
    }
    Ok(())
}

/// Apply one share. True when a relocation named discarded storage.
fn dispatch<'link>(
    job: &Job,
    dst: &mut [u8],
    obj: &ObjectFile<'link>,
    resolution: &Resolution<'link>,
    layout: &RelocationLayout<'_, 'link>,
    src: &'link [u8],
    part: Part,
) -> Result<bool> {
    apply_share(job, dst, obj, resolution, layout, src, part)
        .map_err(|error| place(job, obj, resolution, layout, src, part, error))
}

/// `error` with the place of the relocation that it is about. The loop does not
/// keep that place, so this looks for the shortest prefix of the share that
/// fails in the same way.
#[cold]
#[inline(never)]
fn place<'link>(
    job: &Job,
    obj: &ObjectFile<'link>,
    resolution: &Resolution<'link>,
    layout: &RelocationLayout<'_, 'link>,
    src: &'link [u8],
    part: Part,
    error: anyhow::Error,
) -> anyhow::Error {
    let section = job.section.section().index();
    let (Ok(relas), Some(bytes)) = (obj.relas_scratch(section), src.get(part.base..)) else { return error };
    // A link that goes on after errors would report them again.
    if layout.report_errors.is_some() {
        return error;
    }
    let text = format!("{error:#}");
    let fails = |end| {
        let share = Part { end, ..part };
        apply_share(job, &mut bytes.to_vec(), obj, resolution, layout, src, share)
            .is_err_and(|again| format!("{again:#}") == text)
    };
    let (mut passes, mut end) = (part.first, relas.view().len().min(part.end));
    if !fails(end) {
        return error;
    }
    while end - passes > 1 {
        let middle = passes + (end - passes) / 2;
        if fails(middle) {
            end = middle;
        } else {
            passes = middle;
        }
    }
    let offset = relas.view().at(end - 1).r_offset;
    bald_undefined_references::failed_relocation(obj, section, offset, error)
}

/// Apply one share with the loop for this link.
fn apply_share<'link>(
    job: &Job,
    dst: &mut [u8],
    obj: &ObjectFile<'link>,
    resolution: &Resolution<'link>,
    layout: &RelocationLayout<'_, 'link>,
    src: &'link [u8],
    part: Part,
) -> Result<bool> {
    if layout.many_merge_frags && obj.sections[job.section.section().index()].sh_flags & SHF_ALLOC == 0 {
        dispatch_ordered::<true>(job, dst, obj, resolution, layout, src, part)
    } else {
        dispatch_ordered::<false>(job, dst, obj, resolution, layout, src, part)
    }
}

fn dispatch_ordered<'link, const MERGE_FIRST: bool>(
    job: &Job,
    dst: &mut [u8],
    obj: &ObjectFile<'link>,
    resolution: &Resolution<'link>,
    layout: &RelocationLayout<'_, 'link>,
    src: &'link [u8],
    part: Part,
) -> Result<bool> {
    match (layout.lld, layout.report_errors.is_some()) {
        (false, false) => apply_part::<MERGE_FIRST, false, false>(job, dst, obj, resolution, layout, src, part),
        (false, true) => apply_part::<MERGE_FIRST, false, true>(job, dst, obj, resolution, layout, src, part),
        (true, false) => apply_part::<MERGE_FIRST, true, false>(job, dst, obj, resolution, layout, src, part),
        (true, true) => apply_part::<MERGE_FIRST, true, true>(job, dst, obj, resolution, layout, src, part),
    }
}

fn apply_part<'link, const MERGE_FIRST: bool, const LLD: bool, const INSPECT: bool>(
    job: &Job,
    dst: &mut [u8],
    obj: &ObjectFile<'link>,
    resolution: &Resolution<'link>,
    layout: &RelocationLayout<'_, 'link>,
    src: &'link [u8],
    part: Part,
) -> Result<bool> {
    let relas = obj.relas_scratch(job.section.section().index())?;
    let relas = relas.view();
    if relas.is_empty() {
        return Ok(false);
    }
    let merge_layout = MergeLayout::new(layout, job, obj, resolution);
    let mut slot = MergeSlot::<MERGE_FIRST>::empty();
    let mut caches = Caches { merge: slot.bind(job, obj, &merge_layout), twins: KeptTwinCache::new(obj, layout, job) };
    let section = Section::new::<MERGE_FIRST, LLD>(job, obj, resolution, layout, src, part.base);
    run::<_, MERGE_FIRST, LLD, INSPECT>(&section, &mut caches, dst, relas, part.first, relas.len().min(part.end))
}

/// Answers that a section's relocations need again and again.
trait Lookups {
    /// The symbol was already resolved into a merged section.
    fn merges(&self, symbol: usize) -> bool;
    /// The output address of the merged fragment at a symbol plus an addend.
    fn merged(&mut self, symbol: usize, addend: i64) -> Result<u64>;
    /// The address of the kept copy of a discarded symbol.
    fn twin(&mut self, symbol: SymbolId, offset: u64) -> Result<Option<u64>>;
}

/// The job's own caches.
struct Caches<'cache, 'a, 'data, 'link, const PREPARED: bool> {
    merge: MergeState<'cache, 'a, 'link, PREPARED>,
    twins: KeptTwinCache<'a, 'data, 'link>,
}

impl<const PREPARED: bool> Lookups for Caches<'_, '_, '_, '_, PREPARED> {
    #[inline(always)]
    fn merges(&self, symbol: usize) -> bool {
        self.merge.cached_symbol(symbol)
    }
    #[inline(always)]
    fn merged(&mut self, symbol: usize, addend: i64) -> Result<u64> {
        self.merge.resolve(symbol, addend)
    }
    #[inline(always)]
    fn twin(&mut self, symbol: SymbolId, offset: u64) -> Result<Option<u64>> {
        self.twins.find(symbol, offset)
    }
}

/// Apply the relocations `first..end` in order.
///
/// Forced inlining makes one large loop, which release builds need. Without optimization every
/// temporary would get its own stack slot, 2 MB in total, so debug builds keep the calls.
#[cfg_attr(not(debug_assertions), inline(always))]
fn run<L: Lookups, const MERGE_FIRST: bool, const LLD: bool, const INSPECT: bool>(
    section: &Section<'_, '_>,
    lookups: &mut L,
    dst: &mut [u8],
    relas: Relocations<'_>,
    first: usize,
    end: usize,
) -> Result<bool> {
    let mut discarded = false;
    let mut i = first;
    while i < end {
        let rela = relas.at(i);
        i += 1;
        if section.direct(dst, rela) {
            continue;
        }
        if section.row::<L, MERGE_FIRST, LLD, INSPECT>(lookups, &mut discarded, dst, rela)? {
            // The call after a TLS access is part of it.
            i += 1;
        }
    }
    Ok(discarded)
}

/// What the relocations of one section have in common.
struct Section<'a, 'link> {
    job: &'a Job,
    obj: &'a ObjectFile<'link>,
    resolution: &'a Resolution<'link>,
    layout: &'a RelocationLayout<'a, 'link>,
    src: &'link [u8],
    /// The section offset of the first byte of the output slice.
    base: usize,
    values: &'a [SymbolValue],
    symbol_flags: &'a [u8],
    shared_dyn: Option<&'a DynamicLayout<'a>>,
    branch_routes: Option<bald_veneer_routes::ShardedLookup<'a>>,
    /// Calls of absent functions can use the PLT.
    weak_calls: bool,
    unallocated: bool,
    /// What a field that names discarded storage holds.
    tombstone: Option<i64>,
    /// The base of LLD's TLS symbols is subtracted from their addresses.
    tls_offsets: bool,
    debug: Option<Tombstones>,
    dtp: DtpRelocations,
    deletions: Option<&'a SectionDels>,
    jump_flip: Option<&'a X86JumpFlip>,
    /// No earlier relocation needs a lookup in `deletions` or `jump_flip`,
    /// even in a block that loses its trailing jump. An addend can still name
    /// another section, so its remapping is independent of this bound.
    first_edit: u64,
    /// Most relocations of a debug link are absolute 64-bit words in debug
    /// sections against ordinary symbols (Chrome debug: 90M of 122M). Where no
    /// special case applies, such a word is just S + A, written directly; a
    /// symbol whose flags or zero value could take another branch still takes
    /// the general path.
    direct_words: bool,
}

impl<'a, 'link> Section<'a, 'link> {
    #[cfg_attr(not(debug_assertions), inline(always))]
    fn new<const MERGE_FIRST: bool, const LLD: bool>(
        job: &'a Job,
        obj: &'a ObjectFile<'link>,
        resolution: &'a Resolution<'link>,
        layout: &'a RelocationLayout<'a, 'link>,
        src: &'link [u8],
        base: usize,
    ) -> Self {
        let file = job.section.file().index();
        let flags = obj.sections[job.section.section().index()].sh_flags;
        let unallocated = flags & SHF_ALLOC == 0;
        // Both tables use the same symbol guard.
        let values = layout.values[file];
        let deletions = layout.deletions.section(job.section);
        let jump_flip = layout.x86_jump_flips.get(&job.section);
        let weak_calls = layout.dynamic.is_some() && flags & SHF_EXECINSTR != 0;
        Self {
            job,
            obj,
            resolution,
            layout,
            src,
            base,
            values,
            symbol_flags: &layout.symbol_flags[file][..values.len()],
            shared_dyn: find_dynamic(layout),
            branch_routes: find_routes(layout, flags),
            weak_calls,
            unallocated,
            tombstone: find_tombstone(job, obj, layout, unallocated),
            tls_offsets: LLD & (layout.tls_vaddr != 0),
            debug: find_debug::<LLD>(job, obj, layout),
            dtp: DtpRelocations::new(layout.arch),
            deletions,
            jump_flip,
            first_edit: find_edit(deletions, jump_flip),
            direct_words: MERGE_FIRST & unallocated & !weak_calls & untouched(layout, deletions, jump_flip),
        }
    }
}

fn find_debug<const LLD: bool>(
    job: &Job,
    obj: &ObjectFile<'_>,
    layout: &RelocationLayout<'_, '_>,
) -> Option<Tombstones> {
    if LLD { Tombstones::new(obj, layout, job) } else { None }
}

fn find_tombstone(
    job: &Job,
    obj: &ObjectFile<'_>,
    layout: &RelocationLayout<'_, '_>,
    unallocated: bool,
) -> Option<i64> {
    if !unallocated {
        return None;
    }
    let value = discarded::tombstone(obj, job.section.section(), layout.dead_reloc, layout.lld)?;
    Some(value as i64)
}

fn find_dynamic<'a>(layout: &'a RelocationLayout<'_, '_>) -> Option<&'a DynamicLayout<'a>> {
    let dynamic = layout.dynamic.as_ref()?;
    if dynamic.shared { Some(dynamic) } else { None }
}

fn find_routes<'a>(layout: &RelocationLayout<'a, '_>, flags: u64) -> Option<bald_veneer_routes::ShardedLookup<'a>> {
    if flags & SHF_EXECINSTR == 0 {
        return None;
    }
    layout.branch_routes?.lookup()
}

/// No relaxation or folding changes what a debug section's words name.
fn untouched(layout: &RelocationLayout<'_, '_>, deletions: Option<&SectionDels>, flip: Option<&X86JumpFlip>) -> bool {
    deletions.is_none() && flip.is_none() && layout.deletions.is_empty() && layout.icf_folded.is_empty()
}

/// The section offset of the first erased byte or flipped branch.
fn find_edit(deletions: Option<&SectionDels>, flip: Option<&X86JumpFlip>) -> u64 {
    let erased = match deletions {
        Some(deletions) => first_erased(deletions),
        None => u64::MAX,
    };
    match flip {
        Some(flip) => earlier(erased, flip.offset),
        None => erased,
    }
}

fn first_erased(deletions: &SectionDels) -> u64 {
    match deletions.first_edit() {
        Some(at) => at.0,
        None => u64::MAX,
    }
}

fn earlier(a: u64, b: u64) -> u64 {
    if a < b { a } else { b }
}

/// A symbol with one of these flags has no plain address.
const SPECIAL: u8 = symbol_flags::MERGE
    | symbol_flags::DISCARDED
    | symbol_flags::TLS
    | symbol_flags::DEFERRED
    | symbol_flags::UNBOUND_IMPORT
    | symbol_flags::RECOVER_DISCARDED;
