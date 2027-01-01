//! Plan the patch of one changed object from the record of the last link.
//!
//! `bald-input-cache-patch` says what a plan is and when a patch gives the bytes of a full link.

use bald_binary_read::{read_u32_le as rd_u32, read_u64_le as rd_u64};
use bald_elf_types::{
    Arch, R_AARCH64_ABS32, R_AARCH64_ABS64, R_AARCH64_PREL32, R_AARCH64_PREL64, R_RISCV_32, R_RISCV_32_PCREL,
    R_RISCV_64, R_X86_64_32, R_X86_64_32S, R_X86_64_64, R_X86_64_PC32, R_X86_64_PC64, R_X86_64_PLT32,
};
use bald_failure::Failure;
use bald_incremental_slots::checked_incremental_slot;
use bald_input_cache_fingerprint::{PatchBlobView, PatchHashFieldOffsets, decode_patch_blob};
use bald_input_cache_patch::{
    CachedPatch, FieldTarget, FieldWrite, OutputPatch, PatchCandidate, PatchFile, PatchMode, PatchSec, SectionHash,
    SymbolSizeCommit, WindowHash,
};
use bald_input_fingerprint::{Fingerprint, SecFp, SectionCheck, aggregate_hash, fingerprint_for_patch_reusing};
use bald_input_patch_bytes::InputBytes;
use bald_input_patch_compare::{Comparison, compare_output};
use bald_input_patch_spans::union::WindowUnion;
use bald_input_patch_spans::{PatchWindow, gap_copies, relaxed_size};
use bald_input_types::{SectionId, SymbolId};

/// A part that writes nothing to the output, and renews the hashes that have an offset.
#[inline]
fn refreshed(
    sechash_field_off: Option<usize>,
    new_sechash: u64,
    winhash_field_off: Option<usize>,
    new_winhash: u64,
) -> PatchSec {
    PatchSec {
        output: None,
        section_hash: sechash_field_off.map(|offset| SectionHash { offset, value: new_sechash }),
        window_hash: winhash_field_off.map(|offset| WindowHash { offset, value: new_winhash }),
    }
}

/// Cache-file pwrites refreshing the stored per-symbol sizes after a
/// SymSizes patch: (absolute file offset, new value).
fn secs_symsize_commits(blob_file_off: usize, pb: &PatchBlobView, fp: &Fingerprint) -> Option<Vec<SymbolSizeCommit>> {
    fp.sym_sizes
        .iter()
        .enumerate()
        .filter(|&(k, &sz)| pb.sym_sizes.get(k).is_some_and(|&old| old != sz))
        .map(|(k, &size)| {
            let symbol = SymbolId::from_usize_unchecked(k);
            Some(SymbolSizeCommit { cache_offset: blob_file_off + pb.symbol_size_field_offset(symbol)?, size })
        })
        .collect()
}

struct Previous {
    check: SectionCheck,
    flags: u8,
    size: u32,
    sechash: u64,
    winhash: u64,
}

enum Table {
    Relocations,
    Symbols,
    Frames,
}

enum Edit {
    Skip,
    Defer(Table),
    Restore(Comparison),
    Resize,
}

// Defer placement lookups until a comparison or repair needs them. A size change
// rules out both comparison and deferred metadata updates. A zero-copy
// marker owns layout space but no file bytes.
#[inline]
fn inspect(
    old: Previous,
    sec: &SecFp,
    compare: impl FnOnce() -> Comparison,
    table: impl FnOnce() -> Option<Table>,
) -> Option<Edit> {
    // Check the same bound as the cache writer, also on the new input.
    let same_size = u32::try_from(sec.body.len).ok()? == old.size;
    if old.flags & 128 != 0 {
        return if same_size { Some(Edit::Skip) } else { None };
    }
    let restore = same_size && sec.winhash == old.winhash;
    let comparison = match old.check {
        SectionCheck::Aggregate | SectionCheck::Ignored => return Some(Edit::Skip),
        SectionCheck::Hashed if same_size && sec.sechash == old.sechash => return Some(Edit::Skip),
        SectionCheck::Output if restore => match compare() {
            Comparison::Unchanged => return Some(Edit::Skip),
            change @ (Comparison::Changed | Comparison::Gaps(_)) => change,
        },
        SectionCheck::Hashed | SectionCheck::Output => Comparison::Changed,
    };
    if same_size && let Some(kind) = table() {
        return Some(Edit::Defer(kind));
    }
    if old.flags & 1 == 0 {
        return None;
    }
    Some(if restore { Edit::Restore(comparison) } else { Edit::Resize })
}

// Ordinary same-size copies preserve the slot tail. It may contain a veneer.
fn restore(sec: &SecFp, out_off: u64, windows: WindowUnion, comparison: Comparison) -> OutputPatch {
    let mode = match comparison {
        Comparison::Gaps(copies) => PatchMode::Gaps { copies, zero_to: 0 },
        Comparison::Unchanged | Comparison::Changed => PatchMode::Window { windows, zero_to: 0 },
    };
    OutputPatch { out_off: Some(out_off), size: sec.body.len as u64, src_off: sec.body.offset, mode }
}

fn size_write(output_offset: u64, value: u64) -> FieldWrite {
    FieldWrite { target: FieldTarget::Section, output_offset, value, width: 8 }
}

/// The output part of a section that keeps its size and what lies in its relocation windows: the stage-2
/// window-restore patch, valid for every relocation type, since restored windows carry the relaxation rewrites verbatim.
#[inline(always)]
fn restored(
    pb: &PatchBlobView,
    section: SectionId,
    sec: &SecFp,
    (out_off, job_size): (u64, u64),
    (windows, comparison): (WindowUnion, Comparison),
    incremental: bool,
) -> Option<OutputPatch> {
    if let Some(deletions) = pb.deletions.get(&section) {
        // Relaxation decides from relocations and addresses alone,
        // both unchanged, so it deletes the same ranges again.
        let windows = windows.into_explicit();
        let removed: u64 = deletions.iter().map(|&(_, count)| u64::from(count)).sum();
        if job_size != (sec.body.len as u64).checked_sub(removed)? {
            return None;
        }
        return Some(OutputPatch {
            out_off: Some(out_off),
            size: job_size,
            src_off: sec.body.offset,
            mode: PatchMode::Gaps { copies: gap_copies(&windows, deletions, sec.body.len)?, zero_to: 0 },
        });
    }
    if job_size != sec.body.len as u64
        && !(pb.incremental
            && incremental
            && pb.flags[section.index()] & (2 | 64) == 2
            && checked_incremental_slot(job_size)? == checked_incremental_slot(sec.body.len as u64)?)
    {
        return None;
    }
    Some(restore(sec, out_off, windows, comparison))
}

/// A section that changes its size, or its relocation windows, in the same slot.
struct Grown {
    output: OutputPatch,
    /// Slot slack that holds something else than fill.
    tail: Option<bald_input_patch_spans::ProtectedTail>,
    route_changes: Vec<bald_elf_incr_route::Change>,
}

/// Size drift, or window drift after an earlier drift patch (the
/// output's relocation positions are the PREVIOUS content's, which
/// the snapshot tracks): the transplant path. A same-size edit whose
/// windows moved lands here too; the slot check is then trivially equal.
/// Sound only under --incremental slack, within the
/// SAME quantized slot (the layout after the section is a function
/// of the slot), with a stored rela snapshot to transplant from,
/// pairwise-identical (info, addend) relocation records, and only
/// context-free relocation types (no GOT/TLS forms, whose stored
/// form depends on relaxation decisions read from source bytes).
#[inline(always)]
fn grown(
    pb: &PatchBlobView,
    fp: &Fingerprint,
    data: &[u8],
    (i, section, sec): (usize, SectionId, &SecFp),
    (out_off, job_size): (u64, u64),
    blob_offset: usize,
    output: &[u8],
) -> Option<Grown> {
    if !pb.incremental {
        return None;
    }
    // The slot slack only exists where the layout actually padded the
    // section (.text* execinstr); writing or zeroing past a section
    // that sits flush against its neighbor would corrupt the output.
    // Bit 6 marks layout deletions, whose bytes cannot be transplanted.
    if pb.flags[i] & (2 | 64) != 2 {
        return None;
    }
    let old_size = pb.sizes[i] as u64;
    // old relocation offsets are positions in the PREVIOUS content
    // (which may itself have drifted within the slot via an earlier
    // patch); the slot is the readable bound, not the layout-time size.
    let slot = checked_incremental_slot(old_size)?;
    // A thunk can occupy nominal slot slack. A resize would overwrite it
    // or leave it at an address a cold link moves: only reuse plain fill.
    let tail_at = usize::try_from(out_off.checked_add(old_size)?).ok()?;
    let tail_end = usize::try_from(out_off.checked_add(slot)?).ok()?;
    let tail = output.get(tail_at..tail_end)?;
    let mut small = [0; 256];
    let mut large = Vec::new();
    let fill = if tail.len() <= small.len() {
        &mut small[..tail.len()]
    } else {
        large.resize(tail.len(), 0);
        &mut large
    };
    bald_elf_code_fill::code_fill(fp.arch, fill, tail_at as u64);
    // Trap-only slot slack, like NOP slack, contains no thunk to protect.
    let trap = if fp.arch.is_x86_family() { 0xcc } else { 0 };
    if tail.iter().all(|&b| b == trap) {
        fill.fill(trap);
    }
    let protected = (tail != fill).then_some(bald_input_patch_spans::ProtectedTail {
        section,
        offset: out_off,
        size: old_size,
        capacity: slot,
    });
    if checked_incremental_slot(job_size)? != slot || checked_incremental_slot(sec.body.len as u64)? != slot {
        return None;
    }
    let snapshot = pb.relocation_snapshot(section)?;
    if snapshot.bytes.is_empty() && sec.rela.is_some() {
        return None;
    }
    let old_rela = snapshot.bytes;
    let new_rela: &[u8] = match &sec.rela {
        Some(rela) => rela.bytes(data)?,
        None => &[],
    };
    if old_rela.len() != new_rela.len() {
        return None;
    }
    let relocation_plan = bald_input_patch_relocs::prepare_with_body(
        bald_input_patch_relocs::Section {
            arch: fp.arch,
            index: i as u32,
            blob_offset,
            old_size,
            size: sec.body.len as u64,
            capacity: slot,
            unchanged_windows: sec.winhash == pb.winhash[i],
            alloc: sec.alloc,
        },
        old_rela,
        new_rela,
        data.get(sec.body.offset..sec.body.offset.checked_add(sec.body.len)?)?,
    )?;
    Some(Grown {
        output: OutputPatch {
            out_off: Some(out_off),
            size: old_size,
            src_off: sec.body.offset,
            mode: PatchMode::Resize {
                new_size: sec.body.len as u64,
                slot,
                transplants: relocation_plan.transplants,
                snapshot_file_off: blob_offset + snapshot.offset,
                new_rela: new_rela.to_vec(),
            },
        },
        tail: protected,
        route_changes: relocation_plan.route_changes,
    })
}

/// The sizes that a link writes for a symbol at `start` in `section`, for the input's size and for the recorded one.
#[inline(always)]
fn linked_sizes<S: std::hash::BuildHasher>(
    deletions: &std::collections::HashMap<SectionId, Vec<(u32, u32)>, S>,
    section: usize,
    start: u64,
    size: u64,
    recorded: u64,
) -> (u64, u64) {
    let deletions = deletions.get(&SectionId::from_usize_unchecked(section)).map_or(&[][..], |d| d);
    (relaxed_size(deletions, start, size), relaxed_size(deletions, start, recorded))
}

/// What a plan does for one section. The last three come with a part.
enum Planned {
    Nothing,
    /// A table whose changes follow those of other sections.
    Defer(Table),
    /// Not in the output: only the recorded hashes change.
    Unplaced,
    Kept,
    Grown(Option<bald_input_patch_spans::ProtectedTail>, Vec<bald_elf_incr_route::Change>),
}

/// The recorded hashes of section `i` that the new input changes, and where the cache holds them.
#[inline(always)]
fn new_hashes(
    pb: &PatchBlobView,
    i: usize,
    sec: &SecFp,
    fields: &PatchHashFieldOffsets,
    blob_offset: usize,
) -> (Option<SectionHash>, Option<WindowHash>) {
    let section_hash = match fields.section {
        Some(offset) if sec.sechash != pb.sechash[i] => {
            Some(SectionHash { offset: blob_offset + offset, value: sec.sechash })
        }
        _ => None,
    };
    let window_hash = match fields.relocation_window {
        Some(offset) if sec.winhash != pb.winhash[i] => {
            Some(WindowHash { offset: blob_offset + offset, value: sec.winhash })
        }
        _ => None,
    };
    (section_hash, window_hash)
}

/// Plan one section. Its part goes straight to `parts`, since a part is large and most patches have many.
#[inline(always)]
fn planned_section(
    (pb, fp, data, output): (&PatchBlobView, &Fingerprint, &[u8], &[u8]),
    (i, section, sec, check): (usize, SectionId, &SecFp, SectionCheck),
    windows: WindowUnion,
    blob_offset: usize,
    incremental: bool,
    parts: &mut Vec<PatchSec>,
) -> Option<Planned> {
    let old = Previous { check, flags: pb.flags[i], size: pb.sizes[i], sechash: pb.sechash[i], winhash: pb.winhash[i] };
    let edit = inspect(
        old,
        sec,
        || compare_output(windows.view(), sec, data, pb.jobs.get(&section), pb.deletions.get(&section), output),
        || {
            if fp.rela_target[i].is_some() {
                Some(Table::Relocations)
            } else if Some(section) == pb.symtab_idx {
                Some(Table::Symbols)
            } else if Some(section) == pb.eh_shndx {
                Some(Table::Frames)
            } else {
                None
            }
        },
    )?;
    let edit = match edit {
        Edit::Skip => return Some(Planned::Nothing),
        Edit::Defer(kind) => return Some(Planned::Defer(kind)),
        edit @ (Edit::Restore(_) | Edit::Resize) => edit,
    };
    let (section_hash, window_hash) = new_hashes(pb, i, sec, &pb.hash_field_offsets(section)?, blob_offset);
    let Some(&(out_off, job_size)) = pb.jobs.get(&section) else {
        // Not in the output (gc'd or stripped): the drift is
        // irrelevant, but refresh the stored hash on commit. Size
        // drift of an unplaced section never moves the layout.
        parts.push(PatchSec { output: None, section_hash, window_hash });
        return Some(Planned::Unplaced);
    };
    if let Edit::Restore(comparison) = edit {
        let same = restored(pb, section, sec, (out_off, job_size), (windows, comparison), incremental)?;
        parts.push(PatchSec { output: Some(same), section_hash, window_hash });
        return Some(Planned::Kept);
    }
    if !incremental {
        return None;
    }
    let Grown { output: part, tail, route_changes } =
        grown(pb, fp, data, (i, section, sec), (out_off, job_size), blob_offset, output)?;
    parts.push(PatchSec { output: Some(part), section_hash, window_hash });
    Some(Planned::Grown(tail, route_changes))
}

/// What the sections of an input add to its plan, before the tables that follow their verdicts.
struct Sections {
    parts: Vec<PatchSec>,
    drifted: Vec<SectionId>,
    /// Sections that change in their slot.
    resized: Vec<bool>,
    /// Sections whose body drift was approved via ANY patch mode this round
    /// (window restore or resize). st_size / FDE pc_range repairs are gated
    /// on this: approved body drift may change symbol sizes and FDE ranges.
    patched: Vec<bool>,
    // RELA follows its target's verdict. st_size and FDE pc_range
    // changes need the final set of approved body edits.
    relocations: Vec<usize>,
    symbols: bool,
    frames: bool,
    protected_tails: Vec<bald_input_patch_spans::ProtectedTail>,
    route_changes: Vec<bald_elf_incr_route::Change>,
    sizes: Vec<SymbolSizeCommit>,
}

/// Add what `planned_section` said about section `i`, whose size the cache holds at `size_field`.
#[inline(always)]
fn note_section(plan: &mut Sections, i: usize, planned: Planned, size_field: usize, size: usize) {
    match planned {
        Planned::Nothing => return,
        Planned::Defer(Table::Relocations) => plan.relocations.push(i),
        Planned::Defer(Table::Symbols) => plan.symbols = true,
        Planned::Defer(Table::Frames) => plan.frames = true,
        Planned::Unplaced => {}
        Planned::Kept => plan.patched[i] = true,
        Planned::Grown(tail, changes) => {
            plan.protected_tails.extend(tail);
            plan.route_changes.extend(changes);
            plan.sizes.push(SymbolSizeCommit { cache_offset: size_field, size: size as u32 });
            plan.resized[i] = true;
            plan.patched[i] = true;
        }
    }
    plan.drifted.push(SectionId::from_usize_unchecked(i));
}

/// Plan every section.
#[inline(always)]
fn planned_sections(
    pb: &PatchBlobView,
    fp: &Fingerprint,
    data: &[u8],
    output: &[u8],
    windows: Vec<WindowUnion>,
    blob_offset: usize,
    incremental: bool,
) -> Option<Sections> {
    let nsec = fp.secs.len();
    let mut plan = Sections {
        parts: Vec::new(),
        drifted: Vec::new(),
        resized: vec![false; nsec],
        patched: vec![false; nsec],
        relocations: Vec::new(),
        symbols: false,
        frames: false,
        protected_tails: Vec::new(),
        route_changes: Vec::new(),
        sizes: Vec::new(),
    };
    let mut next_size_field = blob_offset + pb.section_sizes_offset();
    let mut windows = windows.into_iter();
    for (i, sec) in fp.secs.iter().enumerate() {
        let check = pb.check(SectionId::from_usize_unchecked(i));
        let size_field = next_size_field;
        if matches!(check, SectionCheck::Hashed | SectionCheck::Output) {
            next_size_field += 4;
        }
        let planned = planned_section(
            (pb, fp, data, output),
            (i, SectionId::from_usize_unchecked(i), sec, check),
            windows.next()?,
            blob_offset,
            incremental,
            &mut plan.parts,
        )?;
        note_section(&mut plan, i, planned, size_field, sec.body.len);
    }
    Some(plan)
}

/// The relocations of a section that is not copied anew: only their symbols changed, to other forms of the same target.
#[inline(always)]
fn rerouted(
    pb: &PatchBlobView,
    fp: &Fingerprint,
    data: &[u8],
    target: usize,
    blob_offset: usize,
    incremental: bool,
    (additional_checks, route_changes): (&mut Vec<(usize, u32)>, &mut Vec<bald_elf_incr_route::Change>),
) -> Result<(), Failure> {
    let id = SectionId::from_usize_unchecked(target);
    let sec = &fp.secs[target];
    let deleted = pb.deletions.get(&id);
    if !pb.incremental
        || !incremental
        || sec.body.len as u64 != u64::from(pb.sizes[target])
        || sec.winhash != pb.winhash[target]
        || deleted.is_some()
        || pb.jobs.get(&id).is_none_or(|&(_, size)| size != sec.body.len as u64)
    {
        return Err(Failure::Unproven);
    }
    // Fixed coordinates and identical scalar windows need no slot
    // slack: this path changes only relocation metadata, including
    // data fields that materialize an indirect target address.
    let snapshot = pb.relocation_snapshot(id).ok_or(Failure::Unproven)?;
    let new = sec.rela.as_ref().ok_or(Failure::Unproven)?.bytes(data).ok_or(Failure::Unproven)?;
    let changes = bald_elf_incr_route::scalar_changes(fp.arch, snapshot.bytes, new).ok_or(Failure::Unproven)?;
    route_checks(changes, blob_offset, target as u32, snapshot.offset, (additional_checks, route_changes))
}

/// The recorded symbol of each changed relocation must be the one that the change is from.
#[inline(always)]
fn route_checks(
    changes: Vec<bald_elf_incr_route::ScalarChange>,
    blob_offset: usize,
    section: u32,
    snapshot: usize,
    (additional_checks, route_changes): (&mut Vec<(usize, u32)>, &mut Vec<bald_elf_incr_route::Change>),
) -> Result<(), Failure> {
    for change in changes {
        let ordinal = change.ordinal;
        let at = blob_offset
            .checked_add(snapshot)
            .ok_or(Failure::DoesNotFit)?
            .checked_add((ordinal as usize).checked_mul(24).ok_or(Failure::DoesNotFit)?)
            .ok_or(Failure::DoesNotFit)?
            .checked_add(8)
            .ok_or(Failure::DoesNotFit)?;
        word_checks(at, change.words, change.mask, additional_checks)?;
        route_changes.push(bald_elf_incr_route::Change { blob_offset, section, ordinal });
    }
    Ok(())
}

/// The words of a record at `at` that `mask` names.
#[inline(always)]
fn word_checks(at: usize, words: [u32; 4], mask: u8, checks: &mut Vec<(usize, u32)>) -> Result<(), Failure> {
    for (i, word) in words.into_iter().enumerate() {
        if mask & (1 << i) != 0 {
            checks.push((at.checked_add(i * 4).ok_or(Failure::DoesNotFit)?, word));
        }
    }
    Ok(())
}

/// Add a section to a sorted list, once.
#[inline(always)]
fn insert_section(sections: &mut Vec<SectionId>, id: SectionId) {
    if let Err(at) = sections.binary_search(&id) {
        sections.insert(at, id);
    }
}

/// The fields of unwind records that relocations write: their offsets in the section and their widths.
#[inline(always)]
fn frame_fields(arch: Arch, rela: &[u8]) -> Option<Vec<(u64, u64)>> {
    let mut fields = Vec::new();
    for r in rela.as_chunks::<24>().0 {
        let rtype = rd_u32(r, 8)?;
        let width = match (arch, rtype) {
            (Arch::X86_64, R_X86_64_64 | R_X86_64_PC64) => 8,
            (Arch::X86_64, R_X86_64_PC32 | R_X86_64_PLT32 | R_X86_64_32 | R_X86_64_32S) => 4,
            (Arch::Aarch64, R_AARCH64_ABS64 | R_AARCH64_PREL64) => 8,
            (Arch::Aarch64, R_AARCH64_ABS32 | R_AARCH64_PREL32) => 4,
            (Arch::Riscv64, R_RISCV_64) => 8,
            (Arch::Riscv64, R_RISCV_32 | R_RISCV_32_PCREL) => 4,
            _ => return None,
        };
        fields.push((rd_u64(r, 0)?, width));
    }
    Some(fields)
}

/// What the linker writes in the record of `len` bytes at `in_off`: the CIE pointer and every relocated field.
#[inline(always)]
fn frame_windows(relas: &[(u64, u64)], in_off: usize, len: usize) -> Option<Vec<PatchWindow>> {
    let mut windows = vec![PatchWindow { start: 4, end: 8 }]; // CIE pointer
    for &(r_off, width) in relas {
        let Some(rel) = (r_off as usize).checked_sub(in_off) else {
            continue;
        };
        if rel >= len {
            continue;
        }
        if rel + width as usize > len {
            return None;
        }
        windows.push(PatchWindow { start: rel, end: rel + width as usize });
    }
    Some(windows)
}

/// The size field of an output's symbol entry, unless the link left it at zero: an indirect
/// function's symbol can name its stub. Any other size was not expected.
#[inline(always)]
fn size_field(output: &[u8], entry: u64, st_info: u8, old_size: u64) -> Option<Option<u64>> {
    let row = output.get(usize::try_from(entry).ok()?..)?.first_chunk::<24>()?;
    let stub = st_info & 15 == bald_elf_types::STT_GNU_IFUNC && row[4] & 15 == bald_elf_types::STT_FUNC;
    match rd_u64(row, 16)? {
        0 if stub => (old_size != 0).then_some(None),
        size => (size == old_size).then_some(Some(entry + 16)),
    }
}

/// The section of a symbol with the index field `raw`, or `wide` if the table of extended indices has it.
#[inline(always)]
fn symbol_home(raw: u16, wide: Option<u32>) -> Option<usize> {
    if raw == bald_elf_types::SHN_XINDEX {
        wide.map(|index| index as usize)
    } else if raw >= bald_elf_types::SHN_LORESERVE {
        None
    } else {
        Some(raw as usize)
    }
}

/// The new size of a symbol in an output table that starts at `table`, if the symbol has a slot there.
#[inline(always)]
fn slot_write(
    output: &[u8],
    (table, slot): (u64, Option<usize>),
    st_info: u8,
    old_size: u64,
    new_size: u64,
) -> Option<Option<FieldWrite>> {
    let Some(slot) = slot else {
        return Some(None);
    };
    if table == 0 {
        return None;
    }
    let field = size_field(output, table + slot as u64 * 24, st_info, old_size)?;
    Some(field.map(|output_offset| size_write(output_offset, new_size)))
}

/// The sizes that a link writes for the symbols whose size changed, in `.symtab` and `.dynsym`. `i` is the input's symbol table.
#[inline(always)]
fn size_writes(
    pb: &PatchBlobView,
    fp: &Fingerprint,
    data: &[u8],
    i: usize,
    patched: &[bool],
    output: &[u8],
) -> Option<Vec<FieldWrite>> {
    let (nsec, sec) = (fp.secs.len(), &fp.secs[i]);
    let (so, sn) = (sec.body.offset, sec.body.len);
    // Resolve extended indices only if a changed size needs one. The
    // marker is not section 65535, even when that section exists.
    let extended = std::cell::LazyCell::new(|| {
        let view = bald_elf64_view::Elf64View::parse(data).ok()?;
        (0..nsec).find_map(|index| {
            let section = view.section(index)?;
            (section.section_type() == bald_elf_types::SHT_SYMTAB_SHNDX && section.link() as usize == i)
                .then(|| data.get(section.file_range(data.len())?))
                .flatten()
        })
    });
    // Only these parts of the record, which holds borrows itself.
    let (old_sizes, deletions) = (&pb.sym_sizes[..], &pb.deletions);
    let (slots, dynamic_slots) = (&pb.sym_slots, &pb.dynsym_slots);
    let (symtab, dynsym, has_dynsym) = (pb.out_symtab_off, pb.out_dynsym_off, pb.has_dynsym);
    let mut writes = Vec::new();
    for k in 0..fp.sym_sizes.len() {
        let input_symbol = SymbolId::from_usize_unchecked(k);
        if fp.sym_sizes[k] == old_sizes[k] {
            continue;
        }
        if 24 * (k + 1) > sn {
            return None;
        }
        let e = &data[so + 24 * k..so + 24 * k + 24];
        let st_info = e[4];
        let raw = u16::from_le_bytes([e[6], e[7]]);
        let wide = if raw == bald_elf_types::SHN_XINDEX {
            (*extended).and_then(|table| rd_u32(table, k.checked_mul(4)?))
        } else {
            None
        };
        let st_shndx = symbol_home(raw, wide)?;
        if st_shndx >= nsec || !patched[st_shndx] {
            return None;
        }
        let start = rd_u64(e, 8)?;
        let raw_size = rd_u64(e, 16)?;
        let recorded = u64::from(old_sizes[k]);
        let (new_size, old_size) = linked_sizes(deletions, st_shndx, start, raw_size, recorded);
        // If the symbol was not emitted into the output symtab (stripped
        // or unnamed), there is nothing to repair.
        let slot = slots.get(&input_symbol).map(|slot| slot.index());
        writes.extend(slot_write(output, (symtab, slot), st_info, old_size, new_size)?);
        // An EXPORTED global's size also lives in its dynsym entry.
        // The dynamic writer records a slot for every dynsym entry
        // defined by a regular object symbol, so absence from the map
        // proves the symbol isn't exported — symtab-only is complete.
        let exported = if st_info >> 4 != 0 && has_dynsym {
            dynamic_slots.get(&input_symbol).map(|slot| slot.index())
        } else {
            None
        };
        // A GNU link keeps an earlier size where the input gives none.
        if exported.is_some() && raw_size == 0 {
            return None;
        }
        writes.extend(slot_write(output, (dynsym, exported), st_info, old_size, new_size)?);
    }
    Some(writes)
}

/// The hashes of relocation tables that changed. The target of each was resized, or only its routes changed.
#[inline(always)]
fn relocation_parts(
    (pb, fp, data): (&PatchBlobView, &Fingerprint, &[u8]),
    tables: Vec<usize>,
    resized: &[bool],
    blob_offset: usize,
    incremental: bool,
    (additional_checks, route_changes): (&mut Vec<(usize, u32)>, &mut Vec<bald_elf_incr_route::Change>),
    (drifted, parts): (&mut Vec<SectionId>, &mut Vec<PatchSec>),
) -> Result<(), Failure> {
    for i in tables {
        let section = SectionId::from_usize_unchecked(i);
        let target = fp.rela_target[i].ok_or(Failure::Unproven)?.index();
        if !resized[target] {
            let changes = (&mut *additional_checks, &mut *route_changes);
            rerouted(pb, fp, data, target, blob_offset, incremental, changes)?;
            insert_section(drifted, SectionId::from_usize_unchecked(target));
        }
        let hash_fields = pb.hash_field_offsets(section).ok_or(Failure::Unproven)?;
        parts.push(refreshed(
            hash_fields.section.map(|offset| blob_offset + offset),
            fp.secs[i].sechash,
            hash_fields.relocation_window.map(|offset| blob_offset + offset),
            fp.secs[i].winhash,
        ));
    }
    Ok(())
}

/// One part for each unwind record that the output has, and that kept its place in the input.
#[inline(always)]
fn frame_parts(
    pb: &PatchBlobView,
    (i, sec): (usize, &SecFp),
    records: &[bald_input_fingerprint::FdeRec],
    relas: &[(u64, u64)],
    hash_fields: &PatchHashFieldOffsets,
    blob_offset: usize,
    parts: &mut Vec<PatchSec>,
) -> Result<(), Failure> {
    for (nf, of) in records.iter().zip(&pb.fdes) {
        if nf.in_off != of.in_off || nf.len != of.len {
            return Err(Failure::Unproven);
        }
        let Some(out_off) = of.out_off else {
            continue; // not emitted (function gc'd): nothing to repair
        };
        let (in_off, len) = (nf.in_off as usize, nf.len as usize);
        let windows = frame_windows(relas, in_off, len).ok_or(Failure::Unproven)?;
        let (section_hash, window_hash) = new_hashes(pb, i, sec, hash_fields, blob_offset);
        parts.push(PatchSec {
            output: Some(OutputPatch {
                out_off: Some(out_off),
                size: len as u64,
                src_off: sec.body.offset + in_off,
                mode: PatchMode::Window { windows: windows.into(), zero_to: 0 },
            }),
            section_hash,
            window_hash,
        });
    }
    Ok(())
}

/// The sizes of symbols that changed with the sections that they are in, and what the cache then holds.
#[inline(always)]
fn symbol_part(
    (pb, fp, data, output): (&PatchBlobView, &Fingerprint, &[u8], &[u8]),
    patched: &[bool],
    blob_offset: usize,
    parts: &mut Vec<PatchSec>,
) -> Option<Vec<SymbolSizeCommit>> {
    let symtab_section = pb.symtab_idx?;
    let i = symtab_section.index();
    if !pb.incremental || fp.masked_symtab_hash != pb.masked_symtab_hash || fp.sym_sizes.len() != pb.sym_sizes.len() {
        return None;
    }
    let writes = size_writes(pb, fp, data, i, patched, output)?;
    let commits = secs_symsize_commits(blob_offset, pb, fp)?;
    let hash_fields = pb.hash_field_offsets(symtab_section)?;
    let (section_hash, window_hash) = new_hashes(pb, i, &fp.secs[i], &hash_fields, blob_offset);
    parts.push(PatchSec {
        output: Some(OutputPatch { out_off: None, size: 0, src_off: 0, mode: PatchMode::FieldWrites { writes } }),
        section_hash,
        window_hash,
    });
    Some(commits)
}

/// Instruction deletion also rewrites constant FDE ranges. Such bodies
/// need the layout pass; restoring only pointer relocations is unsafe.
#[inline(always)]
fn deletes_code(pb: &PatchBlobView) -> bool {
    pb.jobs.keys().any(|section| pb.flags[section.index()] & 64 != 0)
}

/// The unwind records, whose fields in the output come from relocations that did not change.
#[inline(always)]
fn unwind_parts(
    (pb, fp, data, output): (&PatchBlobView, &Fingerprint, &[u8], &[u8]),
    blob_offset: usize,
    parts: &mut Vec<PatchSec>,
) -> Result<(), Failure> {
    if deletes_code(pb) {
        return Err(Failure::Unproven);
    }
    let eh_shndx = pb.eh_shndx.ok_or(Failure::Unproven)?;
    let i = eh_shndx.index();
    let hash_fields = pb.hash_field_offsets(eh_shndx).ok_or(Failure::Unproven)?;
    let eh = fp.eh.as_ref().ok_or(Failure::Unproven)?;
    // The output's FDE bytes are the input's verbatim except the fields
    // the linker writes: the CIE-pointer at record+4 and every
    // relocated field (pc_begin, LSDA pointer). So the repair is a
    // per-FDE window patch — copy the NEW record body, restore the
    // linker-written fields from the old output — which carries
    // pc_range, CFI advance deltas, and any other body drift in one
    // move. Sound iff the record structure (boundaries, CIE bytes) and
    // the relocation records are unchanged, and the restored fields'
    // applied values are position/symbol-derived quantities the stable
    // layout keeps fixed.
    if !pb.incremental || eh.shndx != eh_shndx || eh.struct_hash != pb.eh_struct_hash || eh.fdes.len() != pb.fdes.len()
    {
        return Err(Failure::Unproven);
    }
    let sec = &fp.secs[i];
    // Relocation identity: the .rela.eh_frame section must be
    // byte-identical to the recorded generation (its own sechash is
    // judged here, not in the main loop — RELA sections are deferred).
    if let Some(j) = (0..fp.secs.len()).find(|&j| fp.rela_target[j].is_some_and(|target| target.index() == i))
        && fp.secs[j].sechash != pb.sechash[j]
    {
        return Err(Failure::Unproven);
    }
    // Per-FDE restore windows from the CURRENT relas (verified equal to
    // the old): field offsets are record-relative.
    let relas = match &sec.rela {
        Some(rela) => frame_fields(fp.arch, rela.bytes(data).ok_or(Failure::Unproven)?).ok_or(Failure::Unproven)?,
        None => Vec::new(),
    };
    let records = eh.fdes.iter().zip(&pb.fdes).filter_map(|(new, old)| {
        let at = sec.body.offset + new.in_off as usize;
        Some((old.out_off?, data.get(at..at + new.len as usize)?))
    });
    bald_elf_replace_eh::ranges::fit(output, records).then_some(()).ok_or(Failure::Unproven)?;
    frame_parts(pb, (i, sec), &eh.fdes, &relas, &hash_fields, blob_offset, parts)?;
    // All FDEs skipped (nothing emitted): still refresh the hashes.
    let (section_hash, window_hash) = new_hashes(pb, i, sec, &hash_fields, blob_offset);
    parts.push(PatchSec { output: None, section_hash, window_hash });
    Ok(())
}

/// Shape-check one changed object against its cached fingerprint and build
/// its patch instructions. None on any shape drift or missing state — the
/// caller falls back to a full link.
pub fn build_patch_file(
    cached: CachedPatch<'_>,
    c: &PatchCandidate,
    data: InputBytes,
    new_chash: u64,
    verified_time: Option<bald_input_name::NoteTime>,
    output: &[u8],
) -> Option<PatchFile> {
    if cached.patch.is_empty() {
        return None;
    }
    let pb = decode_patch_blob(cached.patch)?;
    let mut fp = fingerprint_for_patch_reusing(
        &data,
        &|i| pb.check(SectionId::from_usize_unchecked(i)) == SectionCheck::Output,
        &pb.window_proofs,
    )?;
    if fp.arch != pb.arch
        || fp.secs.len() != pb.sechash.len()
        || fp.shdr_hash != pb.shdr_hash
        || fp.strtab_hash != pb.strtab_hash
        || cached.incremental && bald_elf64_view::runs_on::any(&data)
    {
        return None;
    }
    let mut additional_checks = Vec::new();
    // Any change to an aggregated (ineligible) section is fatal.
    let aggregated = |i| pb.check(SectionId::from_usize_unchecked(i)) == SectionCheck::Aggregate;
    if aggregate_hash(&fp.secs, aggregated) != pb.aggregate_hash {
        return None;
    }
    let patch_blob_file_off = cached.patch_file_off;
    let mut symbol_sizes_changed = false;
    let windows = fp.patch_windows.take()?;
    let plan = planned_sections(&pb, &fp, &data, output, windows, patch_blob_file_off, cached.incremental)?;
    let Sections { parts: mut secs, mut drifted, resized, patched, relocations, .. } = plan;
    let Sections { protected_tails, mut route_changes, sizes: mut symsize_commits, .. } = plan;
    // Deferred rela-table drifts: sound only when the target was approved
    // as a resize (the pairwise check validated the records and the new
    // snapshot replaces the old on commit). Refresh their stored hashes.
    let changes = (&mut additional_checks, &mut route_changes);
    relocation_parts(
        (&pb, &fp, &data),
        relocations,
        &resized,
        patch_blob_file_off,
        cached.incremental,
        changes,
        (&mut drifted, &mut secs),
    )
    .ok()?;
    if plan.symbols {
        let commits = symbol_part((&pb, &fp, &data, output), &patched, patch_blob_file_off, &mut secs)?;
        symbol_sizes_changed = !commits.is_empty();
        symsize_commits.extend(commits);
    }
    if plan.frames {
        unwind_parts((&pb, &fp, &data, output), patch_blob_file_off, &mut secs).ok()?;
    }
    Some(PatchFile {
        protected_tails,
        route_changes,
        member_drifts: None,
        branches_changed: fp.branch_hash != pb.branch_hash,
        symbol_sizes_changed,
        // The caller, which holds the blob, computes it (see
        // `bald_fast_relink_cache`'s `build_patch_file`).
        new_patch_check: 0,
        additional_checks,
        key_renames: Vec::new(),
        path: c.path.to_owned(),
        input_size: data.len() as u64,
        data,
        secs,
        drifted,
        symsize_commits,
        note: c.fields,
        entry_mtime_off: cached.entry_mtime_off,
        new_chash,
        verified_time,
    })
}

#[test]
fn refreshes_pair_only_present_hashes_with_their_values() {
    for section in [None, Some(0), Some(32)] {
        for window in [None, Some(8)] {
            let patch = refreshed(section, 17, window, 23);
            assert!(patch.output.is_none());
            assert_eq!(patch.section_hash.map(|h| (h.offset, h.value)), section.map(|at| (at, 17)));
            assert_eq!(patch.window_hash.map(|h| (h.offset, h.value)), window.map(|at| (at, 23)));
        }
    }
}

#[cfg(target_pointer_width = "64")]
#[test]
fn compared_size_must_fit_the_cache() {
    let check = SectionCheck::Output;
    let old = Previous { check, flags: 1, size: 7, sechash: 0, winhash: 0 };
    let sec = SecFp {
        body: bald_input_fingerprint::FileSpan { offset: 0, len: (1 << 32) + 7 },
        sechash: 0,
        winhash: 0,
        eligible: true,
        pad: false,
        executable: false,
        rela: None,
        alloc: true,
        relocated: false,
        check,
    };
    assert!(inspect(old, &sec, || panic!("compared truncated length"), || None).is_none());
}
