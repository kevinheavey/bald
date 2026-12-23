//! `LC_DYLD_CHAINED_FIXUPS`, the modern replacement for the `LC_DYLD_INFO`
//! rebase/bind opcode streams.
//!
//! The classic scheme ships a bytecode program in __LINKEDIT telling dyld
//! where to write. Chained fixups instead put the information **in the data
//! itself**: every fixed-up pointer slot holds a packed record carrying either
//! a rebase target or an import ordinal, plus a `next` field giving the
//! distance to the following fixup in the same page. dyld walks one chain per
//! page. __LINKEDIT then only has to say where each chain starts.
//!
//! Layout of the blob (all offsets relative to its own start):
//!
//! ```text
//!   dyld_chained_fixups_header
//!   dyld_chained_starts_in_image      { seg_count, seg_info_offset[seg_count] }
//!     dyld_chained_starts_in_segment  { .., page_size, pointer_format, .., page_start[] }
//!   dyld_chained_import[]             { lib_ordinal:8, weak:1, name_offset:23 }
//!   symbol strings
//! ```
//!
//! Verified field-by-field against an `ld64` binary: header
//! `version=0, import_fmt=1, sym_fmt=0`, `pointer_format=6`
//! (`DYLD_CHAINED_PTR_64_OFFSET`), `page_size=0x4000` on arm64, and a
//! `seg_info_offset` of 0 for segments with no fixups.

use rustc_hash::FxHashMap;
use std::collections::hash_map::Entry;

use bald_macho_chain_encoding::imports::ImportRow;
use bald_macho_chain_encoding::table::write_table;
use bald_macho_chain_encoding::{
    DYLD_CHAINED_PTR_64_OFFSET, DYLD_CHAINED_PTR_ARM64E_USERLAND, DiagnosticResult, Fixup, FixupKind, Import, ImportId,
    ImportRecordId, SegmentSpan, inline_bind_addend_fits, invariant, unsupported,
};

mod pages;

/// Write the chain into the image and build the __LINKEDIT blob.
///
/// `image` is the whole output; each fixup's slot is overwritten with its
/// packed record, so this must run AFTER every other writer has had its say —
/// the packed value replaces whatever address was there.
pub fn build(
    image: &mut [u8],
    segments: &[SegmentSpan],
    fixups: &mut [Fixup],
    imports: &[Import],
    page_size: u64,
    // arm64e needs its own pointer format and packing; everything else uses
    // DYLD_CHAINED_PTR_64_OFFSET.
    arm64e: bool,
) -> DiagnosticResult<Vec<u8>> {
    build_impl::<false>(image, segments, fixups, imports, page_size, arm64e, 0)
}

/// Encode chains for a deployment target. Older formats hold absolute
/// unauthenticated targets; authenticated arm64e targets remain offsets.
pub fn build_for_target(
    image: &mut [u8],
    segments: &[SegmentSpan],
    fixups: &mut [Fixup],
    imports: &[Import],
    page_size: u64,
    arm64e: bool,
    absolute_base: Option<u64>,
) -> DiagnosticResult<Vec<u8>> {
    match absolute_base {
        Some(base) => build_impl::<true>(image, segments, fixups, imports, page_size, arm64e, base),
        None => build(image, segments, fixups, imports, page_size, arm64e),
    }
}
fn build_impl<const ABSOLUTE: bool>(
    image: &mut [u8],
    segments: &[SegmentSpan],
    fixups: &mut [Fixup],
    imports: &[Import],
    page_size: u64,
    arm64e: bool,
    image_base: u64,
) -> DiagnosticResult<Vec<u8>> {
    if page_size == 0 {
        return Err(invariant("chained-fixup page size must be nonzero"));
    }
    let encoded_page_size = u16::try_from(page_size)
        .map_err(|_| unsupported(format!("chained-fixup page size {page_size:#x} exceeds u16")))?;

    for seg in segments {
        seg.offset.0.checked_add(seg.size).ok_or_else(|| {
            invariant(format!("chained-fixup segment {:#x}+{:#x} overflows its address range", seg.offset.0, seg.size))
        })?;
    }
    let mut segment_order: Vec<usize> = (0..segments.len()).collect();
    segment_order.sort_by_key(|&index| (segments[index].offset.0, index));
    fixups.sort_by_key(|f| f.offset);
    let mut previous_end = None;
    for &index in &segment_order {
        let segment = &segments[index];
        if segment.size == 0 {
            continue;
        }
        let segment_end = segment.offset.0 + segment.size;
        if let Some(earlier_end) = previous_end
            && segment.offset.0 < earlier_end
        {
            // __PAGEZERO and __TEXT can intentionally overlap in this
            // image-relative coordinate system. That is harmless when the
            // overlap contains no fixup; a fixup there would have two owners
            // and therefore two incompatible segment ordinals.
            let overlap_end = earlier_end.min(segment_end);
            let first = fixups.partition_point(|fixup| fixup.offset < segment.offset.0);
            if fixups.get(first).is_some_and(|fixup| fixup.offset < overlap_end) {
                return Err(invariant(format!(
                    "fixup at {:#x} belongs to overlapping segment spans",
                    fixups[first].offset
                )));
            }
        }
        previous_end = Some(previous_end.map_or(segment_end, |end| end.max(segment_end)));
    }

    // The pointer record has only a small inline addend field (8 unsigned
    // bits for PTR_64, 19 signed bits for an unauthenticated arm64e bind, and
    // none for an authenticated bind). Larger values live in the IMPORT
    // record instead. Since that record's addend applies to every pointer
    // naming it, one symbol used at +300 and -8 needs two import records.
    let mut import_records: Vec<(ImportId, i64)> = Vec::new();
    let mut import_record_index: FxHashMap<(ImportId, i64), ImportRecordId> = FxHashMap::default();
    // Each bind fixup's record, by its index in the sorted fixups.
    let mut bind_records: Vec<Option<ImportRecordId>> = vec![None; fixups.len()];
    for (fixup, bind_record) in fixups.iter().zip(&mut bind_records) {
        let FixupKind::Bind { import, addend } = fixup.kind else {
            continue;
        };
        if import.index() >= imports.len() {
            return Err(invariant(format!(
                "chained bind names import {}, but only {} imports exist",
                import.index(),
                imports.len()
            )));
        }
        let inline = inline_bind_addend_fits(arm64e, fixup.auth, addend);
        let record_addend = if inline { 0 } else { addend };
        let key = (import, record_addend);
        let record = match import_record_index.entry(key) {
            Entry::Occupied(entry) => *entry.get(),
            Entry::Vacant(entry) => {
                // Both formats' bind records have a 24-bit ordinal.
                let import_limit = 1 << 24;
                if import_records.len() >= import_limit {
                    return Err(unsupported(format!(
                        "more than {import_limit} chained imports exceed the pointer format's limit"
                    )));
                }
                let index =
                    u32::try_from(import_records.len()).map_err(|_| unsupported("chained-import count exceeds u32"))?;
                import_records.push(key);
                let record = ImportRecordId::new(index);
                entry.insert(record);
                record
            }
        };
        *bind_record = Some(record);
    }
    let absolute = ABSOLUTE && (!arm64e || import_records.len() <= 0x10000);
    let pointer_format = match (arm64e, absolute) {
        (true, true) => 1u16, // DYLD_CHAINED_PTR_ARM64E
        (true, false) => DYLD_CHAINED_PTR_ARM64E_USERLAND,
        (false, true) => 2u16, // DYLD_CHAINED_PTR_64
        (false, false) => DYLD_CHAINED_PTR_64_OFFSET,
    };
    // Walk sorted non-overlapping segments and sorted fixups together, in one
    // linear pass that also catches fixups no segment covers.
    let mut seg_pages: Vec<Vec<u16>> = vec![Vec::new(); segments.len()];
    let mut fixup_cursor = 0usize;
    for &segment_index in &segment_order {
        let seg = &segments[segment_index];
        if seg.size == 0 {
            continue;
        }
        if fixups.get(fixup_cursor).is_some_and(|fixup| fixup.offset < seg.offset.0) {
            return Err(invariant(format!(
                "chained fixup at {:#x} lies outside every segment span",
                fixups[fixup_cursor].offset
            )));
        }
        let seg_end = seg.offset.0 + seg.size;
        let segment_start = fixup_cursor;
        while fixups.get(fixup_cursor).is_some_and(|fixup| fixup.offset < seg_end) {
            fixup_cursor += 1;
        }
        let (own, records) = (segment_start..fixup_cursor, &bind_records[segment_start..fixup_cursor]);
        let chain = if absolute { pages::chain_segment::<true> } else { pages::chain_segment::<false> };
        seg_pages[segment_index] =
            chain(image, seg, &fixups[own], records, page_size, arm64e, image_base).map_err(|error| {
                if error.unsupported() { unsupported(error.to_string()) } else { invariant(error.to_string()) }
            })?;
    }
    if fixup_cursor != fixups.len() {
        return Err(invariant(format!(
            "{} of {} chained fixups lie outside every segment span and would never \
             be applied",
            fixups.len() - fixup_cursor,
            fixups.len()
        )));
    }

    let symbol_bytes = imports.iter().try_fold(1usize, |size, imp| {
        size.checked_add(imp.name.len())
            .and_then(|size| size.checked_add(1))
            .ok_or_else(|| unsupported("chained-import symbol strings overflow usize"))
    })?;
    u32::try_from(symbol_bytes).map_err(|_| unsupported("chained-import symbol strings exceed 4 GiB"))?;
    let mut symbols = Vec::with_capacity(symbol_bytes);
    symbols.push(0); // index 0 is the empty string
    let mut name_offsets: Vec<u32> = Vec::with_capacity(imports.len());
    for imp in imports {
        let name_off =
            u32::try_from(symbols.len()).map_err(|_| unsupported("chained-import symbol strings exceed 4 GiB"))?;
        name_offsets.push(name_off);
        symbols.extend_from_slice(&imp.name);
        symbols.push(0);
    }
    let mut rows = Vec::with_capacity(import_records.len());
    for &(original, addend) in &import_records {
        let imp = &imports[original.index()];
        let ordinal = imp.lib_ordinal.raw();
        if !(-15..=65_520).contains(&ordinal) {
            return Err(unsupported(format!("dylib ordinal {ordinal} does not fit a chained import")));
        }
        rows.push(ImportRow { ordinal, weak: imp.weak, name_offset: name_offsets[original.index()], addend });
    }
    write_table(encoded_page_size, pointer_format, segments, &seg_pages, &rows, &symbols)
        .ok_or_else(|| unsupported("chained-fixup table exceeds its 32-bit positions"))
}
