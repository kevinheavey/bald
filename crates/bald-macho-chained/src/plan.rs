//! What the table says about the image: which segment has which fixups, and
//! which records the imports need.

use bald_macho_chain_encoding::error::{ChainError, PlanError};
use bald_macho_chain_encoding::imports::ImportRow;
use bald_macho_chain_encoding::{
    Encoding, Fixup, FixupKind, IMPORT_LIMIT, Import, ImportId, ImportRecordId, Numbered, SegmentSpan,
    inline_bind_addend_fits,
};
use rustc_hash::FxHashMap;

use crate::pages::chain_segment;

/// The offsets and places of the segments, in order. `fixups` are in order too,
/// and none can be in two segments.
pub fn segment_order(segments: &[SegmentSpan], fixups: &[Fixup]) -> Result<Vec<(u64, usize)>, PlanError> {
    for segment in segments {
        if segment.offset.0.checked_add(segment.size).is_none() {
            return Err(PlanError::End { offset: segment.offset.0, size: segment.size });
        }
    }
    let mut order: Vec<(u64, usize)> =
        segments.iter().enumerate().map(|(index, segment)| (segment.offset.0, index)).collect();
    order.sort_unstable();
    let mut previous_end = 0;
    for &(_, index) in &order {
        let segment = &segments[index];
        if segment.size == 0 {
            continue;
        }
        let segment_end = segment.offset.0 + segment.size;
        if segment.offset.0 < previous_end {
            // __PAGEZERO and __TEXT can intentionally overlap in this
            // image-relative coordinate system. That is harmless when the
            // overlap contains no fixup; a fixup there would have two owners
            // and therefore two incompatible segment ordinals.
            let overlap_end = previous_end.min(segment_end);
            let first = fixups.partition_point(|fixup| fixup.offset < segment.offset.0);
            if first < fixups.len() && fixups[first].offset < overlap_end {
                return Err(PlanError::Owners(fixups[first].offset));
            }
        }
        previous_end = previous_end.max(segment_end);
    }
    Ok(order)
}

/// The pointer record has only a small inline addend field (8 unsigned
/// bits for PTR_64, 19 signed bits for an unauthenticated arm64e bind, and
/// none for an authenticated bind). Larger values live in the IMPORT
/// record instead. Since that record's addend applies to every pointer
/// naming it, one symbol used at +300 and -8 needs two import records.
pub fn number(fixups: &[Fixup], imports: usize, arm64e: bool) -> Result<Numbered, PlanError> {
    let mut rows: Vec<(ImportId, i64)> = Vec::new();
    let mut index: FxHashMap<(ImportId, i64), ImportRecordId> = FxHashMap::default();
    let mut records = Vec::with_capacity(fixups.len());
    for fixup in fixups {
        let record = match fixup.kind {
            FixupKind::Rebase { .. } => None,
            FixupKind::Bind { import, addend } => {
                if import.index() >= imports {
                    return Err(PlanError::Import { import: import.index(), count: imports });
                }
                let inline = inline_bind_addend_fits(arm64e, fixup.auth, addend);
                let key = (import, if inline { 0 } else { addend });
                let next = rows.len();
                let record = *index.entry(key).or_insert(ImportRecordId::new(next as u32));
                if record.index() == next {
                    if next >= IMPORT_LIMIT {
                        return Err(PlanError::Records);
                    }
                    rows.push(key);
                }
                Some(record)
            }
        };
        records.push(record);
    }
    Ok(Numbered { rows, records })
}

/// The end of the fixups in `segment`, of which `start` is the first.
fn fixups_end(segment: &SegmentSpan, fixups: &[Fixup], start: usize) -> Result<usize, PlanError> {
    let limit = segment.offset.0 + segment.size;
    let end = fixups.partition_point(|fixup| fixup.offset < limit).max(start);
    if start < end && fixups[start].offset < segment.offset.0 {
        return Err(PlanError::Before(fixups[start].offset));
    }
    Ok(end)
}

/// Write the chains of one segment, as [`chain_segment`].
fn chain(
    encoding: Encoding,
    image: &mut [u8],
    segment: &SegmentSpan,
    fixups: &[Fixup],
    records: &[Option<ImportRecordId>],
) -> Result<Vec<u16>, ChainError> {
    let Encoding { absolute, page_size, arm64e, base } = encoding;
    if absolute {
        chain_segment::<true>(image, segment, fixups, records, page_size, arm64e, base)
    } else {
        chain_segment::<false>(image, segment, fixups, records, page_size, arm64e, base)
    }
}

/// Write the chains of all segments and return where each page's starts.
/// Walks sorted non-overlapping segments and sorted fixups together, in one
/// linear pass that also catches fixups no segment covers.
pub fn chain_segments(
    image: &mut [u8],
    segments: &[SegmentSpan],
    order: &[(u64, usize)],
    fixups: &[Fixup],
    records: &[Option<ImportRecordId>],
    encoding: Encoding,
) -> Result<Vec<Vec<u16>>, PlanError> {
    let mut pages: Vec<Vec<u16>> = vec![Vec::new(); segments.len()];
    let mut cursor = 0;
    for &(_, index) in order {
        let segment = &segments[index];
        if segment.size == 0 {
            continue;
        }
        let end = fixups_end(segment, fixups, cursor)?;
        pages[index] = match chain(encoding, image, segment, &fixups[cursor..end], &records[cursor..end]) {
            Ok(starts) => starts,
            Err(error) => return Err(PlanError::Chain(error)),
        };
        cursor = end;
    }
    if cursor != fixups.len() {
        return Err(PlanError::Left { left: fixups.len() - cursor, count: fixups.len() });
    }
    Ok(pages)
}

/// The names of the imports, each with a zero byte, after an empty one. Also
/// where each starts.
pub fn names(imports: &[Import]) -> Result<(Vec<u8>, Vec<u32>), PlanError> {
    let mut size = 1usize;
    for import in imports {
        size = match size.checked_add(import.name.len()) {
            Some(end) if end < u32::MAX as usize => end + 1,
            _ => return Err(PlanError::Names),
        };
    }
    let mut bytes = Vec::with_capacity(size);
    bytes.push(0);
    let mut offsets = Vec::with_capacity(imports.len());
    for import in imports {
        offsets.push(bytes.len() as u32);
        bytes.extend_from_slice(&import.name);
        bytes.push(0);
    }
    Ok((bytes, offsets))
}

/// The records of the import table.
#[expect(clippy::manual_range_contains, reason = "Aeneas has no body for RangeInclusive::contains")]
pub fn import_rows(
    imports: &[Import],
    offsets: &[u32],
    records: &[(ImportId, i64)],
) -> Result<Vec<ImportRow>, PlanError> {
    let mut rows = Vec::with_capacity(records.len());
    for &(import, addend) in records {
        let from = &imports[import.index()];
        let ordinal = from.lib_ordinal.raw();
        if ordinal < -15 || ordinal > 65_520 {
            return Err(PlanError::Ordinal(ordinal));
        }
        rows.push(ImportRow { ordinal, weak: from.weak, name_offset: offsets[import.index()], addend });
    }
    Ok(rows)
}
