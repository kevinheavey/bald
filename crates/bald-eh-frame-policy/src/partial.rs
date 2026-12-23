use anyhow::{Context, Result};
use bald_binary_read::endian::Endian;
use bald_eh_frame_read::{Entry, Format, Record, records};
use bald_input_types::{FileRef, InputSectionId, ObjectFile};
use bald_layout_placement::{Deletions, SectionDels};
use rayon::prelude::{IndexedParallelIterator, ParallelIterator};
use rustc_hash::FxHashMap;

#[derive(PartialEq, Eq)]
enum Survival {
    Unseen,
    RemovedOnly,
    Live,
}
struct Cie {
    range: (u32, u32),
    pointer: Option<u8>,
    survival: Survival,
}

// Cache width and aligned-pointer policy once per CIE. Unsupported formats
// remain opaque, rather than entering the record loop's fixed-width reader.
fn pointer_format(record: Record<'_>, word: usize) -> Option<u8> {
    if record.format() != Format::Dwarf32 {
        return None;
    }
    let encoding = bald_eh_frame_read::augmentation::fde_encoding(
        record.bytes(),
        word,
        bald_eh_frame_read::augmentation::AugmentationScan::All,
    )
    .ok()?;
    let width = match encoding & 15 {
        0 | 8 => word as u8,
        2 | 10 => 2,
        3 | 11 => 4,
        4 | 12 => 8,
        _ => return None,
    };
    Some(width | if encoding & 0x70 == 0x50 { 0x80 } else { 0 })
}

/// Return only a proven zero range's input byte interval. Unknown formats
/// stay untouched; a relocation in this interval can supply a nonzero range.
#[inline(always)]
fn zero_range(record: Record<'_>, pointer: u8, word: usize) -> Option<(u64, u64)> {
    if record.format() != Format::Dwarf32 {
        return None;
    }
    let bytes = record.bytes();
    // Ordinary fixed fields use constant byte offsets. Only aligned pointer
    // encodings need the address-dependent padding calculation.
    let (range, width) = match pointer {
        2 => {
            if u16::from_ne_bytes(bytes.get(10..12)?.try_into().ok()?) != 0 {
                return None;
            }
            (10, 2)
        }
        4 => {
            if u32::from_ne_bytes(bytes.get(12..16)?.try_into().ok()?) != 0 {
                return None;
            }
            (12, 4)
        }
        8 => {
            if u64::from_ne_bytes(bytes.get(16..24)?.try_into().ok()?) != 0 {
                return None;
            }
            (16, 8)
        }
        _ => {
            let width = usize::from(pointer & 15);
            let pc = record.offset() + 8;
            let range = 8 + (word - pc % word) % word + width;
            let zero = match width {
                2 => u16::from_ne_bytes(bytes.get(range..range + 2)?.try_into().ok()?) == 0,
                4 => u32::from_ne_bytes(bytes.get(range..range + 4)?.try_into().ok()?) == 0,
                _ => u64::from_ne_bytes(bytes.get(range..range + 8)?.try_into().ok()?) == 0,
            };
            if !zero {
                return None;
            }
            (range, width)
        }
    };
    let start = (record.offset() + range) as u64;
    Some((start, start + width as u64))
}

fn additions<const GC: bool>(
    object: &ObjectFile<'_>,
    section: usize,
    old: Option<&SectionDels>,
    is_last: impl Fn() -> bool,
) -> Result<Vec<(u32, u32)>> {
    let bytes = object.section_bytes(section)?;
    let relas = object.relas_for(section)?;
    let word = if object.elf32 { 4 } else { 8 };
    // One CIE is usual: keep it on the stack and allocate a lookup only for
    // earlier CIEs that can still be referenced after another CIE appears.
    let mut last: Option<(usize, Cie)> = None;
    let mut earlier = FxHashMap::default();
    let mut ranges = Vec::new();
    let mut relocation_offsets = None;
    for entry in records(bytes, if object.big_endian { Endian::Big } else { Endian::Little }) {
        let entry = match entry {
            Ok(entry) => entry,
            Err(_) => return Ok(Vec::new()),
        };
        let record = match entry {
            Entry::Terminator { offset } => {
                // A zero-filled relocation field can look like a terminator
                // before relocation. Preserve opaque unwind data in partial links.
                if relas.iter().any(|row| row.rtype() != 0 && row.r_offset >= offset as u64) {
                    return Ok(Vec::new());
                }
                let end = if is_last() { offset + 4 } else { offset };
                if end < bytes.len() {
                    ranges.push((u32::try_from(end)?, u32::try_from(bytes.len() - end)?));
                }
                break;
            }
            Entry::Record(record) => record,
        };
        if record.is_cie() {
            let cie = Cie {
                range: (u32::try_from(record.offset())?, u32::try_from(record.total_len())?),
                pointer: pointer_format(record, word),
                survival: Survival::Unseen,
            };
            if let Some((offset, old)) = last.replace((record.offset(), cie)) {
                earlier.insert(offset, old);
            }
            continue;
        }
        // The cached CIE precedes this record. Compare its backward distance
        // directly; only older-CIE lookups need a checked absolute offset.
        let cie = match &mut last {
            Some((at, cie)) if record.id() == record.id_offset().wrapping_sub(*at) as u64 => Some(cie),
            _ => {
                let Some(offset) =
                    (record.id_offset() as u64).checked_sub(record.id()).and_then(|v| usize::try_from(v).ok())
                else {
                    continue;
                };
                earlier.get_mut(&offset)
            }
        };
        let Some(cie) = cie else { continue };
        let deleted = GC && old.is_some_and(|old| old.erased(record.offset() as u64));
        let empty = !deleted
            && cie.pointer.and_then(|pointer| zero_range(record, pointer, word)).is_some_and(|(start, end)| {
                let offsets = relocation_offsets.get_or_insert_with(|| {
                    let mut offsets =
                        relas.iter().filter(|row| row.rtype() != 0).map(|row| row.r_offset).collect::<Vec<_>>();
                    offsets.sort_unstable();
                    offsets
                });
                let next = offsets.partition_point(|&offset| offset < start);
                offsets.get(next).is_none_or(|&offset| offset >= end)
            });
        if deleted || empty {
            if cie.survival == Survival::Unseen {
                cie.survival = Survival::RemovedOnly;
            }
            if !deleted {
                ranges.push((u32::try_from(record.offset())?, u32::try_from(record.total_len())?));
            }
        } else {
            cie.survival = Survival::Live;
        }
    }
    for cie in earlier.into_values().chain(last.into_iter().map(|(_, cie)| cie)) {
        if cie.survival == Survival::RemovedOnly {
            ranges.push(cie.range);
        }
    }
    Ok(ranges)
}

/// `ordered` promises that inputs are placed in this order. Only then can the
/// last table keep its terminator, as GNU ld's does: crtend.o's ends the walk
/// of a program that registers its frames without an `.eh_frame_hdr`. One that
/// a script moves before other tables would hide them.
pub(super) fn deletions(
    par: &bald_par::Par,
    files: &[FileRef<'_>],
    discarded: &[Option<Vec<bool>>],
    ordered: bool,
    deletions: &mut Deletions,
) -> Result<()> {
    // Terminators are rare: look for the last table when one turns up.
    let last = bald_par::Lazy::new(|| {
        files.iter().enumerate().rev().filter(|_| ordered).find_map(|(file, object)| {
            let dead = discarded.get(file).and_then(Option::as_ref);
            object
                .eh_frame_sections()
                .filter(|&section| object.section_geometry(section).0 != 0 && dead.is_none_or(|mask| !mask[section]))
                .last()
                .map(|section| InputSectionId::from_usize_unchecked(file, section))
        })
    });
    let old = &*deletions;
    let edit = |file: usize, object: &FileRef<'_>| -> Result<Vec<(InputSectionId, SectionDels)>> {
        let mut edits = Vec::new();
        for section in object.eh_frame_sections() {
            let id = InputSectionId::from_usize_unchecked(file, section);
            let mut ranges = match old.section(id) {
                Some(old) => additions::<true>(object, section, Some(old), || *last == Some(id))?,
                None => additions::<false>(object, section, None, || *last == Some(id))?,
            };
            if ranges.is_empty() {
                continue;
            }
            ranges.extend_from_slice(old.ranges(id));
            ranges.sort_unstable();
            let mut kept = 0;
            for index in 0..ranges.len() {
                let (start, len) = ranges[index];
                if kept != 0 && u64::from(ranges[kept - 1].0) + u64::from(ranges[kept - 1].1) >= u64::from(start) {
                    let end = (u64::from(start) + u64::from(len))
                        .max(u64::from(ranges[kept - 1].0) + u64::from(ranges[kept - 1].1));
                    ranges[kept - 1].1 = u32::try_from(end - u64::from(ranges[kept - 1].0))?;
                } else {
                    ranges[kept] = (start, len);
                    kept += 1;
                }
            }
            ranges.truncate(kept);
            let ranges = SectionDels::try_with_rebase(ranges, Vec::new());
            edits.push((id, ranges.context("invalid .eh_frame deletion ranges")?));
        }
        Ok(edits)
    };
    let edits: Vec<_> =
        (par.iter(files).enumerate().with_max_len(8)).map(|(file, object)| edit(file, object)).collect();
    for edits in edits {
        for (section, edits) in edits? {
            deletions.insert(section, edits);
        }
    }
    Ok(())
}
