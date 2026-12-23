//! Partial links retain EH records only for code that survived collection.

use crate::record_span::last_record_span;
use anyhow::{Context, Result};
use bald_binary_read::endian::Endian;
use bald_eh_frame_read::{Entry, Format, records};
use bald_input_types::{FileId, FileRef, InputSectionId, SectionId};
use bald_layout_placement::{Deletions, SectionDels};
use bald_resolve_types::{Definition, Resolution};
use rayon::prelude::{IndexedParallelIterator, ParallelIterator};
use std::borrow::Cow;

pub fn deletions(
    par: &bald_par::Par,
    files: &[FileRef<'_>],
    resolution: &Resolution<'_>,
    discarded: &[Option<Vec<bool>>],
) -> Result<Deletions> {
    let mut result = Deletions::default();
    if !discarded.iter().flatten().any(|mask| mask.iter().any(|&dead| dead)) {
        return Ok(result);
    }
    let edits: Vec<Result<Vec<_>>> = (par.iter(files).enumerate().with_max_len(8))
        .map(|(file, object)| file_deletions(files, resolution, discarded, file, object))
        .collect();
    for edits in edits {
        for (section, edits) in edits? {
            result.insert(section, edits);
        }
    }
    Ok(result)
}

#[expect(clippy::wildcard_enum_match_arm)]
fn file_deletions(
    files: &[FileRef<'_>],
    resolution: &Resolution<'_>,
    discarded: &[Option<Vec<bool>>],
    file: usize,
    object: &FileRef<'_>,
) -> Result<Vec<(InputSectionId, SectionDels)>> {
    let mut result = Vec::new();
    for section in object.eh_frame_sections() {
        if discarded[file].as_ref().is_some_and(|mask| mask[section]) {
            continue;
        }
        let data = object.section_bytes(section)?;
        let rows: rustc_hash::FxHashMap<_, _> = object
            .relas_for(section)?
            .iter()
            .filter(|row| row.rtype() != 0)
            .map(|row| (row.r_offset, row.sym()))
            .collect();
        let records: Vec<_> = records(data, if object.big_endian { Endian::Big } else { Endian::Little })
            .collect::<std::result::Result<Vec<_>, _>>()?;
        let mut kept_cies = rustc_hash::FxHashSet::default();
        let mut dead = rustc_hash::FxHashSet::default();
        for entry in &records {
            let Entry::Record(record) = *entry else {
                continue;
            };
            if !record.is_fde() {
                continue;
            }
            let pc = record.end() - record.body().len();
            let target = rows.get(&(pc as u64)).and_then(|&symbol| {
                let symbol = symbol as usize;
                if object
                    .sym_real_section(symbol)
                    .is_some_and(|section| discarded[file].as_ref().is_some_and(|mask| mask[section.index()]))
                    || symbol < object.first_global
                {
                    object.sym_real_section(symbol).map(|section| (file, section.index()))
                } else {
                    let global = resolution.file_globals[file].get(symbol - object.first_global)?;
                    match resolution.globals[global.index()].def {
                        Definition::Section(reference) => files[reference.file.index()]
                            .sym_real_section(reference.sym.index())
                            .map(|section| (reference.file.index(), section.index())),
                        _ => None,
                    }
                }
            });
            if target.is_some_and(|(file, section)| discarded[file].as_ref().is_some_and(|mask| mask[section])) {
                dead.insert(record.offset());
            } else {
                kept_cies
                    .insert((record.id_offset() as u64).checked_sub(record.id()).context("invalid FDE CIE reference")?
                        as usize);
            }
        }
        let mut ranges = Vec::new();
        for entry in records {
            let Entry::Record(record) = entry else {
                continue;
            };
            if dead.contains(&record.offset()) || record.is_cie() && !kept_cies.contains(&record.offset()) {
                ranges.push((u32::try_from(record.offset())?, u32::try_from(record.total_len())?));
            }
        }
        if !ranges.is_empty() {
            result.push((
                InputSectionId::from_usize_unchecked(file, section),
                SectionDels::try_with_rebase(ranges, Vec::new()).context("invalid .eh_frame deletion ranges")?,
            ));
        }
    }
    Ok(result)
}

/// One file in the link's input order. The object and its deletion key
/// always come from the same position in that order.
///
/// ```compile_fail,E0061
/// use bald_input_types::{InputSectionId, SectionId};
/// use bald_layout_placement::Deletions;
/// use bald_output_rel_metadata::unwind::Input;
/// fn substitute(input: Input<'_>, section: SectionId, other: InputSectionId, deletions: &Deletions) {
///     let _ = input.bytes(section, other, deletions);
/// }
/// ```
#[derive(Clone, Copy)]
pub struct Input<'link> {
    file: FileId,
    object: FileRef<'link>,
}

/// Enumerate the same file table used to build the deletion plan.
#[inline]
pub fn inputs<'link>(files: &[FileRef<'link>]) -> impl Iterator<Item = Input<'link>> {
    files.iter().enumerate().map(|(index, &object)| Input { file: FileId::from_usize_unchecked(index), object })
}

impl<'link> Input<'link> {
    #[inline]
    pub fn file(self) -> FileId {
        self.file
    }

    #[inline]
    pub fn object(self) -> FileRef<'link> {
        self.object
    }

    #[inline]
    pub fn id(self, section: SectionId) -> InputSectionId {
        InputSectionId::new(self.file, section)
    }

    /// Borrow ordinary section bytes. When unwinding records are deleted,
    /// move surviving FDEs' backward CIE references along with their bytes.
    pub fn bytes(self, section: SectionId, deletions: &Deletions) -> Result<Cow<'link, [u8]>> {
        let object = self.object;
        let data = object.section_bytes(section.index())?;
        let id = self.id(section);
        let mut bytes = deletions.relaxed(id, data);
        if bytes.len() == data.len() {
            return Ok(bytes);
        }
        let section_deletions = deletions.section(id).context("missing EH section deletions")?;
        for entry in records(data, if object.big_endian { Endian::Big } else { Endian::Little }) {
            let Entry::Record(record) = entry? else {
                continue;
            };
            if !record.is_fde() || section_deletions.erased(record.offset() as u64) {
                continue;
            }
            let old_cie = (record.id_offset() as u64).checked_sub(record.id()).context("invalid FDE CIE reference")?;
            let at = section_deletions.remap((record.id_offset() as u64).into()).get();
            let distance = at - section_deletions.remap(old_cie.into()).get();
            let encoded = match record.format() {
                Format::Dwarf32 => {
                    let value = u32::try_from(distance)?;
                    if object.big_endian { value.to_be_bytes() } else { value.to_le_bytes() }.to_vec()
                }
                Format::Dwarf64 => {
                    if object.big_endian { distance.to_be_bytes() } else { distance.to_le_bytes() }.to_vec()
                }
            };
            bytes.to_mut()[at as usize..at as usize + encoded.len()].copy_from_slice(&encoded);
        }
        Ok(bytes)
    }
}

/// Whether a table's last bytes are a record, which can grow over padding. A
/// terminator there ends the whole program's table, and stays as it is; so
/// does a table that cannot be read.
pub fn ends_in_record(bytes: &[u8], big: bool) -> bool {
    last_record_span(bytes, big).is_ok_and(|last| last.is_some_and(|record| record.end() == bytes.len()))
}

/// Alignment between concatenated inputs must remain inside a valid record;
/// otherwise four zero padding bytes terminate the partial table early.
pub struct BridgeSpan<'a> {
    pub section: usize,
    pub start: u64,
    pub size: u64,
    pub align: u64,
    pub big: bool,
    pub data: Cow<'a, [u8]>,
}

/// Use contributions already decoded by the copy pass, including relaxed bytes.
/// With `gaps_only`, an input followed directly by the next is left as it is
/// (bytes after its last record included), so only padding is scanned for.
pub fn bridge(mut spans: Vec<BridgeSpan<'_>>, offsets: &[u64], output: &mut [u8], gaps_only: bool) -> Result<()> {
    spans.sort_by_key(|span| (span.section, span.start));
    for pair in spans.windows(2) {
        let span = &pair[0];
        let next_span = &pair[1];
        let (section, start, size) = (span.section, span.start, span.size);
        let next = next_span.start;
        if section != next_span.section
            || (gaps_only && start + size == next)
            || next
                != bald_arithmetic::checked_align_up_pow2(start + size, next_span.align)
                    .context("unwind input alignment overflow")?
        {
            continue;
        }
        let Some(record) = last_record_span(&span.data, span.big)? else {
            continue;
        };
        let (last, end, format, big) = (record.offset() as u64, record.end() as u64, record.format(), span.big);
        if start + end == next {
            continue;
        }
        let at = usize::try_from(offsets[section] + start + last)?;
        let padding = usize::try_from(offsets[section] + start + end)?..usize::try_from(offsets[section] + next)?;
        output.get_mut(padding).context("unwind alignment exceeds output")?.fill(0);
        let length = next
            - start
            - last
            - match format {
                Format::Dwarf32 => 4,
                Format::Dwarf64 => 12,
            };
        match format {
            Format::Dwarf32 => {
                let value = u32::try_from(length)?;
                output[at..at + 4].copy_from_slice(&if big { value.to_be_bytes() } else { value.to_le_bytes() });
            }
            Format::Dwarf64 => {
                output[at + 4..at + 12].copy_from_slice(&if big { length.to_be_bytes() } else { length.to_le_bytes() })
            }
        }
    }
    Ok(())
}
