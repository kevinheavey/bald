use bald_binary_read::endian::{ByteOrder, Le};
use bald_binary_read::{read_u32_le, read_u64_le};
use bald_elf_types::{
    SHF_ALLOC, SHF_EXECINSTR, SHF_MERGE, SHF_TLS, SHF_WRITE, SHT_CREL, SHT_PROGBITS, SHT_REL, SHT_RELA,
};
use bald_elf64_view::Elf64View;
use bald_failure::Failure;
use bald_input_cache_types::SectionCopyRecord;
use bald_input_fingerprint::probe_hash;
use std::ops::Range;

pub struct Copy {
    pub source: Range<usize>,
    pub output: u64,
}
impl Copy {
    /// Apply one raw gap after the patcher has validated all source and destination ranges.
    #[inline]
    pub fn apply(&self, data: &[u8], image: &mut [u8]) -> Result<(), std::num::TryFromIntError> {
        let start = usize::try_from(self.output)?;
        image[start..start + self.source.len()].copy_from_slice(&data[self.source.clone()]);
        Ok(())
    }
}
pub struct Shape {
    pub hash: u64,
    pub copies: Vec<Copy>,
}

/// Commit every structural byte, including explicit RELA addends, while
/// masking the placed data. Window derivation is deferred until an edit.
/// A patch accepts only explicit-addend relocations that overwrite their entire field, so the
/// old raw contents of those fields never contribute to the linked output.
pub(crate) fn fingerprint(data: &[u8], jobs: &[SectionCopyRecord]) -> Option<u64> {
    let ranges = placed_data(data, jobs)?;
    Some(hash_ranges(data, &ranges))
}
fn hash_ranges(data: &[u8], ranges: &[(Range<usize>, &SectionCopyRecord)]) -> u64 {
    let mut masked = data.to_vec();
    for (range, _) in ranges {
        masked[range.clone()].fill(0);
    }
    probe_hash(&masked)
}
fn placed_data<'a>(data: &[u8], jobs: &'a [SectionCopyRecord]) -> Option<Vec<(Range<usize>, &'a SectionCopyRecord)>> {
    let view = Elf64View::parse(data).ok()?;
    if view.machine() != 62
        || data.get(16..18)? != [1, 0]
        || data.len() > 4 << 20
        || view.section_count() > 4096
        || jobs.len() > 256
    {
        return None;
    }
    let mut ranges: Vec<(Range<usize>, &SectionCopyRecord)> = Vec::new();
    for job in jobs {
        let section = view.section(job.section.index())?;
        let name = view.section_name(section)?;
        if section.section_type() != SHT_PROGBITS
            || section.flags() & (SHF_ALLOC | SHF_WRITE) != SHF_ALLOC | SHF_WRITE
            || section.flags() & (SHF_EXECINSTR | SHF_MERGE | SHF_TLS | bald_elf_types::SHF_COMPRESSED) != 0
            || !(name == b".data" || name.starts_with(b".data."))
        {
            continue;
        }
        let bytes = isolated_data(view, data, job.section.index())?;
        if section.size() != job.size || ranges.iter().any(|(r, _)| r.start < bytes.end && bytes.start < r.end) {
            return None;
        }
        ranges.push((bytes, job));
    }
    Some(ranges)
}

/// A whole field whose applied bytes can be preserved across a raw copy.
struct PreservedField(std::ops::Range<usize>);
impl PreservedField {
    fn checked(offset: u64, kind: u32, len: usize) -> Option<Self> {
        let start = usize::try_from(offset).ok()?;
        let width = match kind {
            1 | 24 => 8,
            2 | 10 | 11 => 4,
            _ => return None,
        };
        let end = start.checked_add(width)?;
        (end <= len).then_some(Self(start..end))
    }
}

/// Derive only on edits. Preserve all applied relocation windows and copy raw
/// gaps; changed relocation records or explicit addends cannot match the hash.
pub fn build(data: &[u8], jobs: &[SectionCopyRecord]) -> Option<Shape> {
    let ranges = placed_data(data, jobs)?;
    let hash = hash_ranges(data, &ranges);
    let view = Elf64View::parse(data).ok()?;
    let mut copies = Vec::new();
    for (bytes, job) in ranges {
        let mut windows = Vec::new();
        let mut preserve = |offset: u64, kind: u32| {
            if kind != 0 {
                windows.push(PreservedField::checked(offset, kind, bytes.len())?);
            }
            Some(())
        };
        for reloc in view.sections().filter(|s| s.info() as usize == job.section.index()) {
            match reloc.section_type() {
                SHT_REL => return None,
                SHT_RELA => {
                    let entries = data.get(reloc.file_range(data.len())?)?;
                    if entries.len() % 24 != 0 {
                        return None;
                    }
                    for entry in entries.as_chunks::<24>().0 {
                        preserve(read_u64_le(entry, 0)?, read_u32_le(entry, 8)?)?;
                    }
                }
                SHT_CREL => {
                    let entries = data.get(reloc.file_range(data.len())?)?;
                    let explicit = bald_elf_crel::CrelTable::parse(entries).ok()?.explicit()?;
                    for entry in explicit.decode().ok()? {
                        preserve(entry.r_offset, entry.rtype())?;
                    }
                }
                _ => {}
            }
        }
        windows.sort_unstable_by_key(|r| r.0.start);
        let mut at = 0;
        for w in windows.into_iter().map(|field| field.0).chain(std::iter::once(bytes.len()..bytes.len())) {
            if w.start > at {
                copies.push(Copy {
                    source: bytes.start.checked_add(at)?..bytes.start.checked_add(w.start)?,
                    output: job.output_offset.checked_add(at as u64)?,
                });
            }
            at = at.max(w.end);
        }
    }
    Some(Shape { hash, copies })
}

pub fn static_image(data: &[u8]) -> bool {
    let check = || -> Result<(), Failure> {
        let view = Elf64View::parse(data).map_err(|_| Failure::Malformed)?;
        if view.machine() != 62 || data.get(16..18).ok_or(Failure::Malformed)? != [2, 0] || view.section_count() > 4096
        {
            return Err(Failure::Malformed);
        }
        let at = usize::try_from(read_u64_le(data, 32).ok_or(Failure::Malformed)?).map_err(|_| Failure::DoesNotFit)?;
        let count = usize::from(Le::read::<u16>(data, 56).ok_or(Failure::Malformed)?);
        if !(1..=4096).contains(&count) || data.get(54..56).ok_or(Failure::Malformed)? != [56, 0] {
            return Err(Failure::Malformed);
        }
        for record in data
            .get(at..at.checked_add(count.checked_mul(56).ok_or(Failure::DoesNotFit)?).ok_or(Failure::DoesNotFit)?)
            .ok_or(Failure::Malformed)?
            .as_chunks::<56>()
            .0
        {
            if matches!(read_u32_le(record, 0).ok_or(Failure::Malformed)?, 2 | 3 | 7) {
                return Err(Failure::Malformed);
            }
        }
        if view.sections().any(|s| s.section_type() == 11) {
            return Err(Failure::Malformed);
        }
        Ok(())
    };
    check().is_ok()
}

/// A raw data section must not alias code, headers, tables, or another copied
/// section. Otherwise masking its bytes could hide a structural input change,
/// or patching it could overwrite output metadata written after section copies.
pub fn isolated_data(view: Elf64View<'_>, data: &[u8], index: usize) -> Option<Range<usize>> {
    let section = view.section(index)?;
    let name = view.section_name(section)?;
    if section.section_type() != SHT_PROGBITS
        || section.flags() & (SHF_ALLOC | SHF_WRITE) != SHF_ALLOC | SHF_WRITE
        || section.flags() & (SHF_EXECINSTR | SHF_MERGE | SHF_TLS | bald_elf_types::SHF_COMPRESSED) != 0
        || !(name == b".data" || name.starts_with(b".data."))
    {
        return None;
    }
    let range = section.file_range(data.len())?;
    if range.is_empty() {
        return None;
    }
    let overlaps = |r: &Range<usize>| !r.is_empty() && r.start < range.end && range.start < r.end;
    let table =
        view.section_table_offset()..view.section_table_offset().checked_add(view.section_table_bytes().len())?;
    if range.start < 64 || overlaps(&table) {
        return None;
    }
    let phoff = usize::try_from(read_u64_le(data, 32)?).ok()?;
    let phnum = usize::from(Le::read::<u16>(data, 56)?);
    let phsize = usize::from(Le::read::<u16>(data, 54)?);
    if overlaps(&(phoff..phoff.checked_add(phnum.checked_mul(phsize)?)?)) {
        return None;
    }
    for (other, header) in view.sections().enumerate() {
        if other != index
            && !matches!(header.section_type(), bald_elf_types::SHT_NOBITS | bald_elf_types::SHT_NULL)
            && overlaps(&header.file_range(data.len())?)
        {
            return None;
        }
    }
    Some(range)
}
