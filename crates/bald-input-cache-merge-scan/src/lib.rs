//! The merge-scan blob a cache record keeps of an input's mergeable sections.
use bald_failure::Failure;
use bald_input_cache_format::MergeScanSec;

pub mod records;

/// Set in a merge-scan blob's width tag when its fragment records carry their
/// second hash.
pub const MERGE_SCAN_HASHED2: u32 = 1 << 31;

/// Store the bytes and return where they end.
fn write(buf: &mut [u8], offset: usize, bytes: &[u8]) -> Option<usize> {
    let end = offset.checked_add(bytes.len())?;
    buf.get_mut(offset..end)?.copy_from_slice(bytes);
    Some(end)
}

/// Where a section ends that starts at `offset`. Every section has an offset
/// table of one length, from zero to the number of its fragments.
fn section_end(offset: usize, section: &MergeScanSec<'_>, offsets_len: usize) -> Option<usize> {
    let count = u32::try_from(section.frags.len()).ok()?;
    u32::try_from(section.long.len()).ok()?;
    let (offsets, tail) = section.offsets.as_chunks::<4>();
    if section.offsets.len() != offsets_len
        || !tail.is_empty()
        || section.order.len() != section.frags.len()
        || offsets.first().copied() != Some([0; 4])
        || offsets.last().copied() != Some(count.to_ne_bytes())
    {
        return None;
    }
    let offset = offset.checked_add(12)?.checked_add(offsets_len)?;
    let offset = offset.checked_add(section.long.as_flattened().len())?;
    let offset = offset.checked_add(section.order.as_flattened().len())?;
    let offset = offset.checked_add(section.frags.as_flattened().len())?;
    offset.checked_next_multiple_of(4)
}

/// The length of the whole blob.
fn sections_end(sections: &[MergeScanSec<'_>], offsets_len: usize) -> Option<usize> {
    let mut end = 8usize;
    for section in sections {
        end = section_end(end, section, offsets_len)?;
    }
    Some(end)
}

/// Store one section and return the aligned offset after it.
fn write_section(buf: &mut [u8], offset: usize, section: &MergeScanSec<'_>) -> Option<usize> {
    write(buf, offset, &section.shndx.get().to_le_bytes())?;
    write(buf, offset.checked_add(4)?, &(section.frags.len() as u32).to_le_bytes())?;
    let offset = write(buf, offset.checked_add(8)?, &(section.long.len() as u32).to_le_bytes())?;
    let offset = write(buf, offset, section.offsets)?;
    let offset = write(buf, offset, section.long.as_flattened())?;
    let offset = write(buf, offset, section.order.as_flattened())?;
    write(buf, offset, section.frags.as_flattened())?.checked_next_multiple_of(4)
}

/// Merge-scan blob: `u32 nsecs, u32 offsets_bytes`, then per section `u32 shndx,
/// u32 nfrags, u32 nlong`, the offsets, long, order and frags bytes, and
/// pad-to-4. The offsets and long tables hold u32 values, so they start
/// 4-aligned; the packed frags need no alignment. The width tag lets one binary safely select either monomorphized
/// shard count after an input-set change; mismatched records are ignored.
#[derive(Clone, Copy)]
pub struct MergeScanEncodePlan<'records, 'link> {
    sections: &'records [MergeScanSec<'link>],
    section_count: u32,
    offsets_bytes: u32,
    encoded_len: usize,
}

impl<'records, 'link> MergeScanEncodePlan<'records, 'link> {
    pub fn new(sections: &'records [MergeScanSec<'link>]) -> Option<Self> {
        if sections.is_empty() {
            return Some(Self { sections, section_count: 0, offsets_bytes: 0, encoded_len: 0 });
        }
        let section_count = u32::try_from(sections.len()).ok()?;
        let offsets_len = sections.first()?.offsets.len();
        let offsets_bytes = u32::try_from(offsets_len).ok()?;
        if offsets_bytes & MERGE_SCAN_HASHED2 != 0 {
            return None;
        }
        let encoded_len = sections_end(sections, offsets_len)?;
        Some(Self { sections, section_count, offsets_bytes, encoded_len })
    }

    pub fn encoded_len(self) -> usize {
        self.encoded_len
    }

    /// The offset table's width. The top bit says every fragment record
    /// carries its second hash.
    fn width_tag(self) -> u32 {
        let hashed2 = self.sections.iter().all(|section| section.hashed2);
        if hashed2 { self.offsets_bytes | MERGE_SCAN_HASHED2 } else { self.offsets_bytes }
    }

    pub fn encode_into(self, buf: &mut [u8]) -> Result<(), Failure> {
        if buf.len() != self.encoded_len {
            return Err(Failure::DoesNotFit);
        }
        if self.sections.is_empty() {
            return Ok(());
        }
        write(buf, 0, &self.section_count.to_le_bytes()).ok_or(Failure::DoesNotFit)?;
        write(buf, 4, &self.width_tag().to_le_bytes()).ok_or(Failure::DoesNotFit)?;
        let mut offset = 8usize;
        for section in self.sections {
            offset = write_section(buf, offset, section).ok_or(Failure::DoesNotFit)?;
        }
        (offset == self.encoded_len).then_some(()).ok_or(Failure::DoesNotFit)
    }
}

#[cfg(test)]
mod tests;
