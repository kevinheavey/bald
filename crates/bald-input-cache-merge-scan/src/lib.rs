//! The merge-scan blob a cache record keeps of an input's mergeable sections.
use bald_input_cache_format::MergeScanSec;

/// Set in a merge-scan blob's width tag when its fragment records carry their
/// second hash.
pub const MERGE_SCAN_HASHED2: u32 = 1 << 31;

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
        let mut encoded_len = 8usize;
        for section in sections {
            let count = u32::try_from(section.frags.len()).ok()?;
            u32::try_from(section.long.len()).ok()?;
            let (offsets, tail) = section.offsets.as_chunks::<4>();
            if section.offsets.len() != offsets_len
                || !tail.is_empty()
                || section.order.len() != section.frags.len()
                || offsets.first() != Some(&[0; 4])
                || offsets.last() != Some(&count.to_ne_bytes())
            {
                return None;
            }
            encoded_len = encoded_len.checked_add(12)?.checked_add(offsets_len)?;
            encoded_len = encoded_len.checked_add(section.long.as_flattened().len())?;
            encoded_len = encoded_len.checked_add(section.order.as_flattened().len())?;
            encoded_len = encoded_len.checked_add(section.frags.as_flattened().len())?;
            encoded_len = encoded_len.checked_next_multiple_of(4)?;
        }
        Some(Self { sections, section_count, offsets_bytes, encoded_len })
    }

    pub fn encoded_len(self) -> usize {
        self.encoded_len
    }

    pub fn encode_into(self, buf: &mut [u8]) -> Option<()> {
        if buf.len() != self.encoded_len {
            return None;
        }
        if self.sections.is_empty() {
            return Some(());
        }
        // Returns where the bytes end.
        let write = |buf: &mut [u8], offset: usize, bytes: &[u8]| -> Option<usize> {
            let end = offset.checked_add(bytes.len())?;
            buf.get_mut(offset..end)?.copy_from_slice(bytes);
            Some(end)
        };
        write(buf, 0, &self.section_count.to_le_bytes())?;
        // The width tag's top bit says every fragment record carries its
        // second hash.
        let hashed2 = self.sections.iter().all(|section| section.hashed2);
        let width = self.offsets_bytes | if hashed2 { MERGE_SCAN_HASHED2 } else { 0 };
        write(buf, 4, &width.to_le_bytes())?;
        let mut offset = 8usize;
        for section in self.sections {
            write(buf, offset, &section.shndx.get().to_le_bytes())?;
            write(buf, offset.checked_add(4)?, &(section.frags.len() as u32).to_le_bytes())?;
            offset = write(buf, offset.checked_add(8)?, &(section.long.len() as u32).to_le_bytes())?;
            offset = write(buf, offset, section.offsets)?;
            offset = write(buf, offset, section.long.as_flattened())?;
            offset = write(buf, offset, section.order.as_flattened())?;
            offset = write(buf, offset, section.frags.as_flattened())?;
            offset = offset.checked_next_multiple_of(4)?;
        }
        (offset == self.encoded_len).then_some(())
    }
}

#[cfg(test)]
mod tests;

#[cfg(all(kani, test))]
mod proofs;

// Expose the real input row to the decoder’s round-trip proof.
#[cfg(kani)]
pub type ProofSection<'a> = MergeScanSec<'a>;
