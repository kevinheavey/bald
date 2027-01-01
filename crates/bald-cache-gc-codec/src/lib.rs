use bald_binary_read::read_u32_le as rd_u32;
use bald_failure::Failure;

// Revision seven treats dotted frame names as unwind tables, still correct
// for GNU. Never replay that graph under LLD, or the converse.
fn revision(lld: bool) -> u32 {
    if lld { 8 } else { 7 }
}

/// Whether the words after the header may be read in place.
fn aligned(blob: &[u8]) -> bool {
    (blob.as_ptr() as usize).is_multiple_of(8)
}

/// Where `count` items of `width` bytes from `off` on end.
fn after(off: usize, count: usize, width: usize) -> Option<usize> {
    off.checked_add(count.checked_mul(width)?)
}

/// The next `count` items of `width` bytes, if the blob has them.
fn table<'a>(blob: &'a [u8], off: &mut usize, count: usize, width: usize) -> Option<&'a [u8]> {
    let end = after(*off, count, width)?;
    let table = blob.get(*off..end)?;
    *off = end;
    Some(table)
}

fn put(buf: &mut [u8], off: &mut usize, bytes: &[u8]) -> Result<(), Failure> {
    let end = off.checked_add(bytes.len()).ok_or(Failure::DoesNotFit)?;
    buf.get_mut(*off..end).ok_or(Failure::DoesNotFit)?.copy_from_slice(bytes);
    *off = end;
    Ok(())
}

/// The gc precompute's per-file tables, determined by the ELF mode and input
/// file (edges are fi-free, FDEs a flat u32 stream). Cached as one blob
/// per entry; served back as slices into the cache mmap.
#[derive(Clone, Copy)]
pub struct GcPreParts<'link> {
    pub lld: bool,
    pub edges: &'link [u32],
    pub offsets: &'link [u32],
    pub referenced: &'link [u64],
    pub rank: &'link [u32],
    pub pinned: &'link [u32],
    pub fdes: &'link [u32],
    pub personalities: &'link [u32],
}

impl<'link> GcPreParts<'link> {
    /// Blob layout: 24B header (nsec, nedges, nrefw, npinned, nfdew, version —
    /// all u32) then referenced u64*, edges u32*, offsets u32[nsec+1],
    /// rank u32[nrefw+1], pinned u32*, fdes u32*, personality symbol indices u32*. The u64 array comes
    /// first so an 8-aligned blob keeps it aligned.
    pub fn decode(blob: &'link [u8], want_nsec: usize, want_nrefw: usize) -> Option<Self> {
        Self::decode_for(blob, want_nsec, want_nrefw, false)
    }

    pub fn decode_for(blob: &'link [u8], want_nsec: usize, want_nrefw: usize, lld: bool) -> Option<Self> {
        if blob.len() < 24 || rd_u32(blob, 20)? != revision(lld) || !aligned(blob) {
            return None;
        }
        let nsec = rd_u32(blob, 0)? as usize;
        let nedges = rd_u32(blob, 4)? as usize;
        let nrefw = rd_u32(blob, 8)? as usize;
        let npinned = rd_u32(blob, 12)? as usize;
        let nfdew = rd_u32(blob, 16)? as usize;
        if nsec != want_nsec || nrefw != want_nrefw {
            return None;
        }
        let mut off = 24usize;
        let referenced = table(blob, &mut off, nrefw, 8)?;
        let edges = table(blob, &mut off, nedges, 4)?;
        let offsets = table(blob, &mut off, nsec.checked_add(1)?, 4)?;
        let rank = table(blob, &mut off, nrefw.checked_add(1)?, 4)?;
        let pinned = table(blob, &mut off, npinned, 4)?;
        let fdes = table(blob, &mut off, nfdew, 4)?;
        let personalities = blob.get(off..)?;
        if !personalities.len().is_multiple_of(4) {
            return None;
        }
        Some(GcPreParts {
            lld,
            edges: bytemuck::cast_slice(edges),
            referenced: bytemuck::cast_slice(referenced),
            offsets: bytemuck::cast_slice(offsets),
            rank: bytemuck::cast_slice(rank),
            pinned: bytemuck::cast_slice(pinned),
            fdes: bytemuck::cast_slice(fdes),
            personalities: bytemuck::cast_slice(personalities),
        })
    }

    pub fn encode_plan(self) -> Option<GcPreEncodePlan<'link>> {
        let section_count = u32::try_from(self.offsets.len().checked_sub(1)?).ok()?;
        let edge_count = u32::try_from(self.edges.len()).ok()?;
        let referenced_count = u32::try_from(self.referenced.len()).ok()?;
        let pinned_count = u32::try_from(self.pinned.len()).ok()?;
        let fde_word_count = u32::try_from(self.fdes.len()).ok()?;
        if self.rank.len() != self.referenced.len().checked_add(1)? {
            return None;
        }
        let end = after(24, self.referenced.len(), 8)?;
        let end = after(end, self.edges.len(), 4)?;
        let end = after(end, self.offsets.len(), 4)?;
        let end = after(end, self.rank.len(), 4)?;
        let end = after(end, self.pinned.len(), 4)?;
        let end = after(end, self.fdes.len(), 4)?;
        let encoded_len = after(end, self.personalities.len(), 4)?;
        Some(GcPreEncodePlan {
            parts: self,
            section_count,
            edge_count,
            referenced_count,
            pinned_count,
            fde_word_count,
            encoded_len,
        })
    }
}

/// A validated GC-precompute wire plan. Counts and total size are checked
/// together once; the writer consumes that same proof instead of repeating
/// unchecked casts and assuming a separately calculated buffer length.
#[derive(Clone, Copy)]
pub struct GcPreEncodePlan<'link> {
    parts: GcPreParts<'link>,
    section_count: u32,
    edge_count: u32,
    referenced_count: u32,
    pinned_count: u32,
    fde_word_count: u32,
    encoded_len: usize,
}

impl GcPreEncodePlan<'_> {
    pub fn encoded_len(self) -> usize {
        self.encoded_len
    }

    pub fn encode_into(self, buf: &mut [u8]) -> Result<(), Failure> {
        if buf.len() != self.encoded_len {
            return Err(Failure::DoesNotFit);
        }
        buf.get_mut(0..4).ok_or(Failure::DoesNotFit)?.copy_from_slice(&self.section_count.to_le_bytes());
        buf.get_mut(4..8).ok_or(Failure::DoesNotFit)?.copy_from_slice(&self.edge_count.to_le_bytes());
        buf.get_mut(8..12).ok_or(Failure::DoesNotFit)?.copy_from_slice(&self.referenced_count.to_le_bytes());
        buf.get_mut(12..16).ok_or(Failure::DoesNotFit)?.copy_from_slice(&self.pinned_count.to_le_bytes());
        buf.get_mut(16..20).ok_or(Failure::DoesNotFit)?.copy_from_slice(&self.fde_word_count.to_le_bytes());
        buf.get_mut(20..24).ok_or(Failure::DoesNotFit)?.copy_from_slice(&revision(self.parts.lld).to_le_bytes());
        let mut off = 24usize;
        put(buf, &mut off, bytemuck::cast_slice(self.parts.referenced))?;
        put(buf, &mut off, bytemuck::cast_slice(self.parts.edges))?;
        put(buf, &mut off, bytemuck::cast_slice(self.parts.offsets))?;
        put(buf, &mut off, bytemuck::cast_slice(self.parts.rank))?;
        put(buf, &mut off, bytemuck::cast_slice(self.parts.pinned))?;
        put(buf, &mut off, bytemuck::cast_slice(self.parts.fdes))?;
        put(buf, &mut off, bytemuck::cast_slice(self.parts.personalities))?;
        (off == self.encoded_len).then_some(()).ok_or(Failure::DoesNotFit)
    }
}
