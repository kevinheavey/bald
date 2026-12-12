//! Bounded borrowed geometry for refreshing byte-identical inputs' patch blobs.
use super::CHECK_BITS;
use bald_binary_read::read_u32_le;
use bald_input_cache_types::patch_header::{
    PATCH_BLOB_HEADER_LEN, PATCH_MODE_OFFSET, PATCH_OPAQUE, PatchArch, PatchBlobHeader,
};

pub struct Ordinary<'a> {
    pub slots_offset: usize,
    pub jobs_offset: usize,
    pub slots: &'a [[u8; 8]],
    pub jobs: &'a [[u8; 16]],
    flags: &'a [u8],
    sizes: &'a [u8],
}
impl<'a> Ordinary<'a> {
    pub fn decode(bytes: &'a [u8]) -> Option<Self> {
        let h = PatchBlobHeader::decode(bytes)?;
        let (bytes, _) = super::split_payload(bytes, h.section_count)?;
        if h.arch != PatchArch::X86_64
            || h.incremental
            || h.has_dynsym
            || h.eh_shndx.is_some()
            || h.fde_count != 0
            || h.dynsym_slot_count != 0
            || h.symbol_size_count != 0
            || h.section_count > 64
            || h.job_count > 64
            || h.symtab_slot_count > 64
        {
            return None;
        }
        let flags = bytes.get(PATCH_BLOB_HEADER_LEN..PATCH_BLOB_HEADER_LEN + h.section_count)?;
        if flags.iter().any(|f| f & !63 != 0 || !matches!(f & CHECK_BITS, 0 | 8 | 16 | 32)) {
            return None;
        }
        let sized = flags.iter().filter(|&&f| matches!(f & CHECK_BITS, 0 | 8)).count();
        let hashed = flags.iter().filter(|&&f| f & CHECK_BITS == 0).count();
        let windows = flags.iter().filter(|&&f| f & 4 != 0).count();
        let mut at = (PATCH_BLOB_HEADER_LEN + h.section_count).checked_next_multiple_of(8)?;
        let sizes = bytes.get(at..at.checked_add(sized * 4)?)?;
        at = at.checked_add(sized * 4)?.checked_next_multiple_of(8)?;
        at = at.checked_add((hashed + windows) * 8)?;
        let slots_offset = at;
        let slots = rows::<8>(bytes, &mut at, h.symtab_slot_count)?;
        let jobs_offset = at;
        let jobs = rows::<16>(bytes, &mut at, h.job_count)?;
        (at == bytes.len()).then_some(Self { slots_offset, jobs_offset, slots, jobs, flags, sizes })
    }
    pub fn section_size(&self, section: u32) -> Option<u32> {
        let i = section as usize;
        if !matches!(*self.flags.get(i)? & CHECK_BITS, 0 | 8) {
            return None;
        }
        let slot = self.flags[..i].iter().filter(|&&f| matches!(f & CHECK_BITS, 0 | 8)).count();
        read_u32_le(self.sizes, slot * 4)
    }
}
fn rows<'a, const N: usize>(bytes: &'a [u8], at: &mut usize, count: usize) -> Option<&'a [[u8; N]]> {
    let end = at.checked_add(count.checked_mul(N)?)?;
    let data = bytes.get(*at..end)?.as_chunks::<N>().0;
    *at = end;
    Some(data)
}

/// Where a link placed an object: what of a patch blob is the link's
/// rather than the object's.
pub struct Placement<'a> {
    pub jobs: &'a [bald_input_cache_types::SectionCopyRecord],
    pub symtab_slots: &'a [bald_input_cache_types::SymbolSlot<bald_input_types::SymbolTableId>],
    pub dynsym_slots: &'a [bald_input_cache_types::SymbolSlot<bald_input_types::DynamicSymbolId>],
    pub fde_slots: &'a [bald_input_cache_types::FdeOutputSlot],
    pub has_dynsym: bool,
    pub symtab_off: u64,
    pub dynsym_off: u64,
}

/// Write into `blob`, as long as `old`, the `--incremental` patch blob of
/// an object whose bytes are those `old` was made of, as another link
/// placed it: what `PatchBlobPlan` encodes for `placement`. Everything
/// else is the object's: its section, window and symbol tables, relocation
/// snapshots and window proofs. None unless the placement has `old`'s
/// shape: as many jobs, of the same sections and sizes in the same order,
/// as many symbol slots, the same `.dynsym` presence; and none for a blob
/// whose fingerprint a link's layout chose (opaque sections, `.text`
/// slots) or that holds relaxation deletions.
pub fn write_placement(old: &[u8], placement: &Placement<'_>, blob: &mut [u8]) -> Option<()> {
    let shape = Shape::of(old, placement)?;
    if blob.len() != old.len() {
        return None;
    }
    blob.copy_from_slice(old);
    let mut header = shape.header;
    header.out_symtab_off = placement.symtab_off;
    header.out_dynsym_off = placement.dynsym_off;
    blob[..PATCH_BLOB_HEADER_LEN].copy_from_slice(&header.encode());
    blob[PATCH_MODE_OFFSET] = old[PATCH_MODE_OFFSET];
    let mut put = |at: usize, bytes: &[u8]| blob[at..at + bytes.len()].copy_from_slice(bytes);
    for (i, slot) in placement.symtab_slots.iter().enumerate() {
        put(shape.symtab_slots + i * 8, &slot.input.get().to_le_bytes());
        put(shape.symtab_slots + i * 8 + 4, &slot.output.get().to_le_bytes());
    }
    for (i, slot) in placement.dynsym_slots.iter().enumerate() {
        put(shape.dynsym_slots + i * 8, &slot.input.get().to_le_bytes());
        put(shape.dynsym_slots + i * 8 + 4, &slot.output.get().to_le_bytes());
    }
    for i in 0..header.fde_count {
        let row = shape.fdes + i * 16;
        let input = read_u32_le(old, row)?;
        let slot = placement.fde_slots.iter().find(|slot| slot.input_offset == input);
        put(row + 8, &slot.map_or(u64::MAX, |slot| slot.output_offset).to_le_bytes());
    }
    // Whether a job's section was dropped is the placement's too.
    for job in placement.jobs {
        *blob.get_mut(PATCH_BLOB_HEADER_LEN + job.section.index())? &= !128;
    }
    for (i, job) in placement.jobs.iter().enumerate() {
        let row = shape.jobs + i * 16;
        blob[row + 8..row + 16].copy_from_slice(&job.output_offset.to_le_bytes());
        if job.output_offset == u64::MAX {
            *blob.get_mut(PATCH_BLOB_HEADER_LEN + job.section.index())? |= 128;
        }
    }
    Some(())
}

/// Whether [`write_placement`] writes a blob of `old` for `placement`.
pub fn fits_placement(old: &[u8], placement: &Placement<'_>) -> bool {
    Shape::of(old, placement).is_some()
}

/// Where an incremental blob's placement tables are, once its shape is
/// found to be a placement's.
struct Shape {
    header: PatchBlobHeader,
    symtab_slots: usize,
    dynsym_slots: usize,
    fdes: usize,
    jobs: usize,
}

impl Shape {
    fn of(old: &[u8], placement: &Placement<'_>) -> Option<Self> {
        let header = PatchBlobHeader::decode(old)?;
        let mode = *old.get(PATCH_MODE_OFFSET)?;
        if !header.incremental
            || mode & PATCH_OPAQUE != 0
            || header.arch == PatchArch::Riscv64
            || header.has_dynsym != placement.has_dynsym
            || header.job_count != placement.jobs.len()
            || header.symtab_slot_count != placement.symtab_slots.len()
            || header.dynsym_slot_count != placement.dynsym_slots.len()
        {
            return None;
        }
        let sections = header.section_count;
        let (payload, _) = super::split_payload(old, sections)?;
        let flags = payload.get(PATCH_BLOB_HEADER_LEN..PATCH_BLOB_HEADER_LEN.checked_add(sections)?)?;
        // A section padded for a `.text` slot: the link that wrote it had them.
        if flags.iter().any(|flag| flag & 2 != 0) {
            return None;
        }
        let count = |stores: fn(u8) -> bool| flags.iter().filter(|&&flag| stores(flag)).count();
        let sized = count(|flag| matches!(flag & CHECK_BITS, 0 | 8));
        let hashed = count(|flag| flag & CHECK_BITS == 0);
        let windows = count(|flag| flag & 4 != 0);
        let snapshot_table = sections.checked_mul(4)?.checked_next_multiple_of(8)?;
        let mut at = PATCH_BLOB_HEADER_LEN.checked_add(sections.checked_next_multiple_of(8)?)?;
        at = at.checked_add(sized.checked_mul(4)?.checked_next_multiple_of(8)?)?;
        at = at.checked_add(hashed.checked_add(windows)?.checked_mul(8)?)?;
        let lengths = at.checked_add(snapshot_table)?;
        at = at.checked_add(snapshot_table.checked_mul(2)?)?;
        at = at.checked_add(header.symbol_size_count.checked_mul(4)?.checked_next_multiple_of(8)?)?;
        let symtab_slots = at;
        let dynsym_slots = symtab_slots.checked_add(placement.symtab_slots.len().checked_mul(8)?)?;
        let fdes = dynsym_slots.checked_add(placement.dynsym_slots.len().checked_mul(8)?)?;
        let jobs = fdes.checked_add(header.fde_count.checked_mul(16)?)?;
        let end = jobs.checked_add(placement.jobs.len().checked_mul(16)?)?;
        // The relocation snapshots follow the tables: the blob is exactly
        // as long as they say, or it is not one an encoder wrote.
        let mut snapshots = 0usize;
        for i in 0..sections {
            let len = read_u32_le(payload, lengths.checked_add(i * 4)?)? as usize;
            snapshots = snapshots.checked_add(len.checked_next_multiple_of(8)?)?;
        }
        if end.checked_next_multiple_of(8)?.checked_add(snapshots)? != payload.len() {
            return None;
        }
        // The same jobs, of the same sections and sizes: a section's flags
        // say whether its job is shorter than its body, which the blob
        // stores only for some sections.
        for (i, job) in placement.jobs.iter().enumerate() {
            let row = jobs + i * 16;
            if read_u32_le(payload, row)? != job.section.get() || u64::from(read_u32_le(payload, row + 4)?) != job.size
            {
                return None;
            }
        }
        Some(Self { header, symtab_slots, dynsym_slots, fdes, jobs })
    }
}
