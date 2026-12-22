pub mod fields;
pub mod geometry;
use bald_binary_read::{Cursor, FixedRecordIter, FixedRecordTable};
use bald_elf_types::Arch;
use bald_input_cache_types::patch_header::{
    PATCH_BLOB_HEADER_LEN, PATCH_MODE_OFFSET, PATCH_OPAQUE, PATCH_WINDOW_PROOFS, PatchArch, PatchBlobHeader,
    PatchSymtab,
};
use bald_input_cache_types::{FdeOutputSlot, SectionCopyRecord, SectionDeletion, SymbolSlot};
use bald_input_fingerprint::{Fingerprint, SectionCheck};
use bald_input_types::{DynamicSymbolId, SectionId, SymbolId, SymbolTableId};
use bald_input_window_proof::WindowProofs;
use rustc_hash::FxHashMap;
use std::num::NonZeroU32;

/// Match the first output slot for each input FDE. Slots follow output
/// order, which can differ from the input order after layout.
fn write_fdes(
    count: usize,
    slots: &[FdeOutputSlot],
    input: impl Fn(usize) -> Option<u32>,
    mut write: impl FnMut(usize, u64) -> Option<()>,
) -> Option<()> {
    if count <= 8 || slots.len() <= 8 || !slots.is_sorted_by_key(|s| s.input_offset) {
        for i in 0..count {
            let at = input(i)?;
            let slot = slots.iter().find(|s| s.input_offset == at);
            write(i, slot.map_or(u64::MAX, |s| s.output_offset.get()))?;
        }
        return Some(());
    }
    let mut remaining = slots;
    let mut last = 0;
    for i in 0..count {
        let at = input(i)?;
        if at < last {
            remaining = slots;
        }
        last = at;
        // Keep an equal slot for repeated queries. A missing slot denotes
        // a discarded function, even if later functions survived.
        while remaining.first().is_some_and(|s| s.input_offset < at) {
            remaining = &remaining[1..];
        }
        let slot = remaining.first().filter(|s| s.input_offset == at);
        write(i, slot.map_or(u64::MAX, |s| s.output_offset.get()))?;
    }
    Some(())
}

#[derive(Clone, Copy)]
pub struct PatchBlobInputs<'a> {
    pub fingerprint: &'a Fingerprint,
    pub jobs: &'a [SectionCopyRecord],
    /// Relaxation deletions in the jobs' sections, sorted per section.
    pub deletions: &'a [SectionDeletion],
    pub symtab_slots: &'a [SymbolSlot<SymbolTableId>],
    pub dynsym_slots: &'a [SymbolSlot<DynamicSymbolId>],
    pub fde_slots: &'a [FdeOutputSlot],
    pub incremental: bool,
    pub data: &'a [u8],
    pub has_dynsym: bool,
    pub symtab_off: u64,
    pub dynsym_off: u64,
    /// The link took some of the object's sections as opaque.
    pub opaque: bool,
}

#[derive(Clone, Copy)]
struct PatchBlobLayout {
    flags: usize,
    sizes: usize,
    section_hashes: usize,
    window_hashes: usize,
    relocation_offsets: usize,
    relocation_lengths: usize,
    symbol_sizes: usize,
    symtab_slots: usize,
    dynsym_slots: usize,
    fdes: usize,
    jobs: usize,
    deletions: usize,
    snapshots: usize,
    proofs: usize,
    encoded_len: usize,
}

/// A patch-blob writer coupled to the exact validated wire layout it sized.
#[derive(Clone, Copy)]
pub struct PatchBlobPlan<'a> {
    input: PatchBlobInputs<'a>,
    header: PatchBlobHeader,
    layout: PatchBlobLayout,
}

impl<'a> PatchBlobPlan<'a> {
    pub fn new(input: PatchBlobInputs<'a>) -> Option<Self> {
        let PatchBlobInputs {
            fingerprint: fp,
            jobs,
            deletions,
            symtab_slots,
            dynsym_slots,
            incremental,
            data,
            has_dynsym,
            symtab_off,
            dynsym_off,
            ..
        } = input;
        let nsec = fp.secs.len();
        if !fp.window_proofs.is_empty() {
            let (prefix, _) = WindowProofs::split(&fp.window_proofs, nsec)?;
            if !prefix.is_empty() {
                return None;
            }
        }
        let nsyms = if incremental { fp.sym_sizes.len() } else { 0 };
        let eh = fp.eh.as_ref().filter(|_| incremental);
        let nfdes = eh.map_or(0, |value| value.fdes.len());
        for count in [nsec, nsyms, symtab_slots.len(), dynsym_slots.len(), nfdes, jobs.len()] {
            u32::try_from(count).ok()?;
        }
        // Only riscv64 blobs carry deletions; elsewhere a section that lost
        // bytes keeps its smaller job size, which no patch accepts.
        let deletions = if fp.arch == Arch::Riscv64 { deletions } else { &[] };
        // No patch blob for other targets, so they always relink in full.
        // 32-bit ARM depends on that: its erratum stubs (the Cortex-A8 fix
        // is on by default for ARMv7-A) and CMSE veneers follow the code,
        // which a patch would rewrite without them.
        let arch = PatchArch::for_arch(fp.arch)?;
        let symtab_idx = PatchSymtab::for_section(fp.symtab_idx)?;
        if u32::try_from(deletions.len()).is_err() || jobs.iter().any(|job| u32::try_from(job.size).is_err()) {
            return None;
        }

        // Count every sparse table while validating the sections that supply it.
        let (mut sized, mut hashed, mut relocated) = (0usize, 0usize, 0usize);
        let mut snapshot_len = 0usize;
        for section in &fp.secs {
            u32::try_from(section.body.len).ok()?;
            sized += usize::from(stores_size(section.check));
            hashed += usize::from(section.check == SectionCheck::Hashed);
            relocated += usize::from(section.relocated);
            if incremental
                && snapshotted(section)
                && let Some(rela) = &section.rela
            {
                let len = rela.bytes(data)?.len();
                u32::try_from(len).ok()?;
                snapshot_len = snapshot_len.checked_add(len.checked_next_multiple_of(8)?)?;
            }
        }

        fn take(cursor: &mut usize, len: usize) -> Option<usize> {
            let start = *cursor;
            *cursor = start.checked_add(len)?;
            Some(start)
        }
        let mut cursor = PATCH_BLOB_HEADER_LEN;
        let flags = take(&mut cursor, nsec.checked_next_multiple_of(8)?)?;
        let u32_sections = nsec.checked_mul(4)?.checked_next_multiple_of(8)?;
        let sizes = take(&mut cursor, sized.checked_mul(4)?.checked_next_multiple_of(8)?)?;
        let section_hashes = take(&mut cursor, hashed.checked_mul(8)?)?;
        let window_hashes = take(&mut cursor, relocated.checked_mul(8)?)?;
        // Snapshot locations exist only under --incremental; without it they
        // were all zero, an eighth of a big link's cache.
        let snapshot_table = if incremental { u32_sections } else { 0 };
        let relocation_offsets = take(&mut cursor, snapshot_table)?;
        let relocation_lengths = take(&mut cursor, snapshot_table)?;
        let symbol_sizes = take(&mut cursor, nsyms.checked_mul(4)?.checked_next_multiple_of(8)?)?;
        let symtab_slots_offset = take(&mut cursor, symtab_slots.len().checked_mul(8)?)?;
        let dynsym_slots_offset = take(&mut cursor, dynsym_slots.len().checked_mul(8)?)?;
        let fdes = take(&mut cursor, nfdes.checked_mul(16)?)?;
        let jobs_offset = take(&mut cursor, jobs.len().checked_mul(16)?)?;
        let deletion_table =
            if fp.arch == Arch::Riscv64 { deletions.len().checked_mul(12)?.checked_add(8)? } else { 0 };
        let deletions_offset = take(&mut cursor, deletion_table)?;
        cursor = cursor.checked_next_multiple_of(8)?;
        let snapshots = take(&mut cursor, snapshot_len)?;
        let proofs = take(&mut cursor, fp.window_proofs.len())?;
        if cursor > u32::MAX as usize {
            return None;
        }
        let header = PatchBlobHeader {
            section_count: nsec,
            job_count: jobs.len(),
            shdr_hash: fp.shdr_hash,
            strtab_hash: fp.strtab_hash,
            incremental,
            has_window_proofs: !fp.window_proofs.is_empty(),
            has_dynsym,
            arch,
            symtab_idx,
            symbol_size_count: nsyms,
            symtab_slot_count: symtab_slots.len(),
            out_symtab_off: symtab_off,
            dynsym_slot_count: dynsym_slots.len(),
            masked_symtab_hash: fp.masked_symtab_hash,
            eh_struct_hash: eh.map_or(0, |value| value.struct_hash),
            eh_shndx: eh.map(|value| value.shndx),
            fde_count: nfdes,
            out_dynsym_off: dynsym_off,
            aggregate_hash: fp.aggregate_hash,
            branch_hash: fp.branch_hash,
            tls_shape: fp.tls_shape,
            notes: fp.notes,
        };
        Some(Self {
            input,
            header,
            layout: PatchBlobLayout {
                flags,
                sizes,
                section_hashes,
                window_hashes,
                relocation_offsets,
                relocation_lengths,
                symbol_sizes,
                symtab_slots: symtab_slots_offset,
                dynsym_slots: dynsym_slots_offset,
                fdes,
                jobs: jobs_offset,
                deletions: deletions_offset,
                snapshots,
                proofs,
                encoded_len: cursor,
            },
        })
    }

    pub fn encoded_len(self) -> usize {
        self.layout.encoded_len
    }

    pub fn encode_into(self, buf: &mut [u8]) -> Option<()> {
        if buf.len() != self.layout.encoded_len {
            return None;
        }
        // Advance each table independently in the validated layout. Empty
        // tables and alignment padding consume no writes.
        let mut next = self.layout;
        fn append(buf: &mut [u8], at: &mut usize, bytes: &[u8]) -> Option<()> {
            let end = at.checked_add(bytes.len())?;
            buf.get_mut(*at..end)?.copy_from_slice(bytes);
            *at = end;
            Some(())
        }
        let PatchBlobInputs {
            fingerprint: fp,
            jobs,
            deletions,
            symtab_slots,
            dynsym_slots,
            fde_slots,
            incremental,
            data,
            ..
        } = self.input;
        let nsyms = if incremental { fp.sym_sizes.len() } else { 0 };
        buf.get_mut(..PATCH_BLOB_HEADER_LEN)?.copy_from_slice(&self.header.encode());
        if self.input.opaque {
            *buf.get_mut(PATCH_MODE_OFFSET)? |= PATCH_OPAQUE;
        }
        for (i, section) in fp.secs.iter().enumerate() {
            *buf.get_mut(self.layout.flags.checked_add(i)?)? = section.eligible as u8
                | (section.pad as u8) << 1
                | (section.relocated as u8) << 2
                | check_bits(section.check);
            if stores_size(section.check) {
                append(buf, &mut next.sizes, &(section.body.len as u32).to_le_bytes())?;
            }
            if section.check == SectionCheck::Hashed {
                append(buf, &mut next.section_hashes, &section.sechash.to_le_bytes())?;
            }
            if section.relocated {
                append(buf, &mut next.window_hashes, &section.winhash.to_le_bytes())?;
            }
        }
        for &sz in fp.sym_sizes.iter().take(nsyms) {
            append(buf, &mut next.symbol_sizes, &sz.to_le_bytes())?;
        }
        for slot in symtab_slots {
            append(buf, &mut next.symtab_slots, &slot.input.get().to_le_bytes())?;
            append(buf, &mut next.symtab_slots, &slot.output.get().to_le_bytes())?;
        }
        for slot in dynsym_slots {
            append(buf, &mut next.dynsym_slots, &slot.input.get().to_le_bytes())?;
            append(buf, &mut next.dynsym_slots, &slot.output.get().to_le_bytes())?;
        }
        if let Some(eh) = fp.eh.as_ref().filter(|_| incremental) {
            write_fdes(
                eh.fdes.len(),
                fde_slots,
                |i| Some(eh.fdes[i].in_off),
                |i, out_off| {
                    let f = &eh.fdes[i];
                    append(buf, &mut next.fdes, &f.in_off.to_le_bytes())?;
                    append(buf, &mut next.fdes, &f.len.to_le_bytes())?;
                    append(buf, &mut next.fdes, &out_off.to_le_bytes())
                },
            )?;
        }
        for job in jobs {
            if job.output_offset == u64::MAX {
                *buf.get_mut(self.layout.flags.checked_add(job.section.index())?)? |= 128;
            }
            // Bit 6 retains layout deletions independently of mutable sizes.
            if job.size < fp.secs.get(job.section.index())?.body.len as u64 {
                *buf.get_mut(self.layout.flags.checked_add(job.section.index())?)? |= 64;
            }
            append(buf, &mut next.jobs, &job.section.get().to_le_bytes())?;
            append(buf, &mut next.jobs, &u32::try_from(job.size).ok()?.to_le_bytes())?;
            append(buf, &mut next.jobs, &job.output_offset.to_le_bytes())?;
        }
        if fp.arch == Arch::Riscv64 {
            append(buf, &mut next.deletions, &u32::try_from(deletions.len()).ok()?.to_le_bytes())?;
            next.deletions = next.deletions.checked_add(4)?; // reserved word
            for deletion in deletions {
                append(buf, &mut next.deletions, &deletion.section.get().to_le_bytes())?;
                append(buf, &mut next.deletions, &deletion.start.to_le_bytes())?;
                append(buf, &mut next.deletions, &deletion.len.to_le_bytes())?;
            }
        }
        if incremental {
            for section in &fp.secs {
                let (ro, rl) = if snapshotted(section)
                    && let Some(rela) = &section.rela
                {
                    let records = rela.bytes(data)?;
                    let here = next.snapshots;
                    append(buf, &mut next.snapshots, records)?;
                    next.snapshots = next.snapshots.checked_next_multiple_of(8)?;
                    (here as u32, records.len() as u32)
                } else {
                    (0, 0)
                };
                append(buf, &mut next.relocation_offsets, &ro.to_le_bytes())?;
                append(buf, &mut next.relocation_lengths, &rl.to_le_bytes())?;
            }
        }
        if next.snapshots != next.proofs {
            return None;
        }
        append(buf, &mut next.proofs, &fp.window_proofs)
    }
}

/// A stored FDE record: input boundaries plus where it landed in the output.
pub struct FdeBlobRec {
    pub in_off: u32,
    pub len: u32,
    /// Output file offset of the FDE record, or `None` when it was not emitted.
    pub out_off: Option<u64>,
}

pub struct PatchBlobView<'a> {
    pub window_proofs: WindowProofs<'a>,
    /// `aggregate_hash` of the sections whose check is `Aggregate`.
    pub aggregate_hash: u64,
    pub branch_hash: u64,
    /// The object's thread-local sections' types, sizes and alignments.
    pub tls_shape: u64,
    /// A hash of the object's loaded note sections.
    pub notes: u64,
    pub arch: Arch,
    pub shdr_hash: u64,
    pub strtab_hash: u64,
    pub incremental: bool,
    pub has_dynsym: bool,
    pub symtab_idx: Option<SectionId>,
    pub masked_symtab_hash: u64,
    pub out_symtab_off: u64,
    /// Output file offset of the dynsym (0 = none recorded).
    pub out_dynsym_off: u64,
    /// input symbol index -> output dynsym entry index (exported syms only)
    pub dynsym_slots: FxHashMap<SymbolId, DynamicSymbolId>,
    pub eh_struct_hash: u64,
    pub eh_shndx: Option<SectionId>,
    pub fdes: Vec<FdeBlobRec>,
    pub sym_sizes: Vec<u32>,
    /// Blob-relative offset of sym_sizes[0], for commit repairs.
    sym_size_off: usize,
    /// input symbol index -> output symtab entry index
    pub sym_slots: FxHashMap<SymbolId, SymbolTableId>,
    pub flags: &'a [u8],
    pub sizes: Vec<u32>,
    sizes_off: usize,
    /// Blob-relative offsets of the stored sechash and winhash tables.
    sechash_off: usize,
    winhash_off: usize,
    /// Zero for sections compared with the output, which store none.
    pub sechash: Vec<u64>,
    /// Each section's index among the stored section hashes.
    sechash_slot: HashSlots,
    /// Zero for sections without a relocation table, which store none.
    pub winhash: Vec<u64>,
    /// Each section's index among the stored window hashes.
    window_slot: HashSlots,
    /// blob-relative (offset, len) of each section's rela snapshot; (0,0)
    /// when absent.
    rela_snap: Vec<(u32, u32)>,
    /// shndx -> (out_off, size)
    pub jobs: FxHashMap<SectionId, (u64, u64)>,
    /// shndx -> the (start, len) ranges relaxation deleted, sorted and
    /// disjoint. Absent for sections that lost nothing.
    pub deletions: FxHashMap<SectionId, Vec<(u32, u32)>>,
    blob: &'a [u8],
}

pub struct PatchBlobSpan<'a> {
    pub offset: usize,
    pub bytes: &'a [u8],
}

pub struct PatchHashFieldOffsets {
    /// `None` for a section compared with the output, which stores no hash.
    pub section: Option<usize>,
    /// `None` for a section without a relocation table: its window hash is
    /// zero in every version the section headers allow.
    pub relocation_window: Option<usize>,
}

impl PatchBlobView<'_> {
    #[inline]
    pub fn symbol_size_field_offset(&self, symbol: SymbolId) -> Option<usize> {
        (symbol.index() < self.sym_sizes.len()).then(|| self.sym_size_off + symbol.index() * std::mem::size_of::<u32>())
    }

    pub fn section_sizes_offset(&self) -> usize {
        self.sizes_off
    }
    #[inline]
    pub fn hash_field_offsets(&self, section: SectionId) -> Option<PatchHashFieldOffsets> {
        let index = section.index();
        let word = std::mem::size_of::<u64>();
        Some(PatchHashFieldOffsets {
            section: (*self.sechash_slot.get(index)?).map(|slot| self.sechash_off + (slot.get() as usize - 1) * word),
            relocation_window: (*self.window_slot.get(index)?)
                .map(|slot| self.winhash_off + (slot.get() as usize - 1) * word),
        })
    }

    /// How a patch detects a change to the section.
    #[inline]
    pub fn check(&self, section: SectionId) -> SectionCheck {
        match self.flags.get(section.index()).map(|flag| flag & CHECK_BITS) {
            Some(8) => SectionCheck::Output,
            Some(16) => SectionCheck::Ignored,
            Some(32) => SectionCheck::Aggregate,
            _ => SectionCheck::Hashed,
        }
    }

    #[inline]
    pub fn relocation_snapshot(&self, section: SectionId) -> Option<PatchBlobSpan<'_>> {
        let &(offset, len) = self.rela_snap.get(section.index())?;
        let offset = offset as usize;
        let bytes = bald_binary_read::slice(self.blob, offset, len as usize)?;
        Some(PatchBlobSpan { offset, bytes })
    }
}

/// Whether an `--incremental` cache keeps the section's relocation records
/// as they were: a patch reads them to carry a resized section's fields
/// over, or to find the records an edit changed. Both are for loaded
/// sections. Debug sections' records, most of a debug build's, are not
/// kept: an edit that changes only those links in full or is re-placed.
fn snapshotted(section: &bald_input_fingerprint::SecFp) -> bool {
    section.eligible && section.alloc
}

/// Flag bits 3-5: the section's `SectionCheck`, all clear for `Hashed`.
const CHECK_BITS: u8 = 8 | 16 | 32;

// Conflicting modes would decode as hashed without a stored hash or size.
fn has_size_word(flag: u8) -> Option<bool> {
    match flag & CHECK_BITS {
        0 | 8 => Some(true),
        16 | 32 => Some(false),
        _ => None,
    }
}

fn check_bits(check: SectionCheck) -> u8 {
    match check {
        SectionCheck::Hashed => 0,
        SectionCheck::Output => 8,
        SectionCheck::Ignored => 16,
        SectionCheck::Aggregate => 32,
    }
}

/// Whether a section's size is stored: ignored and aggregated sections need
/// none of their own.
fn stores_size(check: SectionCheck) -> bool {
    matches!(check, SectionCheck::Hashed | SectionCheck::Output)
}

/// One-based indexes into a sparse u64 table. None and a valid index
/// both fit in four bytes because the header's section count is a u32.
type HashSlots = Vec<Option<NonZeroU32>>;

/// Read the stored hashes in order, leaving zero for sections without
/// a slot. Only the two hash tables need indexes for later repairs.
fn read_hashes(cursor: &mut Cursor<'_>, flags: &[u8], stores: impl Fn(u8) -> bool) -> Option<(Vec<u64>, HashSlots)> {
    let mut stored = 0u32;
    let mut slots = Vec::with_capacity(flags.len());
    let mut hashes = Vec::with_capacity(flags.len());
    for &flag in flags {
        if stores(flag) {
            hashes.push(cursor.read_u64_le()?);
            stored += 1;
            slots.push(NonZeroU32::new(stored));
        } else {
            hashes.push(0);
            slots.push(None);
        }
    }
    Some((hashes, slots))
}

fn records<'a, const N: usize>(cursor: &mut Cursor<'a>, count: usize) -> Option<FixedRecordIter<'a, N>> {
    let table = FixedRecordTable::new(cursor.remaining(), 0, count)?;
    cursor.skip(table.bytes().len())?;
    Some(table.iter())
}

fn read_symbol_slots<T>(
    cursor: &mut Cursor<'_>,
    count: usize,
    id: impl Fn(u32) -> T,
) -> Option<FxHashMap<SymbolId, T>> {
    let mut slots = FxHashMap::default();
    for row in records::<8>(cursor, count)? {
        slots.insert(SymbolId::from_u32(row.u32_le::<0>()), id(row.u32_le::<4>()));
    }
    Some(slots)
}

fn split_payload(blob: &[u8], sections: usize) -> Option<(&[u8], WindowProofs<'_>)> {
    if blob.get(PATCH_MODE_OFFSET)? & PATCH_WINDOW_PROOFS != 0 {
        WindowProofs::split(blob, sections)
    } else {
        Some((blob, WindowProofs::default()))
    }
}

pub fn decode_patch_blob(blob: &[u8]) -> Option<PatchBlobView<'_>> {
    let header = PatchBlobHeader::decode(blob)?;
    let nsec = header.section_count;
    let (blob, window_proofs) = split_payload(blob, nsec)?;
    // Every read below must be inside the blob before it happens: this
    // decoder runs on an on-disk file where torn writes are a fact of
    // life, and a bad length field must read as "no cache", never panic.
    let mut cursor = Cursor::at(blob, PATCH_BLOB_HEADER_LEN)?;
    let flags = cursor.take(nsec)?;
    let align =
        |cursor: &mut Cursor<'_>| cursor.skip(cursor.position().checked_next_multiple_of(8)? - cursor.position());
    align(&mut cursor)?;
    let u32_table_len = nsec.checked_mul(4)?;
    // Sizes are stored for hashed and output-compared sections, section
    // hashes for hashed ones, and window hashes for relocated ones.
    let sizes_off = cursor.position();
    let mut sizes = Vec::with_capacity(nsec);
    for &flag in flags {
        sizes.push(if has_size_word(flag)? { cursor.read_u32_le()? } else { 0 });
    }
    align(&mut cursor)?;
    let sechash_off = cursor.position();
    let (sechash, sechash_slot) = read_hashes(&mut cursor, flags, |flag| flag & CHECK_BITS == 0)?;
    let winhash_off = cursor.position();
    let (winhash, window_slot) = read_hashes(&mut cursor, flags, |flag| flag & 4 != 0)?;
    let snapshot_table_len = if header.incremental { u32_table_len } else { 0 };
    let offsets = cursor.take(snapshot_table_len)?.as_chunks::<4>().0;
    align(&mut cursor)?;
    let lengths = cursor.take(snapshot_table_len)?.as_chunks::<4>().0;
    align(&mut cursor)?;
    let sym_size_off = cursor.position();
    let sym_sizes = records::<4>(&mut cursor, header.symbol_size_count)?.map(|row| row.u32_le::<0>()).collect();
    align(&mut cursor)?;
    let sym_slots = read_symbol_slots(&mut cursor, header.symtab_slot_count, SymbolTableId::from_u32)?;
    let dynsym_slots = read_symbol_slots(&mut cursor, header.dynsym_slot_count, DynamicSymbolId::from_u32)?;
    let rows = records::<16>(&mut cursor, header.fde_count)?;
    let mut fdes = Vec::with_capacity(header.fde_count);
    for row in rows {
        let out_off = row.u64_le::<8>();
        fdes.push(FdeBlobRec {
            in_off: row.u32_le::<0>(),
            len: row.u32_le::<4>(),
            out_off: (out_off != u64::MAX).then_some(out_off),
        });
    }
    let mut jobs = FxHashMap::default();
    for row in records::<16>(&mut cursor, header.job_count)? {
        // A job names one of this object's sections: the patch indexes the
        // per-section tables with it.
        let section = SectionId::from_u32(row.u32_le::<0>());
        if section.index() >= nsec {
            return None;
        }
        jobs.insert(section, (row.u64_le::<8>(), u64::from(row.u32_le::<4>())));
    }
    let mut deletions: FxHashMap<SectionId, Vec<(u32, u32)>> = FxHashMap::default();
    if header.arch == PatchArch::Riscv64 {
        let count = cursor.read_u32_le()? as usize;
        cursor.skip(4)?;
        for row in records::<12>(&mut cursor, count)? {
            let section = SectionId::from_u32(row.u32_le::<0>());
            let (start, len) = (row.u32_le::<4>(), row.u32_le::<8>());
            let ranges = deletions.entry(section).or_default();
            // Sorted and disjoint, or the input-to-output map is not one.
            if len == 0 || ranges.last().is_some_and(|&(prev, plen)| u64::from(prev) + u64::from(plen) > start.into()) {
                return None;
            }
            ranges.push((start, len));
        }
    }
    let mut rela_snap = Vec::with_capacity(offsets.len());
    for (&offset, &len) in offsets.iter().zip(lengths) {
        let (ro, rl) = (u32::from_le_bytes(offset), u32::from_le_bytes(len));
        bald_binary_read::range_end(blob, ro as usize, rl as usize)?;
        rela_snap.push((ro, rl));
    }
    Some(PatchBlobView {
        window_proofs,
        aggregate_hash: header.aggregate_hash,
        branch_hash: header.branch_hash,
        tls_shape: header.tls_shape,
        notes: header.notes,
        arch: header.arch.arch(),
        shdr_hash: header.shdr_hash,
        strtab_hash: header.strtab_hash,
        incremental: header.incremental,
        has_dynsym: header.has_dynsym,
        symtab_idx: header.symtab_idx.section(),
        masked_symtab_hash: header.masked_symtab_hash,
        out_symtab_off: header.out_symtab_off,
        out_dynsym_off: header.out_dynsym_off,
        dynsym_slots,
        eh_struct_hash: header.eh_struct_hash,
        eh_shndx: header.eh_shndx,
        fdes,
        sym_sizes,
        sym_size_off,
        sym_slots,
        flags,
        sizes,
        sizes_off,
        sechash_off,
        winhash_off,
        sechash,
        sechash_slot,
        winhash,
        window_slot,
        rela_snap,
        jobs,
        deletions,
        blob,
    })
}

#[cfg(test)]
mod tests;
