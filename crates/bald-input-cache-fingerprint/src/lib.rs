pub mod geometry;
use bald_binary_read::{Cursor, FixedRecordIter, FixedRecordTable};
use bald_elf_types::Arch;
use bald_failure::{Done, Failure::DoesNotFit};
use bald_input_cache_types::patch_header::{
    PATCH_BLOB_HEADER_LEN, PATCH_MODE_OFFSET, PATCH_OPAQUE, PATCH_WINDOW_PROOFS, PatchArch, PatchBlobHeader,
    PatchSymtab,
};
use bald_input_cache_types::{FdeOutputSlot, SectionCopyRecord, SectionDeletion, SymbolSlot};
use bald_input_fingerprint::{FdeRec, Fingerprint, SecFp, SectionCheck};
use bald_input_types::{DynamicSymbolId, SectionId, SymbolId, SymbolTableId};
use bald_input_window_proof::WindowProofs;
use rustc_hash::FxHashMap;
use std::num::NonZeroU32;

/// The rows that [`write_fdes`] fills in.
trait FdeRows {
    /// Where row `i`'s FDE is in its input.
    fn input(&self, i: usize) -> Option<u32>;
    fn write(&mut self, buf: &mut [u8], i: usize, output: u64) -> Done;
}

/// Rows after one another in a new blob.
struct AppendedFdes<'a> {
    at: usize,
    fdes: &'a [FdeRec],
}

impl FdeRows for AppendedFdes<'_> {
    #[inline]
    fn input(&self, i: usize) -> Option<u32> {
        Some(self.fdes.get(i)?.in_off)
    }
    #[inline]
    fn write(&mut self, buf: &mut [u8], i: usize, output: u64) -> Done {
        let fde = self.fdes.get(i).ok_or(DoesNotFit)?;
        append(buf, &mut self.at, &pair(fde.in_off, fde.len))?;
        append(buf, &mut self.at, &output.to_le_bytes())
    }
}

/// Match the first output slot for each input FDE. Slots follow output
/// order, which can differ from the input order after layout.
fn write_fdes(rows: &mut impl FdeRows, buf: &mut [u8], count: usize, slots: &[FdeOutputSlot]) -> Done {
    if count <= 8 || slots.len() <= 8 || !slots.is_sorted_by_key(|s| s.input_offset) {
        for i in 0..count {
            let at = rows.input(i).ok_or(DoesNotFit)?;
            let slot = slots.iter().find(|s| s.input_offset == at);
            rows.write(buf, i, slot.map_or(u64::MAX, |s| s.output_offset.get()))?;
        }
        return Ok(());
    }
    let mut remaining = slots;
    let mut last = 0;
    for i in 0..count {
        let at = rows.input(i).ok_or(DoesNotFit)?;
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
        rows.write(buf, i, slot.map_or(u64::MAX, |s| s.output_offset.get()))?;
    }
    Ok(())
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

impl PatchBlobLayout {
    /// Where each table of a blob with this header goes, one after the other.
    #[inline]
    fn new(header: &PatchBlobHeader, sparse: &Sparse, deletions: usize, proofs: usize) -> Option<Self> {
        fn take(cursor: &mut usize, len: usize) -> Option<usize> {
            let start = *cursor;
            *cursor = start.checked_add(len)?;
            Some(start)
        }
        let nsec = header.section_count;
        // Snapshot locations exist only under --incremental; without it they
        // were all zero, an eighth of a big link's cache.
        let snapshot_table = if header.incremental { nsec.checked_mul(4)?.checked_next_multiple_of(8)? } else { 0 };
        let deletion_table =
            if header.arch == PatchArch::Riscv64 { deletions.checked_mul(12)?.checked_add(8)? } else { 0 };
        let mut cursor = PATCH_BLOB_HEADER_LEN;
        let flags = take(&mut cursor, nsec.checked_next_multiple_of(8)?)?;
        let sizes = take(&mut cursor, sparse.sized.checked_mul(4)?.checked_next_multiple_of(8)?)?;
        let section_hashes = take(&mut cursor, sparse.hashed.checked_mul(8)?)?;
        let window_hashes = take(&mut cursor, sparse.relocated.checked_mul(8)?)?;
        let relocation_offsets = take(&mut cursor, snapshot_table)?;
        let relocation_lengths = take(&mut cursor, snapshot_table)?;
        let symbol_sizes = take(&mut cursor, header.symbol_size_count.checked_mul(4)?.checked_next_multiple_of(8)?)?;
        let symtab_slots = take(&mut cursor, header.symtab_slot_count.checked_mul(8)?)?;
        let dynsym_slots = take(&mut cursor, header.dynsym_slot_count.checked_mul(8)?)?;
        let fdes = take(&mut cursor, header.fde_count.checked_mul(16)?)?;
        let jobs = take(&mut cursor, header.job_count.checked_mul(16)?)?;
        let deletions = take(&mut cursor, deletion_table)?;
        cursor = cursor.checked_next_multiple_of(8)?;
        let snapshots = take(&mut cursor, sparse.snapshot_len)?;
        let proofs = take(&mut cursor, proofs)?;
        if cursor > u32::MAX as usize {
            return None;
        }
        Some(Self {
            flags,
            sizes,
            section_hashes,
            window_hashes,
            relocation_offsets,
            relocation_lengths,
            symbol_sizes,
            symtab_slots,
            dynsym_slots,
            fdes,
            jobs,
            deletions,
            snapshots,
            proofs,
            encoded_len: cursor,
        })
    }
}

/// A patch-blob writer coupled to the exact validated wire layout it sized.
#[derive(Clone, Copy)]
pub struct PatchBlobPlan<'a> {
    input: PatchBlobInputs<'a>,
    header: PatchBlobHeader,
    layout: PatchBlobLayout,
}

impl PatchBlobInputs<'_> {
    /// The header of the blob, once every count fits its field.
    #[inline]
    fn header(&self) -> Option<PatchBlobHeader> {
        let fp = self.fingerprint;
        let eh = fp.eh.as_ref();
        let (symbols, eh_struct_hash, eh_shndx, fdes) = match (self.incremental, eh) {
            (false, _) => (0, 0, None, 0),
            (true, None) => (fp.sym_sizes.len(), 0, None, 0),
            (true, Some(eh)) => (fp.sym_sizes.len(), eh.struct_hash, Some(eh.shndx), eh.fdes.len()),
        };
        Some(PatchBlobHeader {
            section_count: narrow(fp.secs.len())?,
            job_count: narrow(self.jobs.len())?,
            shdr_hash: fp.shdr_hash,
            strtab_hash: fp.strtab_hash,
            incremental: self.incremental,
            has_window_proofs: !fp.window_proofs.is_empty(),
            has_dynsym: self.has_dynsym,
            // No patch blob for other targets, so they always relink in full.
            // 32-bit ARM depends on that: its erratum stubs (the Cortex-A8 fix
            // is on by default for ARMv7-A) and CMSE veneers follow the code,
            // which a patch would rewrite without them.
            arch: PatchArch::for_arch(fp.arch)?,
            symtab_idx: PatchSymtab::for_section(fp.symtab_idx)?,
            symbol_size_count: narrow(symbols)?,
            symtab_slot_count: narrow(self.symtab_slots.len())?,
            out_symtab_off: self.symtab_off,
            dynsym_slot_count: narrow(self.dynsym_slots.len())?,
            masked_symtab_hash: fp.masked_symtab_hash,
            eh_struct_hash,
            eh_shndx,
            fde_count: narrow(fdes)?,
            out_dynsym_off: self.dynsym_off,
            aggregate_hash: fp.aggregate_hash,
            branch_hash: fp.branch_hash,
            tls_shape: fp.tls_shape,
            notes: fp.notes,
        })
    }
}

/// `count`, if its field of 32 bits holds it.
#[inline]
fn narrow(count: usize) -> Option<usize> {
    u32::try_from(count).is_ok().then_some(count)
}

/// Whether the window proofs hold as many sections as the fingerprint, and nothing else.
#[inline]
fn whole_proofs(proofs: &[u8], sections: usize) -> bool {
    proofs.is_empty() || WindowProofs::split(proofs, sections).is_some_and(|(prefix, _)| prefix.is_empty())
}

impl<'a> PatchBlobPlan<'a> {
    pub fn new(input: PatchBlobInputs<'a>) -> Option<Self> {
        let fp = input.fingerprint;
        if !whole_proofs(&fp.window_proofs, fp.secs.len()) {
            return None;
        }
        let header = input.header()?;
        let deletions = stored_deletions(fp.arch, input.deletions).len();
        if u32::try_from(deletions).is_err() || input.jobs.iter().any(|job| u32::try_from(job.size).is_err()) {
            return None;
        }
        let sparse = Sparse::of(&fp.secs, input.data, input.incremental)?;
        let layout = PatchBlobLayout::new(&header, &sparse, deletions, fp.window_proofs.len())?;
        Some(Self { input, header, layout })
    }

    pub fn encoded_len(self) -> usize {
        self.layout.encoded_len
    }

    pub fn encode_into(self, buf: &mut [u8]) -> Done {
        let PatchBlobInputs { fingerprint: fp, incremental, data, .. } = self.input;
        let layout = &self.layout;
        if buf.len() != layout.encoded_len {
            return Err(DoesNotFit);
        }
        // Each table has its own cursor in the validated layout. Empty tables and alignment padding consume no writes.
        write_head(buf, &self.header, self.input.opaque)?;
        write_sections(buf, layout, &fp.secs)?;
        write_symbols(buf, layout.symbol_sizes, fp.sym_sizes.get(..self.header.symbol_size_count).ok_or(DoesNotFit)?)?;
        write_symtab_slots(buf, layout.symtab_slots, self.input.symtab_slots)?;
        write_dynsym_slots(buf, layout.dynsym_slots, self.input.dynsym_slots)?;
        write_frames(buf, layout.fdes, incremental, fp, self.input.fde_slots)?;
        write_jobs(buf, layout, self.input.jobs, &fp.secs)?;
        write_deletions(buf, layout.deletions, fp.arch, self.input.deletions)?;
        if write_snapshots(buf, layout, incremental, &fp.secs, data).ok_or(DoesNotFit)? != layout.proofs {
            return Err(DoesNotFit);
        }
        let mut at = layout.proofs;
        append(buf, &mut at, &fp.window_proofs)
    }
}

#[inline]
fn write_head(buf: &mut [u8], header: &PatchBlobHeader, opaque: bool) -> Done {
    buf.get_mut(..PATCH_BLOB_HEADER_LEN).ok_or(DoesNotFit)?.copy_from_slice(&header.encode());
    if opaque {
        *buf.get_mut(PATCH_MODE_OFFSET).ok_or(DoesNotFit)? |= PATCH_OPAQUE;
    }
    Ok(())
}

#[inline]
fn write_symbols(buf: &mut [u8], mut at: usize, sizes: &[u32]) -> Done {
    for &size in sizes {
        append(buf, &mut at, &size.to_le_bytes())?;
    }
    Ok(())
}

#[inline]
fn write_symtab_slots(buf: &mut [u8], mut at: usize, slots: &[SymbolSlot<SymbolTableId>]) -> Done {
    for slot in slots {
        append(buf, &mut at, &pair(slot.input.get(), slot.output.get()))?;
    }
    Ok(())
}

#[inline]
fn write_dynsym_slots(buf: &mut [u8], mut at: usize, slots: &[SymbolSlot<DynamicSymbolId>]) -> Done {
    for slot in slots {
        append(buf, &mut at, &pair(slot.input.get(), slot.output.get()))?;
    }
    Ok(())
}

#[inline]
fn write_frames(buf: &mut [u8], at: usize, incremental: bool, fp: &Fingerprint, slots: &[FdeOutputSlot]) -> Done {
    match &fp.eh {
        Some(eh) if incremental => write_fdes(&mut AppendedFdes { at, fdes: &eh.fdes }, buf, eh.fdes.len(), slots),
        _ => Ok(()),
    }
}

/// Two fields of 32 bits, one after the other.
#[inline]
fn pair(first: u32, second: u32) -> [u8; 8] {
    (u64::from(first) | u64::from(second) << 32).to_le_bytes()
}

#[inline]
fn append(buf: &mut [u8], at: &mut usize, bytes: &[u8]) -> Done {
    let end = at.checked_add(bytes.len()).ok_or(DoesNotFit)?;
    buf.get_mut(*at..end).ok_or(DoesNotFit)?.copy_from_slice(bytes);
    *at = end;
    Ok(())
}

#[inline]
fn write_sections(buf: &mut [u8], layout: &PatchBlobLayout, sections: &[SecFp]) -> Done {
    let (mut flag, mut sizes) = (layout.flags, layout.sizes);
    let (mut section_hashes, mut window_hashes) = (layout.section_hashes, layout.window_hashes);
    for section in sections {
        *buf.get_mut(flag).ok_or(DoesNotFit)? = section.eligible as u8
            | (section.pad as u8) << 1
            | (section.relocated as u8) << 2
            | check_bits(section.check);
        flag += 1;
        if stores_size(section.check) {
            append(buf, &mut sizes, &(section.body.len as u32).to_le_bytes())?;
        }
        if section.check == SectionCheck::Hashed {
            append(buf, &mut section_hashes, &section.sechash.to_le_bytes())?;
        }
        if section.relocated {
            append(buf, &mut window_hashes, &section.winhash.to_le_bytes())?;
        }
    }
    Ok(())
}

#[inline]
fn write_jobs(buf: &mut [u8], layout: &PatchBlobLayout, jobs: &[SectionCopyRecord], sections: &[SecFp]) -> Done {
    let mut at = layout.jobs;
    for job in jobs {
        if job.output_offset == u64::MAX {
            *buf.get_mut(layout.flags.checked_add(job.section.index()).ok_or(DoesNotFit)?).ok_or(DoesNotFit)? |= 128;
        }
        // Bit 6 retains layout deletions independently of mutable sizes.
        if job.size < sections.get(job.section.index()).ok_or(DoesNotFit)?.body.len as u64 {
            *buf.get_mut(layout.flags.checked_add(job.section.index()).ok_or(DoesNotFit)?).ok_or(DoesNotFit)? |= 64;
        }
        append(buf, &mut at, &pair(job.section.get(), u32::try_from(job.size).map_err(|_| DoesNotFit)?))?;
        append(buf, &mut at, &job.output_offset.to_le_bytes())?;
    }
    Ok(())
}

#[inline(always)]
fn write_deletions(buf: &mut [u8], mut at: usize, arch: Arch, deletions: &[SectionDeletion]) -> Done {
    if arch != Arch::Riscv64 {
        return Ok(());
    }
    append(buf, &mut at, &pair(u32::try_from(deletions.len()).map_err(|_| DoesNotFit)?, 0))?;
    for deletion in deletions {
        append(buf, &mut at, &deletion.section.get().to_le_bytes())?;
        append(buf, &mut at, &pair(deletion.start, deletion.len))?;
    }
    Ok(())
}

/// Returns where the snapshots end.
#[inline]
fn write_snapshots(
    buf: &mut [u8],
    layout: &PatchBlobLayout,
    incremental: bool,
    sections: &[SecFp],
    data: &[u8],
) -> Option<usize> {
    if !incremental {
        return Some(layout.snapshots);
    }
    let mut snapshots = layout.snapshots;
    let (mut offsets, mut lengths) = (layout.relocation_offsets, layout.relocation_lengths);
    for section in sections {
        let (offset, len) = write_snapshot(buf, &mut snapshots, section, data)?;
        append(buf, &mut offsets, &offset.to_le_bytes()).ok()?;
        append(buf, &mut lengths, &len.to_le_bytes()).ok()?;
    }
    Some(snapshots)
}

/// Where the section's relocation records went, and their length.
#[inline]
fn write_snapshot(buf: &mut [u8], at: &mut usize, section: &SecFp, data: &[u8]) -> Option<(u32, u32)> {
    match &section.rela {
        Some(rela) if snapshotted(section) => {
            let records = rela.bytes(data)?;
            let here = *at;
            append(buf, at, records).ok()?;
            *at = at.checked_next_multiple_of(8)?;
            Some((here as u32, records.len() as u32))
        }
        _ => Some((0, 0)),
    }
}

/// A stored FDE record: input boundaries plus where it landed in the output.
pub struct FdeBlobRec {
    pub in_off: u32,
    pub len: u32,
    /// Output file offset of the FDE record, or `None` when it was not emitted.
    pub out_off: Option<u64>,
}

impl FdeBlobRec {
    fn read(row: &bald_binary_read::FixedRecord<'_, 16>) -> Self {
        let out_off = row.u64_le::<8>();
        Self { in_off: row.u32_le::<0>(), len: row.u32_le::<4>(), out_off: (out_off != u64::MAX).then_some(out_off) }
    }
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
fn snapshotted(section: &SecFp) -> bool {
    section.eligible && section.alloc
}

/// The room for the relocation records that a cache keeps of the section.
#[inline]
fn snapshot_len_of(section: &SecFp, data: &[u8]) -> Option<usize> {
    match &section.rela {
        Some(rela) if snapshotted(section) => {
            let len = rela.bytes(data)?.len();
            u32::try_from(len).ok()?;
            len.checked_next_multiple_of(8)
        }
        _ => Some(0),
    }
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
    cursor.skip(table.bytes().len()).ok()?;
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

#[inline]
fn read_sizes(cursor: &mut Cursor<'_>, flags: &[u8]) -> Option<Vec<u32>> {
    let mut sizes = Vec::with_capacity(flags.len());
    for &flag in flags {
        sizes.push(if has_size_word(flag)? { cursor.read_u32_le()? } else { 0 });
    }
    Some(sizes)
}

#[inline]
fn read_jobs(cursor: &mut Cursor<'_>, count: usize, sections: usize) -> Option<FxHashMap<SectionId, (u64, u64)>> {
    let mut jobs = FxHashMap::default();
    for row in records::<16>(cursor, count)? {
        // A job names one of this object's sections: the patch indexes the
        // per-section tables with it.
        let section = SectionId::from_u32(row.u32_le::<0>());
        if section.index() >= sections {
            return None;
        }
        jobs.insert(section, (row.u64_le::<8>(), u64::from(row.u32_le::<4>())));
    }
    Some(jobs)
}

#[inline]
fn read_deletions(cursor: &mut Cursor<'_>) -> Option<FxHashMap<SectionId, Vec<(u32, u32)>>> {
    let count = cursor.read_u32_le()? as usize;
    cursor.skip(4).ok()?;
    let mut deletions: FxHashMap<SectionId, Vec<(u32, u32)>> = FxHashMap::default();
    for row in records::<12>(cursor, count)? {
        let section = SectionId::from_u32(row.u32_le::<0>());
        let (start, len) = (row.u32_le::<4>(), row.u32_le::<8>());
        let ranges = deletions.entry(section).or_default();
        // Sorted and disjoint, or the input-to-output map is not one.
        if len == 0 || ranges.last().is_some_and(|&(prev, plen)| u64::from(prev) + u64::from(plen) > start.into()) {
            return None;
        }
        ranges.push((start, len));
    }
    Some(deletions)
}

#[inline]
fn read_snapshots(blob: &[u8], offsets: &[[u8; 4]], lengths: &[[u8; 4]]) -> Option<Vec<(u32, u32)>> {
    let mut snapshots = Vec::with_capacity(offsets.len());
    for (&offset, &len) in offsets.iter().zip(lengths) {
        let (offset, len) = (u32::from_le_bytes(offset), u32::from_le_bytes(len));
        bald_binary_read::range_end(blob, offset as usize, len as usize)?;
        snapshots.push((offset, len));
    }
    Some(snapshots)
}

/// How many sections each sparse table has a row for.
struct Sparse {
    sized: usize,
    hashed: usize,
    relocated: usize,
    snapshot_len: usize,
}

impl Sparse {
    /// The counts that a blob's flags tell. They do not tell the length of the snapshots.
    fn stored(flags: &[u8]) -> Self {
        let count = |stores: fn(u8) -> bool| flags.iter().filter(|&&flag| stores(flag)).count();
        Self {
            sized: count(|flag| matches!(flag & CHECK_BITS, 0 | 8)),
            hashed: count(|flag| flag & CHECK_BITS == 0),
            relocated: count(|flag| flag & 4 != 0),
            snapshot_len: 0,
        }
    }
    /// Count every sparse table while validating the sections that supply it.
    #[inline]
    fn of(sections: &[SecFp], data: &[u8], incremental: bool) -> Option<Self> {
        let (mut sized, mut hashed, mut relocated) = (0usize, 0usize, 0usize);
        let mut snapshot_len = 0usize;
        for section in sections {
            u32::try_from(section.body.len).ok()?;
            sized += usize::from(stores_size(section.check));
            hashed += usize::from(section.check == SectionCheck::Hashed);
            relocated += usize::from(section.relocated);
            if incremental {
                snapshot_len = snapshot_len.checked_add(snapshot_len_of(section, data)?)?;
            }
        }
        Some(Self { sized, hashed, relocated, snapshot_len })
    }
}

/// Only riscv64 blobs carry deletions; elsewhere a section that lost
/// bytes keeps its smaller job size, which no patch accepts.
#[inline]
fn stored_deletions(arch: Arch, deletions: &[SectionDeletion]) -> &[SectionDeletion] {
    if arch == Arch::Riscv64 { deletions } else { &[] }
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
    let snapshot_table_len = if header.incremental { nsec.checked_mul(4)? } else { 0 };
    let (blob, window_proofs) = split_payload(blob, nsec)?;
    // Every read below must be inside the blob before it happens: this
    // decoder runs on an on-disk file where torn writes are a fact of
    // life, and a bad length field must read as "no cache", never panic.
    let mut cursor = Cursor::at(blob, PATCH_BLOB_HEADER_LEN)?;
    let flags = cursor.take(nsec)?;
    let align = |cursor: &mut Cursor<'_>| {
        cursor.skip(cursor.position().checked_next_multiple_of(8).ok_or(DoesNotFit)? - cursor.position())
    };
    align(&mut cursor).ok()?;
    // Sizes are stored for hashed and output-compared sections, section
    // hashes for hashed ones, and window hashes for relocated ones.
    let sizes_off = cursor.position();
    let sizes = read_sizes(&mut cursor, flags)?;
    align(&mut cursor).ok()?;
    let sechash_off = cursor.position();
    let (sechash, sechash_slot) = read_hashes(&mut cursor, flags, |flag| flag & CHECK_BITS == 0)?;
    let winhash_off = cursor.position();
    let (winhash, window_slot) = read_hashes(&mut cursor, flags, |flag| flag & 4 != 0)?;
    let offsets = cursor.take(snapshot_table_len)?.as_chunks::<4>().0;
    align(&mut cursor).ok()?;
    let lengths = cursor.take(snapshot_table_len)?.as_chunks::<4>().0;
    align(&mut cursor).ok()?;
    let sym_size_off = cursor.position();
    let sym_sizes = records::<4>(&mut cursor, header.symbol_size_count)?.map(|row| row.u32_le::<0>()).collect();
    align(&mut cursor).ok()?;
    let sym_slots = read_symbol_slots(&mut cursor, header.symtab_slot_count, SymbolTableId::from_u32)?;
    let dynsym_slots = read_symbol_slots(&mut cursor, header.dynsym_slot_count, DynamicSymbolId::from_u32)?;
    let fdes = records::<16>(&mut cursor, header.fde_count)?.map(|row| FdeBlobRec::read(&row)).collect();
    let jobs = read_jobs(&mut cursor, header.job_count, nsec)?;
    let deletions = if header.arch == PatchArch::Riscv64 { read_deletions(&mut cursor)? } else { FxHashMap::default() };
    let rela_snap = read_snapshots(blob, offsets, lengths)?;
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
