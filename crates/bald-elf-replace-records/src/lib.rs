//! What the cache keeps of an object the full link placed, as far as this
//! asks: `bald_input_cache_fingerprint::decode_patch_blob` without its maps
//! and hashes. As many objects as there are may name a function that moves.
use bald_binary_read::Cursor;
use bald_failure::Failure;
use bald_input_cache_types::patch_header::{PATCH_BLOB_HEADER_LEN, PatchArch, PatchBlobHeader};

/// Section flags: whether its relocations are kept if it is loaded, and
/// whether it has any.
const ELIGIBLE: u8 = 1;
const RELOCATED: u8 = 4;
/// How a patch detects a change to the section: by its hash if no bit is
/// set, and by the output with the first.
const CHECK_BITS: u8 = 8 | 16 | 32;
const OUTPUT: u8 = 8;

pub struct Records<'a> {
    blob: &'a [u8],
    flags: &'a [u8],
    offsets: &'a [[u8; 4]],
    lengths: &'a [[u8; 4]],
    jobs: &'a [[u8; 16]],
    deletions: &'a [[u8; 12]],
    unwinds: Option<usize>,
}

fn rows<'a, const N: usize>(cursor: &mut Cursor<'a>, count: usize) -> Option<&'a [[u8; N]]> {
    Some(cursor.take(count.checked_mul(N)?)?.as_chunks().0)
}

fn align(cursor: &mut Cursor<'_>) -> Result<(), Failure> {
    cursor.skip(cursor.position().checked_next_multiple_of(8).ok_or(Failure::DoesNotFit)? - cursor.position())
}

impl<'a> Records<'a> {
    pub fn read(blob: &'a [u8]) -> Option<Self> {
        let header = PatchBlobHeader::decode(blob).filter(|header| header.incremental)?;
        let sections = header.section_count;
        let mut cursor = Cursor::at(blob, PATCH_BLOB_HEADER_LEN)?;
        let flags = cursor.take(sections)?;
        align(&mut cursor).ok()?;
        let having = |has: &dyn Fn(u8) -> bool| flags.iter().filter(|&&flag| has(flag)).count();
        rows::<4>(&mut cursor, having(&|flag| matches!(flag & CHECK_BITS, 0 | OUTPUT)))?;
        align(&mut cursor).ok()?;
        rows::<8>(&mut cursor, having(&|flag| flag & CHECK_BITS == 0))?;
        rows::<8>(&mut cursor, having(&|flag| flag & RELOCATED != 0))?;
        let offsets = rows(&mut cursor, sections)?;
        align(&mut cursor).ok()?;
        let lengths = rows(&mut cursor, sections)?;
        align(&mut cursor).ok()?;
        rows::<4>(&mut cursor, header.symbol_size_count)?;
        align(&mut cursor).ok()?;
        rows::<8>(&mut cursor, header.symtab_slot_count)?;
        rows::<8>(&mut cursor, header.dynsym_slot_count)?;
        rows::<16>(&mut cursor, header.fde_count)?;
        let jobs = rows(&mut cursor, header.job_count)?;
        let deletions = if header.arch == PatchArch::Riscv64 {
            let count = cursor.read_u32_le()? as usize;
            cursor.skip(4).ok()?;
            rows(&mut cursor, count)?
        } else {
            &[]
        };
        let unwinds = header.eh_shndx.map(|section| section.index());
        Some(Self { blob, flags, offsets, lengths, jobs, deletions, unwinds })
    }

    /// Whether the link took a relocated section apart, whose relocations
    /// are then not kept. The unwind tables' only call what they name.
    pub fn apart(&self) -> bool {
        let apart = |&flag: &u8| flag & (ELIGIBLE | RELOCATED) == RELOCATED;
        self.flags.iter().enumerate().any(|(section, flag)| apart(flag) && self.unwinds != Some(section))
    }

    pub fn relocated(&self, section: usize) -> bool {
        self.flags.get(section).is_some_and(|flag| flag & RELOCATED != 0)
    }

    /// The sections the link copied: each one's index, its place in the
    /// file and its size there.
    pub fn jobs(&self) -> impl Iterator<Item = (usize, u64, u64)> {
        let jobs = self.jobs.iter().map(|row| {
            let [a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p] = *row;
            let (section, size) = (u32::from_le_bytes([a, b, c, d]), u32::from_le_bytes([e, f, g, h]));
            (section as usize, u64::from_le_bytes([i, j, k, l, m, n, o, p]), u64::from(size))
        });
        jobs.filter(|&(_, offset, size)| offset != u64::MAX && size != 0)
    }

    /// The section's relocations as the input had them.
    pub fn relocations(&self, section: usize) -> Option<&'a [[u8; 24]]> {
        let [offset, length] =
            [self.offsets, self.lengths].map(|table| table.get(section).map(|&word| u32::from_le_bytes(word)));
        Some(bald_binary_read::slice(self.blob, offset? as usize, length? as usize)?.as_chunks().0)
    }

    /// The ranges the link deleted of the section, in order.
    pub fn deleted(&self, section: usize) -> Vec<(u32, u32)> {
        let rows = self.deletions.iter().map(|&[a, b, c, d, e, f, g, h, i, j, k, l]| {
            (u32::from_le_bytes([a, b, c, d]), (u32::from_le_bytes([e, f, g, h]), u32::from_le_bytes([i, j, k, l])))
        });
        rows.filter(|&(of, _)| of as usize == section).map(|(_, range)| range).collect()
    }
}

/// What is read here is what the cache's own decoder reads, whatever
/// tables of other lengths come before.
#[test]
fn kept_records_are_those_the_whole_decoder_reads() {
    use bald_elf_types::Arch;
    use bald_input_cache_fingerprint::{PatchBlobInputs, PatchBlobPlan, decode_patch_blob};
    use bald_input_cache_types::{SectionCopyRecord, SectionDeletion, SymbolSlot};
    use bald_input_fingerprint::{FileSpan, Fingerprint, RelaRecords, SecFp, SectionCheck};
    use bald_input_types::{DynamicSymbolId, SectionId, SymbolId, SymbolTableId};
    let data: Vec<u8> = (0..200).collect();
    let checks = [SectionCheck::Hashed, SectionCheck::Output, SectionCheck::Ignored, SectionCheck::Aggregate];
    for (arch, count) in [(Arch::X86_64, 3), (Arch::Aarch64, 4), (Arch::Riscv64, 7)] {
        let section = |index: u32| {
            let relocated = !index.is_multiple_of(3);
            let records = FileSpan { offset: index as usize * 5, len: 48 };
            SecFp {
                sechash: 23,
                winhash: 29,
                eligible: index != 2,
                pad: false,
                executable: false,
                body: FileSpan { offset: 0, len: 8 },
                rela: relocated.then_some(RelaRecords::File(records)),
                alloc: true,
                relocated,
                check: checks[index as usize % 4],
            }
        };
        let fingerprint = Fingerprint {
            size_relocations: false,
            branch_hash: 1,
            aggregate_hash: 2,
            tls_shape: 3,
            notes: 4,
            arch,
            shdr_hash: 5,
            strtab_hash: 6,
            masked_symtab_hash: 7,
            symtab_idx: Some(SectionId::from_u32(1)),
            sym_sizes: vec![19; count as usize],
            eh: None,
            secs: (0..count).map(section).collect(),
            patch_windows: None,
            window_proofs: Vec::new(),
            rela_target: vec![None; count as usize],
        };
        let id = SectionId::from_u32;
        let jobs = [SectionCopyRecord::new(id(1), 31, 37), SectionCopyRecord::new(id(0), 90, 8)];
        let deletions =
            [(0, 2, 4), (1, 0, 2), (1, 6, 4)].map(|(of, start, len)| SectionDeletion::new(id(of), start, len));
        let symtab_slots = [SymbolSlot::new(SymbolId::from_u32(0), SymbolTableId::from_u32(1))];
        let dynsym_slots = [SymbolSlot::new(SymbolId::from_u32(1), DynamicSymbolId::from_u32(1))];
        let plan = PatchBlobPlan::new(PatchBlobInputs {
            fingerprint: &fingerprint,
            jobs: &jobs,
            deletions: &deletions,
            symtab_slots: &symtab_slots,
            dynsym_slots: &dynsym_slots,
            fde_slots: &[],
            incremental: true,
            data: &data,
            has_dynsym: true,
            symtab_off: 41,
            dynsym_off: 43,
            opaque: false,
        })
        .unwrap();
        let mut blob = vec![0; plan.encoded_len()];
        plan.encode_into(&mut blob).unwrap();
        let (records, whole) = (Records::read(&blob).unwrap(), decode_patch_blob(&blob).unwrap());
        assert_eq!(records.jobs().count(), whole.jobs.len());
        for (section, offset, size) in records.jobs() {
            assert_eq!(whole.jobs[&SectionId::from_usize_unchecked(section)], (offset, size));
        }
        for section in 0..count {
            let index = section as usize;
            let rows = records.relocations(index).unwrap().as_flattened();
            assert_eq!(rows, whole.relocation_snapshot(id(section)).unwrap().bytes);
            assert_eq!(records.deleted(index), whole.deletions.get(&id(section)).cloned().unwrap_or_default());
            assert_eq!(records.relocated(index), fingerprint.secs[index].relocated);
        }
        assert_eq!(records.relocations(1).unwrap().len(), 2);
        assert!(records.apart(), "section 2's are not kept");
        assert!(Records::read(&blob[..blob.len() / 2]).is_none());
    }
}
