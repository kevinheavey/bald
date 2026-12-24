//! The tables of a patch blob, as a link writes them and reads them back.
use bald_binary_read::endian::{ByteOrder, Le};
use bald_elf_types::Arch;
use bald_input_cache_fingerprint::{PatchBlobInputs, PatchBlobPlan, decode_patch_blob};
use bald_input_cache_types::patch_header::PATCH_BLOB_HEADER_LEN;
use bald_input_cache_types::{SectionCopyRecord, SectionDeletion, SymbolSlot};
use bald_input_fingerprint::{FileSpan, Fingerprint, RelaRecords, SecFp, SectionCheck};
use bald_input_types::{SectionId, SymbolId, SymbolTableId};

#[test]
fn patch_blob_plan_couples_validation_size_and_encoding() {
    let make = |arch| Fingerprint {
        size_relocations: false,
        branch_hash: 59,
        aggregate_hash: 53,
        tls_shape: 67,
        notes: 73,
        arch,
        shdr_hash: 11,
        strtab_hash: 13,
        masked_symtab_hash: 17,
        symtab_idx: Some(SectionId::from_u32(1)),
        sym_sizes: vec![19],
        eh: None,
        secs: vec![SecFp {
            sechash: 23,
            winhash: 29,
            eligible: true,
            pad: false,
            executable: false,
            body: FileSpan { offset: 0, len: 3 },
            rela: Some(RelaRecords::File(FileSpan { offset: 1, len: 3 })),
            alloc: true,
            relocated: true,
            check: SectionCheck::Hashed,
        }],
        patch_windows: None,
        window_proofs: Vec::new(),
        rela_target: vec![None],
    };
    let (fingerprint, riscv) = (make(Arch::X86_64), make(Arch::Riscv64));
    let data = [0, 1, 2, 3, 4];
    let jobs = [SectionCopyRecord::new(SectionId::from_u32(0), 31, 37)];
    let symtab_slots = [SymbolSlot::new(SymbolId::from_u32(0), SymbolTableId::from_u32(1))];
    let input = PatchBlobInputs {
        fingerprint: &fingerprint,
        jobs: &jobs,
        deletions: &[],
        symtab_slots: &symtab_slots,
        dynsym_slots: &[],
        fde_slots: &[],
        incremental: true,
        data: &data,
        has_dynsym: false,
        symtab_off: 41,
        dynsym_off: 0,
        opaque: false,
    };
    let plan = PatchBlobPlan::new(input).unwrap();
    let mut short = vec![0; plan.encoded_len() - 1];
    assert!(plan.encode_into(&mut short).is_none());
    let mut exact = vec![0; plan.encoded_len()];
    plan.encode_into(&mut exact).unwrap();
    let decoded = decode_patch_blob(&exact).unwrap();
    assert_eq!(decoded.shdr_hash, fingerprint.shdr_hash);
    // A corrupt job naming a section the object lacks is no cache.
    // Eight tables come before the jobs, each of one row and eight bytes.
    let job = PATCH_BLOB_HEADER_LEN + 8 * 8;
    assert_eq!(exact[job + 8..job + 16], 31u64.to_le_bytes());
    let mut corrupt = exact.clone();
    Le::put_at(&mut corrupt, job, 1u32);
    assert!(decode_patch_blob(&corrupt).is_none());
    assert_eq!(decoded.relocation_snapshot(SectionId::from_u32(0)).unwrap().bytes, &data[1..4]);

    // The repair offsets count only stored entries, independently for the
    // two hashes. Three stored sizes also exercise the alignment gap.
    let mut mixed = make(Arch::X86_64);
    for check in [SectionCheck::Ignored, SectionCheck::Output, SectionCheck::Aggregate, SectionCheck::Hashed] {
        let mut section = make(Arch::X86_64).secs.pop().unwrap();
        section.check = check;
        section.relocated = check == SectionCheck::Output;
        section.rela = None;
        mixed.secs.push(section);
        mixed.rela_target.push(None);
    }
    let plan = PatchBlobPlan::new(PatchBlobInputs { fingerprint: &mixed, incremental: false, ..input }).unwrap();
    let mut blob = vec![0; plan.encoded_len()];
    plan.encode_into(&mut blob).unwrap();
    let decoded = decode_patch_blob(&blob).unwrap();
    assert_eq!(decoded.sizes, [3, 0, 3, 0, 3]);
    assert_eq!(decoded.sechash, [23, 0, 0, 0, 23]);
    assert_eq!(decoded.winhash, [29, 0, 29, 0, 0]);
    let offsets = |index| decoded.hash_field_offsets(SectionId::from_u32(index)).unwrap();
    // Behind the flags and three sizes, each padded: two section hashes, then two window hashes.
    let hashes = PATCH_BLOB_HEADER_LEN + 8 + 16;
    assert_eq!(offsets(4).section, Some(hashes + 8));
    assert_eq!(offsets(2).relocation_window, Some(hashes + 16 + 8));
    assert!(offsets(2).section.is_none() && offsets(4).relocation_window.is_none());
    for end in 0..blob.len() {
        assert!(decode_patch_blob(&blob[..end]).is_none(), "accepted truncation at {end}");
    }

    let out_of_bounds = PatchBlobInputs { data: &data[..2], ..input };
    assert!(PatchBlobPlan::new(out_of_bounds).is_none());

    // riscv64 blobs carry the section's relaxation deletions.
    let section = SectionId::from_u32(0);
    let deletions = [(4, 4), (9, 2)].map(|(at, n)| SectionDeletion::new(section, at, n));
    let plan = PatchBlobPlan::new(PatchBlobInputs { fingerprint: &riscv, deletions: &deletions, ..input }).unwrap();
    let mut blob = vec![0; plan.encoded_len()];
    plan.encode_into(&mut blob).unwrap();
    let decoded = decode_patch_blob(&blob).unwrap();
    assert_eq!(decoded.deletions[&section], [(4, 4), (9, 2)]);
    assert_eq!(decoded.relocation_snapshot(section).unwrap().bytes, &data[1..4]);

    // A section that is not loaded (debug information) keeps no records:
    // no patch reads them, and they are most of a debug build's cache.
    let mut unloaded = make(Arch::X86_64);
    unloaded.secs[0].alloc = false;
    let plan = PatchBlobPlan::new(PatchBlobInputs { fingerprint: &unloaded, ..input }).unwrap();
    assert!(plan.encoded_len() < exact.len());
    let mut blob = vec![0; plan.encoded_len()];
    plan.encode_into(&mut blob).unwrap();
    assert!(decode_patch_blob(&blob).unwrap().relocation_snapshot(section).unwrap().bytes.is_empty());
}
