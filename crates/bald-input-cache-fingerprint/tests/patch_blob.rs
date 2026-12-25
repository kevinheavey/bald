use bald_binary_read::endian::{ByteOrder, Le};
use bald_elf_types::Arch;
use bald_input_cache_fingerprint::{PatchBlobInputs, PatchBlobPlan, decode_patch_blob, geometry};
use bald_input_cache_types::FdeOutputSlot;
use bald_input_cache_types::patch_header::{PATCH_BLOB_HEADER_LEN, PatchArch, PatchBlobHeader, PatchSymtab};
use bald_input_fingerprint::{EhFp, FdeRec, Fingerprint, SectionCheck};
use bald_input_types::SectionId;

#[test]
fn patch_blob_header_round_trips_typed_fields() {
    let header = PatchBlobHeader {
        section_count: 7,
        job_count: 3,
        shdr_hash: 11,
        strtab_hash: 13,
        incremental: true,
        has_window_proofs: false,
        has_dynsym: true,
        arch: PatchArch::Aarch64,
        symtab_idx: PatchSymtab::for_section(Some(SectionId::from_u32(2))).unwrap(),
        symbol_size_count: 17,
        symtab_slot_count: 19,
        out_symtab_off: 23,
        dynsym_slot_count: 29,
        masked_symtab_hash: 31,
        eh_struct_hash: 37,
        eh_shndx: Some(SectionId::from_u32(5)),
        fde_count: 41,
        out_dynsym_off: 43,
        aggregate_hash: 47,
        branch_hash: 53,
        tls_shape: 61,
        notes: 71,
    };
    let bytes = header.encode();
    assert_eq!(bytes.len(), PATCH_BLOB_HEADER_LEN);
    assert_eq!(PatchBlobHeader::decode(&bytes), Some(header));
    let flagged = PatchBlobHeader { has_window_proofs: true, ..header };
    assert_eq!(PatchBlobHeader::decode(&flagged.encode()), Some(flagged));
    let mut unknown_mode = bytes;
    unknown_mode[24] |= 0x80;
    assert_eq!(PatchBlobHeader::decode(&unknown_mode), None);

    let mut corrupt = bytes;
    corrupt[25] = 0;
    assert_eq!(PatchBlobHeader::decode(&corrupt), None);
}

#[test]
fn patch_blob_modes_match_the_sparse_columns_or_reject_the_row() {
    // Two hashed neighbors surround a row with arbitrary flag bits.
    // Give illegal modes the shape of an ignored row. All the reads
    // would still fit if the decoder silently defaulted to Hashed.
    for flag in 0..=u8::MAX {
        let mode = flag & 56;
        let sized = matches!(mode, 0 | 8);
        let hashed = mode == 0;
        let relocated = flag & 4 != 0;
        let mut blob = vec![0; PATCH_BLOB_HEADER_LEN + 8];
        Le::put_at(&mut blob, 0, 3u32);
        blob[25] = (PatchArch::X86_64 as u8) << 1;
        blob[PATCH_BLOB_HEADER_LEN + 1] = flag;
        for size in [Some(11u32), sized.then_some(22), Some(33)].into_iter().flatten() {
            blob.extend_from_slice(&size.to_le_bytes());
        }
        blob.resize(blob.len().next_multiple_of(8), 0);
        let start = blob.len();
        for hash in [Some(41u64), hashed.then_some(42), Some(43), relocated.then_some(44)].into_iter().flatten() {
            blob.extend_from_slice(&hash.to_le_bytes());
        }
        // The symbol slots that follow, read alone too.
        let mut slotted = blob.clone();
        Le::put_at(&mut slotted, 32, 2u32);
        [3u32, 70, 1, 60].iter().for_each(|word| slotted.extend_from_slice(&word.to_le_bytes()));
        let slots = geometry::symtab_slots(&slotted).map(Iterator::collect::<Vec<_>>);
        assert_eq!(slots, matches!(mode, 0 | 8 | 16 | 32).then(|| vec![(3, 70), (1, 60)]));
        if let Some(whole) = decode_patch_blob(&slotted) {
            let mut whole: Vec<_> = whole.sym_slots.iter().map(|(input, output)| (input.get(), output.get())).collect();
            whole.sort_unstable();
            assert_eq!(whole, [(1, 60), (3, 70)]);
        }
        assert!(geometry::symtab_slots(&slotted[..slotted.len() - 1]).is_none());
        let result = decode_patch_blob(&blob);
        if !matches!(mode, 0 | 8 | 16 | 32) {
            assert!(result.is_none(), "accepted conflicting mode in {flag:#x}");
            continue;
        }
        let decoded = result.unwrap();
        let expected = match mode {
            0 => SectionCheck::Hashed,
            8 => SectionCheck::Output,
            16 => SectionCheck::Ignored,
            32 => SectionCheck::Aggregate,
            _ => unreachable!(),
        };
        assert_eq!(decoded.check(SectionId::from_u32(1)), expected);
        assert_eq!(decoded.sizes, [11, if sized { 22 } else { 0 }, 33]);
        assert_eq!(decoded.sechash, [41, if hashed { 42 } else { 0 }, 43]);
        assert_eq!(decoded.winhash, [0, if relocated { 44 } else { 0 }, 0]);
        let fields = |i| decoded.hash_field_offsets(SectionId::from_u32(i)).unwrap();
        assert_eq!(fields(0).section, Some(start));
        assert_eq!(fields(1).section, hashed.then_some(start + 8));
        assert_eq!(fields(1).relocation_window, relocated.then_some(blob.len() - 8));
        assert_eq!(fields(2).section, Some(start + if hashed { 16 } else { 8 }));
    }
}

#[test]
fn patch_blob_decoder_rejects_overflowing_table_counts() {
    let mut blob = vec![0u8; 80];
    Le::put_at::<u32>(&mut blob, 0, u32::MAX);
    assert!(decode_patch_blob(&blob).is_none());
}

#[test]
fn fde_placement_matches_fresh_encoding_and_first_slot_lookup() {
    let mut fp = Fingerprint {
        arch: Arch::X86_64,
        size_relocations: false,
        branch_hash: 0,
        shdr_hash: 0,
        strtab_hash: 0,
        masked_symtab_hash: 0,
        symtab_idx: None,
        sym_sizes: vec![],
        eh: None,
        secs: vec![],
        patch_windows: None,
        window_proofs: vec![],
        rela_target: vec![],
        aggregate_hash: 0,
        tls_shape: 0,
        notes: 0,
    };
    let slots: Vec<_> = [1, 1, 3, 5, 6, 8, 9, 12, 14, 15, 16, 18]
        .into_iter()
        .enumerate()
        .map(|(i, at)| FdeOutputSlot::new(at, bald_address_domains::FileOffset::new(100 + i as u64)))
        .collect();
    let mut reversed = slots.clone();
    reversed.reverse();
    for count in [1, 8, 9, 18] {
        fp.eh = Some(EhFp {
            shndx: SectionId::from_u32(0),
            struct_hash: 42,
            fdes: [1, 1, 2, 9, 12, 19, 1, 0, 16, 18, 19, 3, 4, 6, 8, 9, 14, 17]
                .into_iter()
                .take(count)
                .map(|in_off| FdeRec { in_off, len: 24 })
                .collect(),
        });
        let encode = |fde_slots: &[FdeOutputSlot]| {
            let plan = PatchBlobPlan::new(PatchBlobInputs {
                fingerprint: &fp,
                jobs: &[],
                deletions: &[],
                symtab_slots: &[],
                dynsym_slots: &[],
                fde_slots,
                incremental: true,
                data: &[],
                has_dynsym: false,
                symtab_off: 0,
                dynsym_off: 0,
                opaque: false,
            })
            .unwrap();
            let mut bytes = vec![0; plan.encoded_len()];
            plan.encode_into(&mut bytes).unwrap();
            bytes
        };
        let old = encode(&[]);
        for slots in [&slots, &reversed] {
            for len in [0, 1, 8, 9, slots.len()] {
                let fde_slots = &slots[..len];
                let placement = geometry::Placement {
                    jobs: &[],
                    symtab_slots: &[],
                    dynsym_slots: &[],
                    fde_slots,
                    has_dynsym: false,
                    symtab_off: 0,
                    dynsym_off: 0,
                };
                let mut updated = vec![0; old.len()];
                geometry::write_placement(&old, &placement, &mut updated).unwrap();
                assert_eq!(updated, encode(fde_slots));
                let decoded = decode_patch_blob(&updated).unwrap();
                assert_eq!(decoded.fdes.len(), count);
                for (f, original) in decoded.fdes.iter().zip(&fp.eh.as_ref().unwrap().fdes) {
                    assert_eq!((f.in_off, f.len), (original.in_off, original.len));
                    let expected = fde_slots.iter().find(|s| s.input_offset == original.in_off);
                    assert_eq!(f.out_off, expected.map(|s| s.output_offset.get()));
                }
            }
        }
    }
}
