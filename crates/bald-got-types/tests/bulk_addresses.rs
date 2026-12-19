use bald_elf_types::Arch;
use bald_got_key::{GotEntry, GotTarget};
use bald_got_types::{GotTable, M68kWidth};
use bald_input_types::{FileId, GlobalId, SectionRelocationId, SymbolId};

fn sample() -> Vec<GotEntry> {
    (0..64).map(|i| GotEntry::Addr(GotTarget::global(GlobalId::from_u32(i)))).collect()
}

#[test]
fn existing_dense_index_matches_flat_offsets_including_absent_globals() {
    let keys = sample();
    for arch in [Arch::X86, Arch::X86_64, Arch::Ppc64] {
        let mut table = GotTable::new(arch);
        table.reserve(&keys, 70);
        assert!(table.extend_global_addresses(&keys, |_| true));
        let flat = table.global_addr_offsets(70).unwrap();
        assert!(table.has_dense_global_addresses(70));
        assert!(!table.has_dense_global_addresses(71));
        for index in 0..=70 {
            let global = GlobalId::from_u32(index);
            assert_eq!(table.global_addr_offset(global, &flat), table.global_addr_offset(global, &[]));
        }
        let size = table.size;
        for limit in [u32::MAX as u64, u32::MAX as u64 + 1] {
            table.size = limit;
            assert!(!table.has_dense_global_addresses(70));
        }
        table.size = size;
        table.add(GotEntry::TlsLdIndex);
        assert!(table.has_dense_global_addresses(70));
        let mixed = table.global_addr_offsets(70).unwrap();
        for index in 0..70 {
            let global = GlobalId::from_u32(index);
            assert_eq!(table.global_addr_offset(global, &mixed), table.global_addr_offset(global, &[]));
        }
    }
    let mut sparse = GotTable::new(Arch::X86_64);
    sparse.add(keys[0]);
    assert!(!sparse.has_dense_global_addresses(70));
    let flat = sparse.global_addr_offsets(70).unwrap();
    assert_eq!(sparse.global_addr_offset(GlobalId::from_u32(0), &flat), Some(0));
    assert_eq!(sparse.global_addr_offset(GlobalId::from_u32(1), &flat), None);
}

#[test]
fn aligned_boundary_prefixes_preserve_zero_slots_and_missing_cells() {
    let keys = sample();
    for arch in [Arch::X86, Arch::X86_64] {
        let mut dense = GotTable::new(arch);
        let mut sparse = GotTable::new(arch);
        dense.reserve(&keys, keys.len() * 4);
        for table in [&mut dense, &mut sparse] {
            table.add(keys[0]);
            table.add(keys[63]);
        }
        assert_eq!(dense.get(&keys[0]), Some(&0));
        let end = !(dense.word - 1);
        let prefix = end - dense.size;
        dense.prepend(prefix);
        sparse.prepend(prefix);
        assert_eq!(dense.size, end);
        assert_eq!(dense.size, sparse.size);
        assert!(dense.entries == sparse.entries);
        assert_eq!(dense.get(&keys[0]), Some(&prefix));
        assert_eq!(dense.get(&keys[63]), Some(&(end - dense.word)));
        assert_eq!(dense.get(&keys[1]), None);
        assert_eq!(dense.get(&keys[0]), sparse.get(&keys[0]));
        assert_eq!(dense.get(&keys[63]), sparse.get(&keys[63]));
    }
}

#[test]
fn ppc32_header_reordering_preserves_dense_and_sparse_offsets() {
    let keys = sample();
    let mut dense = GotTable::new(Arch::Ppc32);
    let mut sparse = GotTable::new(Arch::Ppc32);
    dense.reserve(&keys, keys.len() * 4);
    for table in [&mut dense, &mut sparse] {
        table.size = 4;
        for &key in &keys {
            table.add(key);
        }
        table.arrange_ppc32();
    }
    assert_eq!(dense.size, sparse.size);
    assert_eq!(dense.ppc32_base, sparse.ppc32_base);
    assert!(dense.entries == sparse.entries);
    for key in &keys {
        assert_eq!(dense.get(key), sparse.get(key));
    }
    assert_eq!(dense.get(&GotEntry::Addr(GotTarget::global(GlobalId::from_u32(200)))), None);
}

#[test]
fn loader_offset_spans_validate_kind_binding_and_contiguous_offsets() {
    let target = GotTarget::Global(GlobalId::from_u32(3));
    let tp = GotEntry::TpOff(target);
    let mut got = GotTable::new(Arch::S390x);
    for entries in [
        vec![(tp, 24), (tp, 32)],
        vec![(tp, 24), (GotEntry::Addr(target), 32)],
        vec![(tp, 24), (tp, 40)],
        vec![(tp, 24), (tp, 24)],
    ] {
        got.entries = entries;
        assert_eq!(got.thread_offset_span(|_| true), (got.entries == [(tp, 24), (tp, 32)]).then_some((24, 2)));
        assert_eq!(got.thread_offset_span(|_| false), None);
    }
    got.entries = vec![(tp, u64::MAX - 7), (tp, 0)];
    assert_eq!(got.thread_offset_span(|_| true), Some((u64::MAX - 7, 2)));
}

#[test]
fn bulk_global_streams_match_scalar_slots_with_headers_duplicates_and_fallbacks() {
    let keys = sample();
    for arch in [Arch::X86, Arch::Aarch64, Arch::Ppc32] {
        let mut bulk = GotTable::new(arch);
        let mut scalar = GotTable::new(arch);
        for table in [&mut bulk, &mut scalar] {
            table.size = table.word * 3;
        }
        bulk.reserve(&keys, 80);
        for stream in [keys.clone(), keys.iter().rev().copied().collect(), vec![keys[3], keys[3], keys[0]]] {
            assert!(bulk.extend_global_addresses(&stream, |_| true));
            for key in stream {
                scalar.add(key);
            }
        }
        let rare = [GotEntry::TlsLdIndex, GotEntry::Addr(GotTarget::Local(FileId::from_u32(1), SymbolId::from_u32(2)))];
        let before = bulk.entries.clone();
        assert!(!bulk.extend_global_addresses(&rare, |_| true));
        assert!(bulk.entries == before);
        for table in [&mut bulk, &mut scalar] {
            for &key in &rare {
                table.add(key);
            }
            table.prepend(32);
        }
        assert_eq!(bulk.size, scalar.size);
        assert!(bulk.entries == scalar.entries);
        for key in keys.iter().chain(&rare) {
            assert_eq!(bulk.get(key), scalar.get(key));
        }
    }
}

#[test]
fn bulk_preflight_is_transactional_and_dense_offsets_keep_scalar_encoding() {
    let keys = sample();
    let mut table = GotTable::new(Arch::LoongArch64);
    table.reserve(&keys, 70);
    assert!(!table.extend_global_addresses(&keys, |id| id.get() != 63));
    assert!(table.entries.is_empty());
    assert_eq!(table.size, 0);
    assert!(keys.iter().all(|key| table.get(key).is_none()));
    assert!(table.extend_global_addresses(&keys, |_| true));
    let generic = table.global_addr_offsets(70).unwrap();
    table.no_relaxable_addresses = true;
    let dense = table.global_addr_offsets(70).unwrap();
    assert_eq!(dense, generic);
    table.prepend(32);
    let dense = table.global_addr_offsets(70).unwrap();
    table.no_relaxable_addresses = false;
    assert_eq!(dense, table.global_addr_offsets(70).unwrap());
    for (index, offset) in dense.iter().enumerate() {
        assert_eq!(offset.map(|offset| offset.get()), (index < 64).then_some(index as u32 * 8 + 32));
    }
}

#[test]
fn indexed_address_proof_keeps_manual_and_mixed_tables_conservative() {
    for local in [false, true] {
        let keys: Vec<_> = (0..64)
            .map(|i| {
                GotEntry::Addr(if local {
                    GotTarget::Local(FileId::from_u32(9), SymbolId::from_u32(i))
                } else {
                    GotTarget::Global(GlobalId::from_u32(i))
                })
            })
            .collect();
        let mut table = GotTable::new(Arch::Aarch64);
        table.reserve(&keys, 70);
        for &key in &keys {
            table.add(key);
        }
        assert!(!table.only_indexed_addresses());
        table.no_relaxable_addresses = true;
        assert!(table.only_indexed_addresses());
        table.prepend(24);
        assert!(table.only_indexed_addresses());
        if local {
            assert_eq!(table.global_addr_offsets(70).unwrap(), vec![None; 70]);
        }
        let target = GotTarget::Global(GlobalId::from_u32(0));
        for rare in [
            GotEntry::TpOff(target),
            GotEntry::TlsIndex(target),
            GotEntry::TlsLdIndex,
            GotEntry::TlsDesc(target),
            GotEntry::AuthAddr(target),
            GotEntry::AuthTlsDesc(target),
            GotEntry::Addr(GotTarget::Global(GlobalId::from_u32(1000))),
        ] {
            let mut mixed = table.clone();
            mixed.add(rare);
            assert!(!mixed.only_indexed_addresses());
        }
        let mut addended = table.clone();
        addended.add_address_at(
            GotEntry::AddrAt(FileId::from_u32(0), SectionRelocationId::from_usize_unchecked(2, 3)),
            target,
            17,
        );
        assert!(!addended.only_indexed_addresses());
        let mut manual = GotTable::new(Arch::Aarch64);
        manual.reserve(&keys, 70);
        manual.entries.push((GotEntry::TlsLdIndex, 0));
        assert!(!manual.only_indexed_addresses());
    }
}

#[test]
fn m68k_widths_keep_stable_offsets_in_both_directories() {
    use M68kWidth::{Byte, Long, Word};
    let keys = sample();
    assert_eq!(size_of::<M68kWidth>(), 1);
    for dense in [false, true] {
        for widths in [[Long, Byte, Word, Byte], [Long; 4]] {
            let mut table = GotTable::new(Arch::M68k);
            if dense {
                table.reserve(&keys, keys.len());
            }
            assert_eq!(table.has_dense_global_addresses(keys.len()), dense);
            for &key in &keys {
                table.add(key);
            }
            let calls = std::cell::Cell::new(0);
            table.arrange_m68k(|key| {
                let i = calls.get();
                assert!(key == keys[i]);
                calls.set(i + 1);
                widths[i % 4]
            });
            assert_eq!(calls.get(), keys.len());
            let mut indices: Vec<_> = (0..keys.len()).collect();
            indices.sort_by_key(|&i| widths[i % 4]);
            for (slot, i) in indices.into_iter().enumerate() {
                let offset = slot as u64 * 4;
                assert!(table.entries[slot] == (keys[i], offset));
                assert_eq!(table.get(&keys[i]), Some(&offset));
            }
        }
    }
}

#[test]
fn panicking_m68k_classifier_leaves_the_entire_table_untouched() {
    let keys = sample();
    for dense in [false, true] {
        let mut table = GotTable::new(Arch::M68k);
        if dense {
            table.reserve(&keys, keys.len());
        }
        for &key in &keys {
            table.add(key);
        }
        let before = table.entries.clone();
        let invalid = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            table.arrange_m68k(|key| {
                if key == keys[0] {
                    M68kWidth::Long
                } else if key == keys[63] {
                    panic!("classification failed")
                } else {
                    M68kWidth::Byte
                }
            });
        }));
        assert!(invalid.is_err());
        assert!(table.entries == before);
        for (key, offset) in before {
            assert_eq!(table.get(&key), Some(&offset));
        }
    }
}

#[test]
fn global_target_reservation_matches_entry_samples_and_scalar_fallback() {
    assert!(size_of::<GlobalId>() < size_of::<GotEntry>());
    for count in [63, 64, 65] {
        for globals in [count, 4 * count, 4 * count + 1] {
            for populated in [false, true] {
                let ids: Vec<_> = (0..count).map(|i| GlobalId::from_usize_unchecked(i % 61)).collect();
                let entry = |id| GotEntry::Addr(GotTarget::Global(id));
                let keys: Vec<_> = ids.iter().copied().map(entry).collect();
                let mut scalar = GotTable::new(Arch::X86_64);
                if populated {
                    scalar.add(keys[1]);
                }
                let mut batch = scalar.clone();
                if count >= 64 {
                    scalar.reserve(&keys, globals);
                }
                batch.reserve_global_targets(&ids, globals);
                assert_eq!(batch.has_dense_global_addresses(globals), scalar.has_dense_global_addresses(globals));
                if !batch.extend_global_targets(ids.iter().copied(), |_| true) {
                    for &id in &ids {
                        batch.add(entry(id));
                    }
                }
                for &key in &keys {
                    scalar.add(key);
                }
                assert!(batch.entries == scalar.entries);
                assert_eq!(batch.size, scalar.size);
                for key in keys {
                    assert_eq!(batch.get(&key), scalar.get(&key));
                }
            }
        }
    }
}
