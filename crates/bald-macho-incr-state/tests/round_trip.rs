use bald_macho_incr_slots_state::{local_slots, objc_slots, selector_refs};
use bald_macho_incr_state::ImportKind;
use bald_macho_incr_state::{
    AtomState, GlobalState, ImportState, IncrState, ObjectState, SectionState, StateView, key,
};

fn sample() -> IncrState {
    IncrState {
        optional_dylibs: vec![1, 3],
        left_out_dylibs: Vec::new(),
        uuid: [3; 16],
        strings_used: 0,
        object_bytes: 0,
        has_weak_exports: true,
        has_weak_dylib_exports: true,
        has_weak_rust_dylib_exports: true,
        sections: vec![SectionState {
            segname: "__TEXT".into(),
            sectname: "__text".into(),
            flags: 0x8000_0400,
            align_pow2: 4,
            addr: 0x1_0000_4000,
            offset: 0x4000,
            size: 0x8000,
            cursor: 0x100,
        }],
        globals: vec![GlobalState {
            name: "_main".into(),
            addr: 0x1_0000_4000,
            definer: bald_id::NonMaxU32::new(0),
            flags: GlobalState::SEEN_OUTSIDE | GlobalState::LTO,
        }],
        imports: vec![ImportState {
            name: "_printf".into(),
            kind: ImportKind::Ordinary {
                ordinal: 1,
                weak: false,
                weak_definition: true,
                held: false,
                stub: Some(0x1_0000_c000),
            },
            got: None,
            tlv: None,
        }],
        local_symbol_slots: local_slots::LocalSlots::default(),
        local_got: vec![("_local".into(), 0x1_0001_0000)],
        objects: vec![ObjectState {
            commons: 0x123456789abcdef0,
            name: "main.o".into(),
            dead_refs: Vec::new(),
            weak_refs: Vec::new(),
            selector_refs: Default::default(),
            refs: vec!["_main".into(), "_absent".into(), "_printf".into()],
            weak_copies: vec![("_main".into(), true), ("_absent".into(), false)],
            tentative: Vec::new(),
            atoms: vec![AtomState {
                section_attrs: 0x8000_0400,
                key: key(b"_main"),
                addr: 0x1_0000_4000,
                size: 0x40,
                slot: 0x80,
                out_sec: 0,
                pinned: true,
                shared: false,
                end_label: false,
            }],
        }],
    }
}

#[test]
fn placed_records_match_reencoding_and_check_their_shape() {
    bald_test_support_par::par(|par| {
        let mut state = sample();
        let bytes = state.encode(par);
        let view = StateView::parse(par, &bytes).unwrap();
        state.uuid = [8; 16];
        state.strings_used = 128;
        state.sections[0].cursor += 256;
        state.globals[0].flags |= GlobalState::THUNK;
        let atom = &mut state.objects[0].atoms[0];
        atom.addr += 256;
        atom.slot = 256;
        atom.size = 200;
        atom.end_label = true;
        let expected = state.encode(par);
        let mut globals = [(0, state.globals.remove(0))];
        let mut objects = [(0, state.objects.remove(0).atoms)];
        let encode = |globals: &[_], objects: &[_]| {
            view.encode_placements(par, state.uuid, state.strings_used, &[state.sections[0].cursor], globals, objects)
        };
        assert_eq!(encode(&globals, &objects).unwrap(), expected);
        globals[0].1.definer = None;
        assert!(encode(&globals, &objects).is_none());
        globals[0].1.definer = bald_id::NonMaxU32::new(0);
        globals[0].1.flags ^= GlobalState::WEAK;
        assert!(encode(&globals, &objects).is_none());
        globals[0].1.flags ^= GlobalState::WEAK;
        objects[0].1[0].out_sec = 1;
        assert!(encode(&globals, &objects).is_none());
        objects[0].1.clear();
        assert!(encode(&globals, &objects).is_none());
    });
}

#[test]
fn overlapping_placement_tables_and_atom_runs_fail_even_with_valid_checksums() {
    bald_test_support_par::par(|par| {
        let mut state = sample();
        state.objects.push(sample().objects.remove(0));
        let bytes = state.encode(par);
        let (records, _) = bald_macho_incr_state::ObjectNames::records(&bytes).unwrap();
        for at in [48 + 5 * 16, records + 64 + 8] {
            let mut bad = bytes.clone();
            bad[at..at + 4].fill(0);
            let (body, sum) = bad.split_at_mut(bytes.len() - 16);
            let hash = |data: &[u8]| twox_hash::XxHash3_128::oneshot(data).to_le_bytes();
            sum.copy_from_slice(&hash(&hash(body)));
            assert!(StateView::parse(par, &bad).is_none());
        }
    });
}

#[test]
fn states_round_trip_and_reject_truncation() {
    let mut state = sample();
    state.local_symbol_slots.push(local_slots::LocalSlot { object: 0, slot: 0x1000 });
    state.local_symbol_slots.push(local_slots::LocalSlot { object: 0, slot: 0x2000 });
    state.local_symbol_slots.push(local_slots::LocalSlot { object: 0, slot: 0x2008 });
    assert_eq!(state.local_symbol_slots.len(), 2, "adjacent same-owner cells share one run");
    let bytes = bald_test_support_par::par(|par| state.encode(par));
    let view = bald_test_support_par::par(|par| StateView::parse(par, &bytes)).unwrap();
    let refreshed = bald_test_support_par::par(|par| view.encode_with_uuid(par, [9; 16]));
    let next = bald_test_support_par::par(|par| StateView::parse(par, &refreshed)).unwrap();
    assert_eq!(next.uuid, [9; 16]);
    assert_eq!(&refreshed[..8], &bytes[..8]);
    assert_eq!(&refreshed[24..refreshed.len() - 16], &bytes[24..bytes.len() - 16]);
    assert_eq!(bald_test_support_par::par(|par| next.encode_with_uuid(par, view.uuid)), bytes);
    assert!(view.has_weak_dylib_exports);
    assert!(view.has_weak_exports);
    assert!(view.has_lto_definitions);
    assert!(view.global("_main").unwrap().flags & GlobalState::LTO != 0);
    assert!(view.import("_printf").unwrap().weak_definition());
    assert!(!view.import("_printf").unwrap().weak());
    assert_eq!(view.object_commons(0), 0x123456789abcdef0);
    assert_eq!(view.optional_dylibs().collect::<Vec<_>>(), [1, 3]);
    assert_eq!(view.uuid, [3; 16]);
    assert_eq!(view.section(0).sectname, "__text");
    assert_eq!(view.section(0).cursor, 0x100);
    assert_eq!(view.global("_main").unwrap().addr, 0x1_0000_4000);
    assert!(view.global("_absent").is_none());
    assert_eq!(view.import("_printf").unwrap().stub(), Some(0x1_0000_c000));
    assert_eq!(view.local_got().collect::<Vec<_>>(), [("_local", 0x1_0001_0000)]);
    assert_eq!(view.object_name(0), "main.o");
    let atom = view.atoms(0).next().unwrap();
    assert_eq!(atom.section_attrs, 0x8000_0400);
    assert!(atom.pinned && atom.slot == 0x80 && atom.key == key(b"_main"));
    assert_eq!(view.refs(0).collect::<Vec<_>>(), [view.global_index("_main").unwrap()]);
    assert_eq!(view.import_refs(0).collect::<Vec<_>>(), [0]);
    assert_eq!(view.import_users(0), 1);
    assert_eq!(view.strong_import_users(0), 1);
    assert_eq!(view.section(0).align_pow2, 4);
    assert_eq!(
        view.local_symbol_slots().map(|slot| (slot.object, slot.slot)).collect::<Vec<_>>(),
        [(0, 0x1000), (0, 0x2000), (0, 0x2008)]
    );
    assert!(!view.has_weak_import_refs);
    assert_eq!(view.import_ref_strengths(0).collect::<Vec<_>>(), [(0, false)]);
    state.objects[0].weak_refs.push("_printf".into());
    let weak_bytes = bald_test_support_par::par(|par| state.encode(par));
    let weak_view = bald_test_support_par::par(|par| StateView::parse(par, &weak_bytes)).unwrap();
    assert!(weak_view.has_weak_import_refs);
    assert!(weak_view.has_weak_dylib_exports);
    assert_eq!(weak_view.import_users(0), 1);
    assert_eq!(weak_view.strong_import_users(0), 0);
    assert_eq!(weak_view.import_ref_strengths(0).collect::<Vec<_>>(), [(0, true)]);
    assert_eq!(view.weak_copies(0).collect::<Vec<_>>(), [(0, true)]);
    assert_eq!(view.weak_copy_counts(0), (1, 0));
    for cut in 0..bytes.len() {
        assert!(bald_test_support_par::par(|par| StateView::parse(par, &bytes[..cut])).is_none());
    }
    state.objects[0].weak_refs.clear();
    state.objects[0].selector_refs = selector_refs::SelectorRefs::from_values(std::iter::once(0x2000));
    state.imports[0].kind = ImportKind::Selector(objc_slots::ObjcSlot {
        stub: 0x2000,
        selref: 0x3000,
        string: 0x4000,
        span: 16,
        users: bald_macho_incr_slots_state::objc_slots::Users::selectors(1),
    });
    let selector_bytes = bald_test_support_par::par(|par| state.encode(par));
    let selectors = bald_test_support_par::par(|par| StateView::parse(par, &selector_bytes)).unwrap();
    let slot = selectors.objc_slots().next().unwrap();
    assert_eq!(
        (slot.stub, slot.selref, slot.string, slot.span, slot.users.packed()),
        (0x2000, 0x3000, 0x4000, 16, 1 + (1u64 << 32))
    );
    assert_eq!(selectors.selector_refs(0).collect::<Vec<_>>(), [0x2000]);
    let before = bald_test_support_par::par(|par| state.encode(par));
    let held = selectors.import_at(0);
    state.imports[0].kind = held.kind;
    state.objects[0].selector_refs = selector_refs::SelectorRefs::copy_from(selectors.encoded_selector_refs(0));
    assert_eq!(bald_test_support_par::par(|par| state.encode(par,)), before, "retained selector metadata is stable");
    assert_eq!(selector_bytes.len(), bytes.len() + 8, "selector metadata uses the existing import row");
    assert!(selectors.encoded_selector_refs(1).is_empty(), "new objects have no prior selector dependencies");
    // Any flipped bit is caught, not read as another state.
    for at in 0..bytes.len() {
        let mut flipped = bytes.clone();
        flipped[at] ^= 0x10;
        assert!(bald_test_support_par::par(|par| StateView::parse(par, &flipped)).is_none(), "byte {at}");
    }
}

#[test]
fn placement_edits_seal_fields_on_and_across_chunk_boundaries() {
    use bald_macho_incr_slots_state::seal::{CHUNK, checksum, chunks, seal, seal_with};
    bald_test_support_par::par(|par| {
        let bytes = vec![3; 3 * CHUNK + 89];
        let sums = chunks(par, &bytes);
        assert!(seal_with(par, &bytes, Vec::new(), &sums[..1]).is_none());
        for fields in [
            Vec::new(),
            vec![(CHUNK - 1, vec![7, 8]), (2 * CHUNK, vec![4; CHUNK])],
            vec![(3 * CHUNK + 88, vec![10]), (15, vec![0; 3 * CHUNK])],
            vec![(CHUNK - 16, vec![12; 16]), (CHUNK, vec![14; 12])],
        ] {
            let mut expected = bytes.clone();
            for (at, field) in &fields {
                expected[*at..*at + field.len()].copy_from_slice(field);
            }
            let edits = seal(par, &bytes, fields.clone()).unwrap();
            assert!(seal_with(par, &bytes, fields, &sums).unwrap() == edits);
            assert!(edits.is_sorted_by_key(|&(at, _)| at));
            let (at, sum) = edits.last().unwrap();
            assert_eq!(*at, bytes.len());
            assert_eq!(*sum, checksum(par, &expected));
        }
        for bad in
            [vec![(usize::MAX, vec![1])], vec![(bytes.len() - 1, vec![2; 2])], vec![(4, vec![5; 2]), (3, vec![4; 2])]]
        {
            assert!(seal(par, &bytes, bad).is_none());
        }
    });
}

#[test]
fn same_length_renames_merge_adjacent_names_and_match_a_fresh_encoding() {
    bald_test_support_par::par(|par| {
        let mut state = sample();
        for name in ["unit0.o", "unit1.o", "same.o", "unit2.o"] {
            let mut object = sample().objects.remove(0);
            object.name = name.to_owned();
            state.objects.push(object);
        }
        let bytes = state.encode(par);
        let view = StateView::parse(par, &bytes).unwrap();
        let rename = |name: &str| name.strip_prefix("unit").map(|suffix| format!("next{suffix}"));
        let fields = view.rename_fields(par, [9; 16], rename).unwrap();
        assert_eq!(fields.iter().map(|(_, bytes)| bytes.len()).collect::<Vec<_>>(), [16, 14, 7, 16]);
        state.uuid = [9; 16];
        for object in &mut state.objects {
            if let Some(new) = rename(&object.name) {
                object.name = new;
            }
        }
        assert_eq!(view.encode_renamed(par, state.uuid, rename).unwrap(), state.encode(par));
        assert!(view.rename_fields(par, [0; 16], |name| Some(format!("{name}.new"))).is_none());
    });
}

#[test]
fn mapped_refresh_reuses_only_chunks_verified_for_this_image() {
    use bald_macho_incr_slots_state::seal::CHUNK;
    use bald_macho_incr_state::{MappedState, ObjectNames};

    let mapping = |bytes: &[u8]| {
        let mut map = memmap2::MmapMut::map_anon(bytes.len()).unwrap();
        map.copy_from_slice(bytes);
        map.make_read_only().unwrap()
    };
    bald_test_support_par::par(|par| {
        let mut state = sample();
        // Keep one whole chunk between the UUID and a name spanning two chunks.
        let (start, _) = ObjectNames::names_span(&state.encode(par)).unwrap();
        state.local_got[0].0.push_str(&"s".repeat(3 * CHUNK - start - 2));
        let mut bytes = state.encode(par);
        assert_eq!(ObjectNames::names_span(&bytes), Some((3 * CHUNK - 2, 6)));
        let map = MappedState::parse(par, mapping(&bytes)).unwrap();
        let first = map.view();
        assert_eq!(first.uuid, state.uuid);
        let view = map.view();
        state.uuid = [8; 16];
        state.objects[0].name = "next.o".into();
        let renamed = view.encode_renamed(par, state.uuid, |_| Some("next.o".into())).unwrap();
        assert!(renamed == state.encode(par));

        // Edits are proposals. A second one still describes the original mapping.
        state.objects[0].name = "main.o".into();
        state.sections[0].cursor += 16;
        let placed = view.encode_placements(par, state.uuid, 0, &[state.sections[0].cursor], &[], &[]).unwrap();
        assert!(placed == state.encode(par));
        assert!(map.into_inner()[..] == bytes[..]);

        bytes[CHUNK + 4] ^= 1;
        assert!(MappedState::parse(par, mapping(&bytes)).is_none());
    });
}
