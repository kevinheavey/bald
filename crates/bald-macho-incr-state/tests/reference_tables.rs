mod fixture;

use bald_macho_incr_slots_state::objc_slots::ObjcSlot;
use bald_macho_incr_state::ImportKind;
use bald_macho_incr_state::{GlobalState, ImportState, IncrState, ObjectNames, ObjectState, StateView};

#[test]
fn reading_only_the_uuid_checks_table_extents_and_refresh_checks_individual_names() {
    let uuid = [7; 16];
    bald_test_support_par::par(|par| {
        let mut state = fixture::state(uuid);
        state.objects.push(fixture::object("é.o"));
        let bytes = state.encode(par);
        assert_eq!(ObjectNames::uuid(&bytes), Some(uuid));
        assert_eq!(ObjectNames::read(&bytes).unwrap().names, ["é.o"]);
        let (names, len) = ObjectNames::names_span(&bytes).unwrap();
        assert_eq!(&bytes[names..names + len], "é.o".as_bytes());
        for at in [0, 48 + 4 * 16, 56 + 4 * 16, 48 + 14 * 16, 56 + 14 * 16] {
            let mut bad = bytes.clone();
            bad[at..at + 8].fill(0xff);
            assert!(ObjectNames::uuid(&bad).is_none());
            assert!(ObjectNames::read(&bad).is_none());
        }
        let (at, _) = ObjectNames::records(&bytes).unwrap();
        for len in [1u32, u32::MAX] {
            let mut bad = bytes.clone();
            bad[at + 4..at + 8].copy_from_slice(&len.to_le_bytes());
            // Make the state pass its checksum. A name split inside a code
            // point or reaching past the pool must still prevent reuse.
            let (body, sum) = bad.split_at_mut(bytes.len() - 16);
            let hash = |data: &[u8]| twox_hash::XxHash3_128::oneshot(data).to_le_bytes();
            sum.copy_from_slice(&hash(&hash(body)));
            assert_eq!(ObjectNames::uuid(&bad), Some(uuid));
            assert!(ObjectNames::read(&bad).is_none());
            assert!(StateView::parse(par, &bad).is_none());
            assert!(StateView::restamp(par, &bad, uuid, [9; 16]).is_none());
        }
    });
}

#[test]
fn restamping_validates_the_whole_state_and_matches_encoding_across_chunk_boundaries() {
    let (old, new) = ([7; 16], [11; 16]);
    bald_test_support_par::par(|par| {
        let mut state = fixture::state(old);
        state.objects.push(fixture::object(""));
        let fixed = state.encode(par).len() - 16;
        let chunk = 4 << 20;
        for size in [fixed + 5, chunk - 1, chunk, chunk + 1, 2 * chunk + 71] {
            state.objects[0].name = "x".repeat(size - fixed);
            let mut bytes = state.encode(par);
            assert_eq!(bytes.len(), size + 16);
            let expected = StateView::parse(par, &bytes).unwrap().encode_with_uuid(par, new);
            assert!(StateView::restamp(par, &bytes, new, old).is_none());
            assert!(StateView::restamp(par, &bytes[..size], old, new).is_none());
            bytes[size - 1] ^= 1;
            assert!(StateView::restamp(par, &bytes, old, new).is_none());
            bytes[size - 1] ^= 1;
            let writes = StateView::restamp(par, &bytes, old, new).unwrap();
            assert_eq!(writes.map(|(at, _)| at), [8, size as u64]);
            for (at, field) in writes {
                bytes[at as usize..][..field.len()].copy_from_slice(&field);
            }
            assert!(bytes == expected);
        }
    });
}

fn object(name: &str, refs: &[&str], weak: &[&str]) -> ObjectState {
    ObjectState {
        refs: refs.iter().map(|s| (*s).into()).collect(),
        weak_refs: weak.iter().map(|s| (*s).into()).collect(),
        weak_copies: vec![("_a".into(), true), ("_z".into(), false)],
        ..fixture::object(name)
    }
}
fn import(name: &str) -> ImportState {
    ImportState {
        name: name.into(),
        kind: ImportKind::Ordinary { ordinal: 1, weak: true, weak_definition: false, held: false, stub: Some(16) },
        got: Some(32),
        tlv: None,
    }
}
#[test]
fn reference_runs_keep_legacy_bytes_order_duplicates_and_weak_flags() {
    let mut selector = import("_selector");
    selector.kind = ImportKind::Selector(ObjcSlot {
        stub: 16,
        selref: 32,
        string: 48,
        span: 16,
        users: bald_macho_incr_slots_state::objc_slots::Users::unpack(1),
    });
    let state = IncrState {
        optional_dylibs: vec![1],
        left_out_dylibs: Vec::new(),
        strings_used: 7,
        object_bytes: 4096,
        globals: [("_z", 0), ("_a", 1), ("_é", u32::MAX)]
            .into_iter()
            .map(|(name, definer)| GlobalState {
                name: name.into(),
                addr: 123,
                definer: bald_id::NonMaxU32::new(definer),
                flags: 1,
            })
            .collect(),
        imports: vec![import("_weak"), selector, import("_strong")],
        objects: vec![
            object(
                "mixed.o",
                &["_z", "_weak", "_absent", "_a", "_selector", "_z", "_strong", "_weak", "_é"],
                &["_weak"],
            ),
            object("empty.o", &[], &[]),
            object("imports.o", &["_strong", "_weak", "_strong"], &[]),
            object("globals-é.o", &["_é", "_a"], &[]),
            object("missing.o", &["_absent", "_selector"], &["_selector"]),
        ],
        ..fixture::state([9; 16])
    };
    let encoded = bald_test_support_par::par(|par| state.encode(par));
    // An independent oracle for the table layout.
    assert_eq!(encoded, include_bytes!("reference-state.bin"));
    let view = bald_test_support_par::par(|par| StateView::parse(par, &encoded)).unwrap();
    assert_eq!(view.refs(0).collect::<Vec<_>>(), [1, 0, 1, 2]);
    assert_eq!(view.import_ref_strengths(0).collect::<Vec<_>>(), [(2, true), (1, false), (2, true)]);
    assert_eq!(view.import_ref_strengths(2).collect::<Vec<_>>(), [(1, false), (2, false), (1, false)]);
    assert_eq!(view.refs(3).collect::<Vec<_>>(), [2, 0]);
    for i in [1, 2, 4] {
        assert_eq!(view.refs(i).count(), 0);
    }
    for i in [1, 3, 4] {
        assert_eq!(view.import_refs(i).count(), 0);
    }
    assert!(view.has_weak_import_refs);
    assert_eq!((view.import_users(1), view.strong_import_users(1)), (3, 3));
    assert_eq!((view.import_users(2), view.strong_import_users(2)), (3, 1));
}

#[test]
fn colliding_spellings_keep_the_original_definition_order_and_last_reference() {
    let globals =
        (0..100).map(|addr| GlobalState { name: format!("_g{}", addr % 7), addr, definer: None, flags: 0 }).collect();
    let state = IncrState { globals, objects: vec![object("user.o", &["_g1"], &[])], ..fixture::state([2; 16]) };
    let mut before: Vec<_> = state.globals.iter().collect();
    before.sort_unstable_by(|left, right| left.name.cmp(&right.name));
    let encoded = bald_test_support_par::par(|par| state.encode(par));
    let view = bald_test_support_par::par(|par| StateView::parse(par, &encoded)).unwrap();
    for (index, definition) in before.iter().enumerate() {
        assert_eq!(view.global_at(index).addr, definition.addr);
    }
    let last = before.iter().rposition(|definition| definition.name == "_g1").unwrap();
    assert_eq!(view.refs(0).collect::<Vec<_>>(), [last]);
}

#[test]
fn a_reference_to_both_a_global_and_an_import_keeps_both_sets_of_flags() {
    let long = "_rust".repeat(80);
    let mut both = object("both.o", &["_both", &long], &["_both"]);
    both.dead_refs.push("_both".into());
    both.tentative.push("_both".into());
    both.weak_copies.push(("_both".into(), true));
    let state = IncrState {
        globals: [long.clone(), "_both".into()]
            .into_iter()
            .map(|name| GlobalState { name, addr: 9, definer: None, flags: 0 })
            .collect(),
        imports: vec![import("_both")],
        objects: vec![both, object("empty.o", &[], &[]), object("live.o", &["_both"], &[])],
        ..fixture::state([2; 16])
    };
    let encoded = bald_test_support_par::par(|par| state.encode(par));
    let view = bald_test_support_par::par(|par| StateView::parse(par, &encoded)).unwrap();
    let index = view.global_index("_both").unwrap();
    assert_eq!(view.live_refs(0).collect::<Vec<_>>(), [view.global_index(&long).unwrap()]);
    assert_eq!(view.dead_refs(0).collect::<Vec<_>>(), [index]);
    assert_eq!(view.tentative(0).collect::<Vec<_>>(), [index]);
    assert_eq!(view.weak_copies(0).collect::<Vec<_>>(), [(index, true)]);
    assert_eq!(view.import_declarations(0).collect::<Vec<_>>(), [(0, true, false)]);
    assert_eq!(view.import_declarations(2).collect::<Vec<_>>(), [(0, false, true)]);
    assert_eq!((view.users(index), view.live_users(index)), (2, 1));
    assert_eq!((view.import_users(0), view.strong_import_users(0)), (1, 1));
}

#[test]
fn dead_declarations_keep_strength_without_counting_as_live_users() {
    let mut dead = object("dead.o", &["_hook"], &[]);
    dead.dead_refs.push("_hook".into());
    let state = IncrState {
        imports: vec![import("_hook")],
        objects: vec![dead, object("weak.o", &["_hook"], &["_hook"])],
        ..fixture::state([1; 16])
    };
    let bytes = bald_test_support_par::par(|par| state.encode(par));
    let view = bald_test_support_par::par(|par| StateView::parse(par, &bytes)).unwrap();
    assert_eq!(view.import_refs(0).count(), 0);
    assert_eq!(view.dead_import_refs(0).collect::<Vec<_>>(), [0]);
    assert_eq!(view.import_ref_strengths(0).collect::<Vec<_>>(), [(0, false)]);
    assert_eq!(view.import_refs(1).collect::<Vec<_>>(), [0]);
    assert_eq!((view.import_users(0), view.strong_import_users(0)), (1, 1));
}

#[test]
fn dead_global_references_count_as_users_but_not_live_users() {
    let mut dead = object("dead.o", &["_g", "_h"], &[]);
    dead.dead_refs.push("_g".into());
    let global = |name: &str| GlobalState { name: name.into(), addr: 0, definer: bald_id::NonMaxU32::new(1), flags: 1 };
    let state = IncrState {
        globals: vec![global("_g"), global("_h")],
        objects: vec![dead, object("live.o", &["_h"], &[])],
        ..fixture::state([1; 16])
    };
    let bytes = bald_test_support_par::par(|par| state.encode(par));
    let view = bald_test_support_par::par(|par| StateView::parse(par, &bytes)).unwrap();
    assert_eq!(view.refs(0).collect::<Vec<_>>(), [0, 1]);
    assert_eq!(view.live_refs(0).collect::<Vec<_>>(), [1]);
    assert_eq!((view.users(0), view.live_users(0)), (1, 0));
    assert_eq!((view.users(1), view.live_users(1)), (2, 2));
}

#[test]
fn tentative_references_are_marked_and_flag_their_global() {
    let mut tentative = object("tentative.o", &["_g", "_h"], &[]);
    tentative.tentative.push("_h".into());
    tentative.dead_refs.push("_h".into());
    // A flag no object bears out any more goes.
    let global = |name: &str| GlobalState {
        name: name.into(),
        addr: 0,
        definer: bald_id::NonMaxU32::new(1),
        flags: GlobalState::TENTATIVE,
    };
    let state = IncrState {
        globals: vec![global("_g"), global("_h")],
        objects: vec![tentative, object("other.o", &["_h"], &[])],
        ..fixture::state([1; 16])
    };
    let bytes = bald_test_support_par::par(|par| state.encode(par));
    let view = bald_test_support_par::par(|par| StateView::parse(par, &bytes)).unwrap();
    assert_eq!(view.refs(0).collect::<Vec<_>>(), [0, 1]);
    assert_eq!(view.live_refs(0).collect::<Vec<_>>(), [0]);
    assert_eq!(view.dead_refs(0).collect::<Vec<_>>(), [1]);
    assert_eq!(view.tentative(0).collect::<Vec<_>>(), [1]);
    assert_eq!(view.tentative(1).count(), 0);
    assert_eq!([0, 1].map(|index| view.global_at(index).flags), [0, GlobalState::TENTATIVE]);
}
