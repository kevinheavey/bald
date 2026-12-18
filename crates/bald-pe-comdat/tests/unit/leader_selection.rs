#[test]
fn leader_selection_checks_both_wire_and_supplied_roles() {
    let bytes = object_bytes(b"leader", 0, &[1]);
    let object = CoffObject::parse("zero", &bytes).unwrap();
    let roles = comdat_info(&object).unwrap();
    assert!(
        matches!(roles[0], Some(Comdat::Leader { selection, .. }) if selection.wire() == IMAGE_COMDAT_SELECT_LARGEST)
    );
    for raw in [8, u8::MAX] {
        let bytes = object_bytes(b"leader", raw, &[1]);
        let bad = CoffObject::parse("bad", &bytes).unwrap();
        let Err(error) = comdat_info(&bad) else { panic!("accepted selection {raw}") };
        assert!(error.to_string().contains(&format!("unsupported selection {raw}")));
    }
    for raw in 0..=u8::MAX {
        let wire = match raw {
            0 => Some(IMAGE_COMDAT_SELECT_LARGEST),
            1..=4 | 6 | 7 => Some(raw),
            _ => None,
        };
        assert_eq!(LeaderMode::decode(raw).map(LeaderMode::wire), wire);
    }
    assert_eq!(LeaderMode::AUTO_RTFM_ANY.wire(), IMAGE_COMDAT_SELECT_ANY);
    assert!(LeaderMode::AUTO_RTFM_ANY.is_any());
    assert!(!LeaderMode::AUTO_RTFM_ANY.content_sensitive());
}

#[test]
fn ordinary_any_skips_section_and_symbol_reads() {
    let mut first = ComdatWinner {
        input: InputSectionRef::from_indices_unchecked(0, 0),
        selection: LeaderSelection::Any,
        autortfm: false,
        mixed: false,
    };
    let next = ComdatWinner { input: InputSectionRef::from_indices_unchecked(1, 0), ..first };
    merge_comdat(&mut first, next, &[], &[], false, false).unwrap();
    assert_eq!(first.input.object().index(), 0);
}

#[test]
fn only_tagged_any_wins_a_pure_any_tie() {
    bald_test_support_par::par(|par| {
        let bytes = object_bytes(b"tagged", IMAGE_COMDAT_SELECT_ANY, &[1]);
        let objects = ["plain", "tagged"].map(|name| CoffObject::parse(name, &bytes).unwrap());
        let mut roles: Vec<_> = objects.iter().map(|o| comdat_info(o).unwrap()).collect();
        roles[1][0] = Some(Comdat::Leader { key: b"tagged", selection: LeaderMode::AUTO_RTFM_ANY });
        assert!(select_comdats(par, &objects, &roles, false, None).unwrap()[1][0]);
        assert!(select_comdats(par, &objects, &roles, true, None).unwrap()[0][0]);
    });
}

#[test]
fn any_duplicates_still_allow_later_largest_promotion() {
    bald_test_support_par::par(|par| {
        let any = IMAGE_COMDAT_SELECT_ANY;
        let largest = IMAGE_COMDAT_SELECT_LARGEST;
        for (cases, winner) in [
            (vec![(any, 7), (any, 9), (largest, 8)], 2),
            (vec![(any, 1), (0, 2)], 1),
            (vec![(0, 1), (any, 2)], 1),
            (vec![(any, 4), (largest, 1), (any, 3)], 0),
            (vec![(any, 1), (largest, 2), (any, 3)], 2),
            (vec![(largest, 4), (any, 2), (any, 3)], 0),
        ] {
            let bytes: Vec<_> =
                cases.iter().map(|&(selection, size)| object_bytes(b"mixed", selection, &vec![0x90; size])).collect();
            let objects: Vec<_> = bytes
                .iter()
                .enumerate()
                .map(|(i, bytes)| CoffObject::parse(format!("mixed-{i}"), bytes).unwrap())
                .collect();
            let roles: Vec<_> = objects.iter().map(|o| comdat_info(o).unwrap()).collect();
            let kept = select_comdats(par, &objects, &roles, false, None).unwrap();
            assert_eq!(kept.iter().position(|sections| sections[0]), Some(winner));
            assert_eq!(kept.iter().filter(|sections| sections[0]).count(), 1);
        }
    })
}

#[test]
fn gnu_newest_keeps_first() {
    bald_test_support_par::par(|par| {
        let bytes = [object_bytes(b"newest", 7, &[1]), object_bytes(b"newest", 7, &[2, 3])];
        let objects: Vec<_> = bytes.iter().map(|b| CoffObject::parse("newest", b).unwrap()).collect();
        let roles: Vec<_> = objects.iter().map(|o| comdat_info(o).unwrap()).collect();
        let mut warnings = Vec::new();
        let kept = select_comdats_gnu(par, &objects, &roles, None, &mut warnings).unwrap();
        assert!(kept[0][0]);
        assert!(!kept[1][0]);
        assert!(warnings.is_empty());
        assert!(select_comdats(par, &objects, &roles, false, None).is_err());
    })
}

#[test]
fn msvc_codegen_ties_are_distinct_from_native_lld_and_follow_the_winning_policy() {
    bald_test_support_par::par(|par| {
        let any = IMAGE_COMDAT_SELECT_ANY;
        let largest = IMAGE_COMDAT_SELECT_LARGEST;
        for (cases, generated, winner) in [
            (vec![(any, 4), (largest, 4)], 0, 1),
            (vec![(any, 8), (largest, 4)], 0, 0),
            (vec![(largest, 4), (any, 8)], 1, 1),
            // Native vftables compete first. C2 can supply either
            // LARGEST (/GR) or ANY (/GR-) even at the same input slot.
            (vec![(largest, 4), (any, 8), (any, 12)], 0, 0),
            (vec![(largest, 4), (any, 8), (largest, 8)], 0, 2),
            (vec![(largest, 4), (largest, 4)], 0, 1),
            (vec![(largest, 4), (largest, 4), (any, 8)], 0, 0),
            (vec![(any, 4), (largest, 4), (any, 8)], 0, 0),
            (vec![(largest, 4), (any, 4), (any, 8)], 1, 1),
            (vec![(any, 4), (any, 8)], 0, 0),
            (vec![(any, 4), (any, 8)], 1, 1),
            (vec![(largest, 4), (7, 4)], 1, 0),
        ] {
            let bytes: Vec<_> = cases.iter().map(|&(rule, n)| object_bytes(b"data", rule, &vec![1; n])).collect();
            let objects: Vec<_> = bytes.iter().map(|b| CoffObject::parse("in.obj", b).unwrap()).collect();
            let mut roles: Vec<_> = objects.iter().map(|o| comdat_info(o).unwrap()).collect();
            let (kept, _) = select_with_displaced(par, &objects, &mut roles, false, Some(generated), None).unwrap();
            for (i, (flags, info)) in kept.iter().zip(&roles).enumerate() {
                assert_eq!(flags[0] && matches!(info[0], Some(Comdat::Leader { .. })), i == winner, "{cases:?}");
            }
        }

        let bytes = [object_bytes(b"data", 7, &[1]), object_bytes(b"data", 7, &[2])];
        let objects: Vec<_> = bytes.iter().map(|b| CoffObject::parse("new.obj", b).unwrap()).collect();
        let mut info: Vec<_> = objects.iter().map(|o| comdat_info(o).unwrap()).collect();
        assert!(select_with_displaced(par, &objects[..1], &mut info[..1], false, Some(1), None).is_err());
        assert!(select_with_displaced(par, &objects[..1], &mut info[..1], false, Some(0), None).is_ok());
        assert!(select_with_displaced(par, &objects, &mut info, false, Some(0), None).is_err());
        assert!(select_with_displaced(par, &objects[..1], &mut info[..1], false, None, None).is_err());
    });
}
