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
    merge_comdat(&mut first, next, &[], &[], false).unwrap();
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
