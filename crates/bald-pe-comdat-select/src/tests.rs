use super::*;
use bald_coff::SymbolNames as _;
use bald_coff_types::{
    IMAGE_COMDAT_SELECT_ANY, IMAGE_COMDAT_SELECT_ASSOCIATIVE, IMAGE_COMDAT_SELECT_EXACT_MATCH,
    IMAGE_COMDAT_SELECT_LARGEST, IMAGE_COMDAT_SELECT_SAME_SIZE, IMAGE_FILE_MACHINE_AMD64, IMAGE_SCN_LNK_COMDAT,
    IMAGE_SYM_CLASS_EXTERNAL,
};
use bald_pe_comdat::{LeaderMode, comdat_info};

fn object_bytes(leader: &[u8], selection: u8, body: &[u8]) -> Vec<u8> {
    // Put the external leader at symbol zero, before its section record,
    // and provide no external leader for the GNU .pdata$ fallback key.
    let table = 20 + 2 * 40 + body.len();
    let strings = table + 5 * 18;
    let string_bytes = if leader.len() > 8 { leader.len() + 1 } else { 0 };
    let mut bytes = vec![0; strings + 4 + string_bytes];
    bytes[100..table].copy_from_slice(body);
    Le::put_at(&mut bytes, 36, body.len() as u32);
    Le::put_at(&mut bytes, 40, 100u32);
    Le::put_at::<u16>(&mut bytes, 0, IMAGE_FILE_MACHINE_AMD64);
    Le::put_at(&mut bytes, 2, 2u16);
    Le::put_at(&mut bytes, 8, table as u32);
    Le::put_at(&mut bytes, 12, 5u32);
    for (section, name) in [b".text$a".as_slice(), b".pdata$x"].iter().enumerate() {
        let header = 20 + section * 40;
        bytes[header..header + name.len()].copy_from_slice(name);
        Le::put_at::<u32>(&mut bytes, header + 36, IMAGE_SCN_LNK_COMDAT);
        let record = table + (1 + section * 2) * 18;
        bytes[record..record + name.len()].copy_from_slice(name);
        Le::put_at(&mut bytes, record + 12, (section + 1) as u16);
        bytes[record + 16] = IMAGE_SYM_CLASS_STATIC;
        bytes[record + 17] = 1;
        bytes[record + 18 + 14] = if section == 0 { selection } else { IMAGE_COMDAT_SELECT_ANY };
    }
    if leader.len() <= 8 {
        bytes[table..table + leader.len()].copy_from_slice(leader);
    } else {
        Le::put_at(&mut bytes, table + 4, 4u32);
        bytes[strings + 4..strings + 4 + leader.len()].copy_from_slice(leader);
    }
    Le::put_at(&mut bytes, table + 12, 1u16);
    bytes[table + 16] = IMAGE_SYM_CLASS_EXTERNAL;
    Le::put_at(&mut bytes, strings, (4 + string_bytes) as u32);
    bytes
}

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
        let Some(Comdat::Leader { key, .. }) = roles[1][0] else { panic!("missing leader") };
        assert_eq!(key.name(&objects[1]), b"tagged");
        roles[1][0] = Some(Comdat::Leader { key, selection: LeaderMode::AUTO_RTFM_ANY });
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
            // A copy that stays keeps its own rule, and one that wins against
            // another rule has LARGEST from then on, as in LLD.
            (vec![(any, 2), (largest, 1), (any, 3)], 0),
            (vec![(largest, 1), (any, 2), (any, 3)], 2),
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
        let kept = select_comdats_gnu(par, &objects, &roles, None, None, &mut warnings).unwrap();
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
            let (kept, _) = select_with_displaced(
                par,
                &objects,
                &mut roles,
                None,
                (false, Some(MsvcCodegen::Combined(generated))),
                None,
            )
            .unwrap();
            for (i, (flags, info)) in kept.iter().zip(&roles).enumerate() {
                assert_eq!(flags[0] && matches!(info[0], Some(Comdat::Leader { .. })), i == winner, "{cases:?}");
            }
        }

        let bytes = [object_bytes(b"data", 7, &[1]), object_bytes(b"data", 7, &[2])];
        let objects: Vec<_> = bytes.iter().map(|b| CoffObject::parse("new.obj", b).unwrap()).collect();
        let mut info: Vec<_> = objects.iter().map(|o| comdat_info(o).unwrap()).collect();
        assert!(
            select_with_displaced(
                par,
                &objects[..1],
                &mut info[..1],
                None,
                (false, Some(MsvcCodegen::Combined(1))),
                None
            )
            .is_err()
        );
        assert!(
            select_with_displaced(
                par,
                &objects[..1],
                &mut info[..1],
                None,
                (false, Some(MsvcCodegen::Combined(0))),
                None
            )
            .is_ok()
        );
        assert!(
            select_with_displaced(par, &objects, &mut info, None, (false, Some(MsvcCodegen::Combined(0))), None)
                .is_err()
        );
        assert!(select_with_displaced(par, &objects[..1], &mut info[..1], None, (false, None), None).is_err());
    });
}

#[test]
fn mingw_merges_any_with_same_size_and_lld_link_refuses_it() {
    bald_test_support_par::par(|par| {
        let any = IMAGE_COMDAT_SELECT_ANY;
        let same = IMAGE_COMDAT_SELECT_SAME_SIZE;
        for cases in [[same, any, same], [any, same, same]] {
            let bytes: Vec<_> =
                cases.iter().map(|&selection| object_bytes(b"typeinfo", selection, &[0x90; 4])).collect();
            let objects: Vec<_> = bytes
                .iter()
                .enumerate()
                .map(|(i, bytes)| CoffObject::parse(format!("ti-{i}"), bytes).unwrap())
                .collect();
            let roles: Vec<_> = objects.iter().map(|o| comdat_info(o).unwrap()).collect();
            let kept = select_comdats(par, &objects, &roles, true, None).unwrap();
            assert_eq!(kept.iter().position(|sections| sections[0]), Some(0));
            let error = select_comdats(par, &objects, &roles, false, None).unwrap_err();
            assert!(error.to_string().contains("conflicting COMDAT selection"));
        }
    })
}

#[test]
fn per_file_keeps_object_order_and_uses_link_selection_rules() {
    bald_test_support_par::par(|par| {
        let any = IMAGE_COMDAT_SELECT_ANY;
        let largest = IMAGE_COMDAT_SELECT_LARGEST;
        for (cases, winner) in [
            (vec![(any, 4), (any, 8)], 0),
            (vec![(any, 8), (largest, 4)], 1),
            (vec![(largest, 4), (any, 4)], 0),
            (vec![(largest, 4), (any, 8), (any, 4)], 1),
            (vec![(7, 4)], 0),
        ] {
            let bytes: Vec<_> = cases.iter().map(|&(rule, n)| object_bytes(b"key", rule, &vec![0; n])).collect();
            let objects: Vec<_> = bytes.iter().map(|b| CoffObject::parse("in.obj", b).unwrap()).collect();
            let mut roles: Vec<_> = objects.iter().map(|o| comdat_info(o).unwrap()).collect();
            // A displaced leader may remain addressable by local names.
            let (kept, _) =
                select_with_displaced(par, &objects, &mut roles, None, (false, Some(MsvcCodegen::PerFile)), None)
                    .unwrap();
            assert_eq!(
                roles.iter().zip(&kept).position(|(r, k)| k[0] && matches!(r[0], Some(Comdat::Leader { .. }))),
                Some(winner)
            );
        }
    });
}

#[test]
fn msvc_checks_section_definition_checksums_without_growing_the_section_role() {
    assert_eq!(size_of::<Option<Comdat>>(), 12);
    fn input(rule: u8, data: &[u8], checksum: u32) -> Vec<u8> {
        let mut bytes = object_bytes(b"key", rule, data);
        let table = Le::get_at::<u32>(&bytes, 8) as usize;
        Le::put_at(&mut bytes, table + 2 * 18 + 8, checksum);
        bytes
    }
    bald_test_support_par::par(|par| {
        for rule in [IMAGE_COMDAT_SELECT_SAME_SIZE, IMAGE_COMDAT_SELECT_EXACT_MATCH] {
            for next in [rule, IMAGE_COMDAT_SELECT_LARGEST] {
                for (data, checksum, valid) in [(&[2, 3][..], 7, true), (&[1][..], 8, false)] {
                    let bytes = [input(rule, &[1], 7), input(next, data, checksum)];
                    let objects: Vec<_> = bytes.iter().map(|b| CoffObject::parse("in.obj", b).unwrap()).collect();
                    let mut roles: Vec<_> = objects.iter().map(|o| comdat_info(o).unwrap()).collect();
                    if next == rule {
                        // LLD compares sizes or contents, independent of checksum.
                        assert_ne!(select_comdats(par, &objects, &roles, false, None).is_ok(), valid);
                    }
                    for mode in [MsvcCodegen::Combined(1), MsvcCodegen::PerFile] {
                        let result = select_with_displaced(par, &objects, &mut roles, None, (false, Some(mode)), None);
                        if valid {
                            let (kept, _) = result.unwrap();
                            assert!(kept[0][0] && !kept[1][0]);
                        } else {
                            assert!(result.unwrap_err().to_string().contains("different checksums"));
                        }
                    }
                }
            }
        }
    });
}

#[test]
fn ordinary_coff_associative_parent_ignores_aux_padding() {
    let mut bytes = object_bytes(b"first", IMAGE_COMDAT_SELECT_ANY, &[]);
    let aux = 20 + 2 * 40 + 4 * 18;
    Le::put_at(&mut bytes, aux + 12, 1u16);
    bytes[aux + 14] = IMAGE_COMDAT_SELECT_ASSOCIATIVE;
    bytes[aux + 16..aux + 18].copy_from_slice(&[0xff, 0xff]);
    let object = CoffObject::parse("object".to_string(), &bytes).unwrap();
    let Some(Comdat::Associative { parent }) = comdat_info(&object).unwrap()[1] else {
        panic!("missing associative section")
    };
    assert_eq!(parent.index(), 0);
}

#[test]
fn nonadjacent_symbol_zero_and_section_keys_stay_object_local() {
    bald_test_support_par::par(|par| {
        let bytes = [
            object_bytes(b"first", IMAGE_COMDAT_SELECT_ANY, &[]),
            object_bytes(b"a_long_external_leader", IMAGE_COMDAT_SELECT_ANY, &[]),
            object_bytes(b"first", IMAGE_COMDAT_SELECT_ANY, &[]),
        ];
        let objects: Vec<_> = bytes
            .iter()
            .enumerate()
            .map(|(i, bytes)| CoffObject::parse(format!("object-{i}"), bytes).unwrap())
            .collect();
        let roles: Vec<_> = objects.iter().map(|o| comdat_info(o).unwrap()).collect();
        for (i, expected) in [b"first".as_slice(), b"a_long_external_leader", b"first"].iter().enumerate() {
            let Some(Comdat::Leader { key, .. }) = roles[i][0] else { panic!("missing symbol leader") };
            assert_eq!(key.name(&objects[i]), *expected);
            let Some(Comdat::Leader { key, .. }) = roles[i][1] else { panic!("missing section leader") };
            assert_eq!(key.name(&objects[i]), b".pdata$x");
        }
        assert_eq!(
            select_comdats(par, &objects, &roles, false, None).unwrap(),
            [vec![true, true], vec![true, false], vec![false, false]]
        );
    })
}

struct Table;
impl bald_coff::SymbolNames for Table {
    fn table(&self) -> u64 {
        1
    }
    fn count(&self) -> usize {
        2
    }
    // Not `other`: a table may lack a name.
    fn lookup(&self, name: &[u8]) -> Option<usize> {
        [&b"first"[..], b".pdata$x"].iter().position(|known| *known == name)
    }
    fn name(&self, id: usize) -> Option<&[u8]> {
        [&b"first"[..], b".pdata$x"].get(id).copied()
    }
}

#[test]
fn name_ids_choose_as_names_do() {
    bald_test_support_par::par(|par| {
        let kinds: Vec<(&[u8], u8, usize)> = [&b"first"[..], b"other"]
            .into_iter()
            .flat_map(|name| [(name, IMAGE_COMDAT_SELECT_ANY, 1), (name, IMAGE_COMDAT_SELECT_LARGEST, 2), (name, 0, 3)])
            .collect();
        for case in 0..kinds.len().pow(4) {
            let chosen: Vec<_> = (0..4).map(|at| kinds[case / kinds.len().pow(at) % kinds.len()]).collect();
            let bytes: Vec<_> =
                chosen.iter().map(|&(name, rule, size)| object_bytes(name, rule, &vec![0x90; size])).collect();
            let objects: Vec<_> = bytes.iter().map(|bytes| CoffObject::parse("ids", bytes).unwrap()).collect();
            let roles: Vec<_> = objects.iter().map(|object| comdat_info(object).unwrap()).collect();
            // Noted with its ID, noted without one, or not noted.
            let ids: Vec<Vec<_>> = (chosen.iter().enumerate())
                .map(|(at, &(name, ..))| match (at + case) % 3 {
                    0 => vec![(0, Table.lookup(name).map_or(u32::MAX, |id| id as u32))],
                    1 => vec![(0, u32::MAX)],
                    _ => Vec::new(),
                })
                .collect();
            let select = |leaders| {
                let mut roles = roles.clone();
                let (kept, displaced) =
                    select_with_displaced(par, &objects, &mut roles, leaders, (false, None), None).unwrap();
                let local: Vec<_> =
                    roles.iter().map(|roles| matches!(roles[0], Some(Comdat::LocalOnly { .. }))).collect();
                (kept, displaced, local)
            };
            assert_eq!(select(Some(Leaders { ids: &ids, names: &Table })), select(None), "{chosen:?} {ids:?}");
        }
    });
}
