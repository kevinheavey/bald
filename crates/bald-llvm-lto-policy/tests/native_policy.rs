use bald_lto_request::decode::SymbolPolicy;
// Exercise policy without LLVM so winner and visibility rules stay reviewable.
use bald_llvm_lto_policy::{native, resolution};
use bald_lto_request::decode::{DecodedModule, Symbols};
use native::{File, Group, Mode, Symbol, plan, same_code};
use std::collections::BTreeMap;

fn symbol(name: &'static [u8], flags: u32, size: u64, comdat: i64) -> Symbol<'static> {
    Symbol { name: name.into(), flags, common_size: size, comdat }
}
fn group(name: &'static [u8], flags: u32) -> Group<'static> {
    Group { name: name.into(), flags }
}
fn module(symbols: Symbols<'static>) -> [DecodedModule<'static>; 1] {
    [DecodedModule { identifier: b"input", symbols }]
}
fn file(symbols: Vec<Symbol<'static>>) -> File<'static> {
    File { groups: vec![], symbols }
}
fn resolutions(
    files: &[File<'_>],
    probe: bool,
    native: &[&[u8]],
    visible: &[&[u8]],
    interposable: &[&[u8]],
) -> anyhow::Result<Vec<Vec<u8>>> {
    let mut result = vec![vec![]; files.len()];
    plan(
        if probe { Mode::Probe } else { Mode::Coff },
        files,
        SymbolPolicy { native, visible, interposable },
        false,
        |kind, module, bytes| {
            assert_eq!(kind, 2);
            result[module] = bytes.to_vec();
        },
    )?;
    Ok(result)
}
#[test]
fn strong_weak_common_and_undefined_winners() {
    let files = [
        file(vec![symbol(b"strong", 2, 0, -1), symbol(b"common", 4, 4, -1), symbol(b"missing", 1, 0, -1)]),
        file(vec![symbol(b"strong", 0, 0, -1), symbol(b"common", 4, 8, -1)]),
    ];
    assert_eq!(resolutions(&files, false, &[], &[], &[]).unwrap(), [vec![4, 4, 0], vec![5, 5]]);
    let duplicate = [file(vec![symbol(b"x", 0, 0, -1)]), file(vec![symbol(b"x", 0, 0, -1)])];
    assert!(
        resolutions(&duplicate, false, &[], &[], &[]).unwrap_err().to_string().contains("duplicate LLVM symbol: x")
    );
}
#[test]
fn a_strong_definition_clashes_with_a_comdat_of_its_name() {
    let comdat = |leader, name| File { groups: vec![group(leader, 0)], symbols: vec![symbol(name, 2 | 16, 0, 0)] };
    let strong = || file(vec![symbol(b"x", 0, 0, -1)]);
    for files in [[strong(), comdat(b"x", b"x")], [comdat(b"x", b"x"), strong()]] {
        let error = resolutions(&files, false, &[], &[], &[]).unwrap_err().to_string();
        assert!(error.contains("duplicate LLVM symbol: x"), "{error}");
        plan(Mode::NativePrevailing, &files, SymbolPolicy::default(), false, |_, _, _| {}).unwrap();
    }
    // A weak associate, and a weak definition outside any group, give way.
    resolutions(&[strong(), comdat(b"leader", b"x")], false, &[], &[], &[]).unwrap();
    resolutions(&[file(vec![symbol(b"x", 2 | 16, 0, -1)]), comdat(b"x", b"x")], false, &[], &[], &[]).unwrap();
}
#[test]
fn force_multiple_warns_and_keeps_the_first_strong_definition() {
    let files =
        [file(vec![symbol(b"x", 0, 0, -1)]), file(vec![symbol(b"x", 0, 0, -1)]), file(vec![symbol(b"x", 0, 0, -1)])];
    for mode in [Mode::Coff, Mode::Probe] {
        let mut events = Vec::new();
        plan(mode, &files, SymbolPolicy::default(), true, |kind, module, bytes| {
            events.push((kind, module, bytes.to_vec()));
        })
        .unwrap();
        let (winner, loser) = if mode == Mode::Coff { (5, 4) } else { (11, 10) };
        assert_eq!(
            events,
            vec![
                (3, 1, b"x".to_vec()),
                (3, 2, b"x".to_vec()),
                (2, 0, vec![winner]),
                (2, 1, vec![loser]),
                (2, 2, vec![loser]),
            ]
        );
        assert!(plan(mode, &files, SymbolPolicy::default(), false, |_, _, _| {}).is_err());
    }
}
#[test]
fn visibility_interposition_and_probes() {
    let files = [file(vec![
        symbol(b"native", 0, 0, -1),
        symbol(b"export", 0, 0, -1),
        symbol(b"dynamic", 0, 0, -1),
        symbol(b"used", 8, 0, -1),
    ])];
    assert_eq!(resolutions(&files, false, &[b"native"], &[b"export"], &[b"dynamic"]).unwrap(), [vec![3, 7, 1, 7]]);
    assert_eq!(resolutions(&files, true, &[], &[], &[]).unwrap(), [vec![11; 4]]);
}
#[test]
fn dependent_groups_are_probed_and_any_groups_keep_first() {
    let make = || File { groups: vec![group(b"any", 0), group(b"largest", 1), group(b"native", 0)], symbols: vec![] };
    let mut events = vec![];
    plan(
        Mode::SelectComdats,
        &[make(), make()],
        SymbolPolicy { native: &[b"native"], ..Default::default() },
        false,
        |kind, module, bytes| events.push((kind, module, bytes.to_vec())),
    )
    .unwrap();
    assert_eq!(events, vec![(0, 0, b"largest".to_vec()), (0, 0, b"native".to_vec()), (1, 1, b"any".to_vec())]);
}
#[test]
fn rejected_groups_and_unrelated_native_associates() {
    let make = |flags| File {
        groups: vec![group(b"leader", flags)],
        symbols: vec![symbol(b"leader", 0, 0, 0), symbol(b"associate", 0, 0, 0)],
    };
    let files = [make(2), make(0)];
    assert_eq!(resolutions(&files, false, &[b"leader"], &[], &[]).unwrap(), [vec![6, 4], vec![7, 5]]);
    assert_eq!(resolutions(&files, false, &[b"associate"], &[], &[]).unwrap(), [vec![4, 2], vec![5, 3]]);
}

#[test]
fn named_resolutions_follow_llvm_order_and_clear_undefined_prevailing() {
    let modules = module(Symbols::Named(BTreeMap::from([(b"first".as_slice(), 7), (b"second".as_slice(), 31)])));
    let files = [file(vec![symbol(b"second", 1, 0, -1), symbol(b"first", 0, 0, -1)])];
    assert_eq!(resolution::ordered(&modules, &files).unwrap(), [vec![30, 7]]);
}
#[test]
fn ordered_resolutions_validate_counts_and_preserve_other_bits() {
    let files = [file(vec![symbol(b"defined", 0, 0, -1), symbol(b"undefined", 1, 0, -1)])];
    for bits in [&[][..], &[7][..], &[7, 7, 7][..]] {
        let modules = module(Symbols::Ordered(bits));
        assert!(resolution::ordered(&modules, &files).unwrap_err().to_string().contains("resolution count"));
    }
    let modules = module(Symbols::Ordered(&[31, 31]));
    assert_eq!(resolution::ordered(&modules, &files).unwrap(), [vec![31, 30]]);
    assert!(resolution::ordered(&modules, &[]).unwrap_err().to_string().contains("module count"));
}
#[test]
fn missing_named_resolution_is_reported_before_compilation() {
    let modules = module(Symbols::Named(BTreeMap::new()));
    let files = [file(vec![symbol(b"missing", 0, 0, -1)])];
    assert_eq!(resolution::ordered(&modules, &files).unwrap_err().to_string(), "missing resolution for missing");
}

#[test]
fn coff_weak_any_keeps_last_ir_definition() {
    for flags in [2, 18] {
        let files = [file(vec![symbol(b"wf", flags, 0, -1)]), file(vec![symbol(b"wf", flags, 0, -1)])];
        let bits = resolutions(&files, false, &[], &[], &[]).unwrap();
        assert_eq!(bits, if flags == 18 { [vec![4], vec![5]] } else { [vec![5], vec![4]] });
    }
}

#[test]
fn coff_kept_comdat_definition_beats_ordinary_weak_in_both_orders() {
    for format in [0, 16] {
        for reverse in [false, true] {
            for probe in [false, true] {
                for rejected in [false, true] {
                    let comdat = File {
                        groups: vec![group(b"group", if rejected { 2 } else { 0 })],
                        symbols: vec![symbol(b"f", 2 | format, 0, 0)],
                    };
                    let weak = file(vec![symbol(b"f", 2 | format, 0, -1)]);
                    let files = if reverse { [weak, comdat] } else { [comdat, weak] };
                    let bits = resolutions(&files, probe, &[], &[], &[]).unwrap();
                    let comdat_at = usize::from(reverse);
                    let weak_at = usize::from(!reverse);
                    let winner = if rejected && !probe {
                        weak_at
                    } else if format == 16 {
                        comdat_at
                    } else {
                        0
                    };
                    assert_eq!(
                        bits[winner][0] & 1,
                        1,
                        "format={format} reverse={reverse} probe={probe} rejected={rejected}"
                    );
                    assert_eq!(bits[1 - winner][0] & 1, 0);
                }
            }
        }
    }
}

#[test]
fn selected_coff_groups_survive_without_preserving_unrelated_definitions() {
    let files = [File {
        groups: vec![group(b"chosen", 4), group(b"ordinary", 0)],
        symbols: vec![
            symbol(b"chosen", 18, 0, 0),
            symbol(b"associate", 16, 0, 0),
            symbol(b"ordinary", 18, 0, 1),
            symbol(b"unrelated", 16, 0, -1),
        ],
    }];
    assert_eq!(resolutions(&files, false, &[], &[], &[]).unwrap(), [vec![7, 7, 5, 5]]);
}

#[test]
fn modules_resolve_in_file_order_with_either_encoding() {
    let files = [
        file(vec![symbol(b"a", 1, 0, -1), symbol(b"b", 0, 0, -1)]),
        file(vec![symbol(b"b", 0, 0, -1), symbol(b"a", 1, 0, -1)]),
    ];
    for left in [false, true] {
        for right in [false, true] {
            let encode = |named: bool, keys: [&'static [u8]; 2], bits: &'static [u8; 2]| {
                if named {
                    Symbols::Named(BTreeMap::from([(keys[0], bits[0]), (keys[1], bits[1])]))
                } else {
                    Symbols::Ordered(bits)
                }
            };
            let modules = [
                DecodedModule { identifier: b"left", symbols: encode(left, [b"a", b"b"], &[7, 254]) },
                DecodedModule { identifier: b"right", symbols: encode(right, [b"b", b"a"], &[1, 253]) },
            ];
            assert_eq!(resolution::ordered(&modules, &files).unwrap(), [vec![6, 254], vec![1, 252]]);
        }
    }
}
#[test]
fn discarded_resolution_defaults_only_when_absent() {
    let missing = b"__bald_discarded_x".as_slice();
    let files = [file(vec![symbol(missing, 0, 0, -1)])];
    for supplied in [false, true] {
        let mut table = BTreeMap::new();
        if supplied {
            table.insert(missing, 3);
        }
        let modules = module(Symbols::Named(table));
        assert_eq!(resolution::ordered(&modules, &files).unwrap(), [vec![if supplied { 3 } else { 0 }]]);
    }
}

#[test]
fn only_the_visibility_of_undefined_names_leaves_the_code_the_same() {
    let files = [
        file(vec![symbol(b"defined", 0, 0, -1), symbol(b"missing", 1, 0, -1)]),
        file(vec![symbol(b"missing", 1, 0, -1), symbol(b"defined", 1, 0, -1)]),
    ];
    let before = resolutions(&files, false, &[], &[], &[]).unwrap();
    let after = |native: &[&[u8]], visible: &[&[u8]], interposable: &[&[u8]]| {
        let now = resolutions(&files, false, native, visible, interposable).unwrap();
        same_code(&files, &before, &now)
    };
    assert!(after(&[], &[], &[]));
    assert!(after(&[b"missing", b"other"], &[], &[]));
    assert!(after(&[], &[b"missing"], &[b"missing"]));
    assert!(!after(&[], &[b"defined"], &[]));
    assert!(!after(&[b"defined"], &[], &[]));
    assert!(!after(&[], &[], &[b"defined"]));
    // Its definition is in a group that another copy won: ask LLVM.
    assert!(!same_code(&files, &before, &[vec![5, 0], vec![0, 6]]));
    assert!(!same_code(&files, &before, &[vec![5, 0], vec![0]]));
    assert!(!same_code(&files, &before, &before[..1]));
}

#[test]
fn no_list_changes_the_resolutions_of_a_probe() {
    let files = [File {
        groups: vec![group(b"leader", 0)],
        symbols: vec![symbol(b"leader", 18, 0, 0), symbol(b"weak", 18, 0, -1), symbol(b"missing", 1, 0, -1)],
    }];
    let all: &[&[u8]] = &[b"leader", b"weak", b"missing"];
    let alone = resolutions(&files, true, &[], &[], &[]).unwrap();
    for mask in 0..8 {
        let list = |bit| if mask & bit != 0 { all } else { &[] };
        assert_eq!(resolutions(&files, true, list(1), list(2), list(4)).unwrap(), alone);
    }
}
