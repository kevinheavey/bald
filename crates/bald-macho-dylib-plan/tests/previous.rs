use bald_macho_core::DylibUse;
use bald_macho_dylib::MachoDylib;
use bald_macho_dylib_plan::{Plan, fulfil_previous, plan_with_previous, strip, unused};
use bald_macho_names::{NameId, NameTable};
use bald_macho_types::PreviousDylib;

fn library(name: &str, exports: &[&[u8]]) -> MachoDylib {
    MachoDylib {
        install_name: name.into(),
        exports: exports.iter().map(|name| name.to_vec()).collect(),
        own_exports: exports.len(),
        ..Default::default()
    }
}

fn strip_unused(plan: &mut Plan, names: &NameTable, imports: &[NameId]) {
    let unused = unused(plan.dylibs.len(), imports.iter().copied(), &plan.import_ordinal);
    fulfil_previous(&plan.previous, imports.iter().copied(), &plan.import_ordinal, names, &mut plan.uses);
    strip(&unused, false, &mut plan.dylibs, &mut plan.uses, &mut plan.import_ordinal, &mut Default::default());
}

#[test]
fn previous_provider_fulfils_only_a_referenced_explicit_input_after_deduplication() {
    for imported in [false, true] {
        for needed in [false, true] {
            let mut names = NameTable::default();
            let mut plan = plan_with_previous(
                vec![library("/original", &[]), library("/original", &[]), library("/previous", &[b"_x"])],
                &[
                    DylibUse { needed, ..Default::default() },
                    DylibUse::default(),
                    DylibUse { autolinked: true, reexport_parent: Some(0), ..Default::default() },
                ],
                (&[], &[], &[]),
                &mut names,
                (&[PreviousDylib { provider: 2, parent: 1, symbols: vec![b"_x".to_vec()] }], &[]),
            );
            let imports: Vec<_> = imported.then(|| names.find(b"_x").unwrap()).into_iter().collect();
            strip_unused(&mut plan, &names, &imports);
            let expected: &[&str] = match (imported, needed) {
                (false, _) => &["/original"],
                (true, false) => &["/previous"],
                (true, true) => &["/original", "/previous"],
            };
            assert_eq!(plan.dylibs.iter().map(|library| library.install_name.as_str()).collect::<Vec<_>>(), expected);
            if imported {
                assert_eq!(plan.import_ordinal[&names.find(b"_x").unwrap()].raw(), if needed { 2 } else { 1 });
            }
        }
    }
}

#[test]
fn unrelated_import_from_the_same_install_name_keeps_original_explicit_library() {
    let mut names = NameTable::default();
    let mut plan = plan_with_previous(
        vec![library("/original", &[]), library("/prior", &[b"_other"]), library("/prior", &[b"_moved"])],
        &[DylibUse::default(), DylibUse::default(), DylibUse { autolinked: true, ..Default::default() }],
        (&[], &[], &[]),
        &mut names,
        (&[PreviousDylib { provider: 2, parent: 0, symbols: vec![b"_moved".to_vec()] }], &[]),
    );
    let imports = [names.find(b"_other").unwrap()];
    strip_unused(&mut plan, &names, &imports);
    assert_eq!(plan.dylibs.len(), 2);
    assert_eq!(plan.dylibs[0].install_name, "/original");
}

#[test]
fn direct_export_with_the_same_name_can_win_over_a_previous_provider() {
    for prior_first in [false, true] {
        let parent = usize::from(prior_first);
        let mut libraries = vec![library("/original", &[]), library("/prior", &[b"_value"])];
        if prior_first {
            libraries.swap(0, 1);
        }
        libraries.push(library("/prior", &[b"_value"]));
        let mut names = NameTable::default();
        let mut plan = plan_with_previous(
            libraries,
            &[
                DylibUse::default(),
                DylibUse::default(),
                DylibUse { autolinked: true, reexport_parent: Some(parent), ..Default::default() },
            ],
            (&[], &[], &[]),
            &mut names,
            (&[PreviousDylib { provider: 2, parent, symbols: vec![b"_value".to_vec()] }], &[]),
        );
        let imports = [names.find(b"_value").unwrap()];
        strip_unused(&mut plan, &names, &imports);
        assert_eq!(plan.dylibs.len(), if prior_first { 2 } else { 1 });
    }
}

#[test]
fn duplicate_compaction_preserves_the_winning_parent_and_transitive_weak_uses() {
    for parent in [0, 1] {
        let mut libs = vec![library("/outer", &[]), library("/other", &[])];
        if parent == 1 {
            libs.swap(0, 1);
        }
        let mut weak = library("/provider", &[b"_value"]);
        weak.weak_exports.push(b"_value".to_vec());
        libs.extend([library("/outer", &[]), weak, library("/deep", &[]), library("/provider", &[b"_value"])]);
        let inherited = |index| DylibUse { autolinked: true, reexport_parent: Some(index), ..Default::default() };
        let mut names = NameTable::default();
        let plan = plan_with_previous(
            libs,
            &[
                DylibUse::default(),
                DylibUse::default(),
                DylibUse { weak: true, ..Default::default() },
                inherited(parent),
                inherited(3),
                inherited(2),
            ],
            (&[], &[], &[]),
            &mut names,
            (&[PreviousDylib { provider: 5, parent: 2, symbols: vec![b"_value".to_vec()] }], &[]),
        );
        assert_eq!(plan.dylibs.len(), 4);
        assert_eq!(plan.previous[0].provider, 2);
        assert_eq!(plan.previous[0].parent, parent);
        assert_eq!(plan.previous[0].symbols, [b"_value".to_vec()]);
        assert!(plan.dylibs[2].weak_exports.is_empty());
        assert!(plan.uses[parent].weak && plan.uses[2].weak && plan.uses[3].weak);
        assert!(!plan.uses[1 - parent].weak);
    }
}
