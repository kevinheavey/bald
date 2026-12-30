use bald_macho_core::DylibUse;
use bald_macho_dylib::MachoDylib;
use bald_macho_dylib_plan::{plan, plan_with_previous};
use bald_macho_names::NameTable;

/// ld64 and ld64.lld 23 (`SymbolTable::addDylib`, first dylib wins) resolve
/// an import to the first library in load order that exports it, counting
/// what that library re-exports from private ones. With `libA.tbd` (re-exporting a private
/// `/opt/libC.dylib` that exports `_x`) before `libB.tbd` (exporting `_x`
/// itself), ld64.lld binds `_x` to libA.
#[test]
fn earlier_library_reexport_wins_over_later_direct_export() {
    let reexporter = MachoDylib {
        install_name: "/opt/libA.dylib".into(),
        exports: vec![b"_a".to_vec(), b"_x".to_vec()],
        own_exports: 1,
        compatibility_version: 0x1_0000,
        current_version: 0x1_0000,
        ..MachoDylib::default()
    };
    let direct = MachoDylib {
        install_name: "/opt/libB.dylib".into(),
        exports: vec![b"_x".to_vec()],
        own_exports: 1,
        compatibility_version: 0x1_0000,
        current_version: 0x1_0000,
        ..MachoDylib::default()
    };
    let mut names = NameTable::default();
    let result =
        plan(vec![reexporter, direct], &[DylibUse::default(), DylibUse::default()], (&[], &[], &[]), &mut names);
    let x = names.find(b"_x").unwrap();
    assert_eq!(result.import_ordinal[&x].raw(), 1, "`_x` comes from the first library, libA, through its re-export");
}

/// ld-1167 and ld64-955 search a library that another one passes on after
/// the whole command line. `/opt/libA.dylib` passes on `/usr/lib/libC.dylib`
/// here, and both this and `/opt/libB.dylib` have `_x`.
#[test]
fn passed_on_libraries_are_searched_last_without_changing_load_order() {
    let library = |install: &str, exports: &[&[u8]]| MachoDylib {
        install_name: install.into(),
        exports: exports.iter().map(|name| name.to_vec()).collect(),
        own_exports: exports.len(),
        ..MachoDylib::default()
    };
    let passed = DylibUse { reexport_parent: Some(0), autolinked: true, ..DylibUse::default() };
    let install = |plan: &bald_macho_dylib_plan::Plan| -> Vec<String> {
        plan.dylibs.iter().map(|library| library.install_name.clone()).collect()
    };
    for weak in [false, true] {
        let mut direct = library("/opt/libB.dylib", &[b"_x"]);
        if weak {
            direct.weak_exports.push(b"_x".to_vec());
        }
        let a = || library("/opt/libA.dylib", &[b"_a"]);
        let libraries = vec![a(), a(), direct, library("/usr/lib/libC.dylib", &[b"_x"])];
        let uses = [DylibUse::default(), DylibUse::default(), DylibUse::default(), passed];
        let mut names = NameTable::default();
        let result = plan(libraries, &uses, (&[], &[], &[]), &mut names);
        assert_eq!(install(&result), ["/opt/libA.dylib", "/opt/libB.dylib", "/usr/lib/libC.dylib"]);
        assert_eq!(result.import_ordinal[&names.find(b"_x").unwrap()].raw(), if weak { 3 } else { 2 });
    }
    // Two of these have the name, and the second is searched first.
    let mut names = NameTable::default();
    let a = || library("/opt/libA.dylib", &[b"_a"]);
    let libraries = vec![a(), a(), library("/usr/lib/libC.dylib", &[b"_x"]), library("/usr/lib/libD.dylib", &[b"_x"])];
    let uses = [DylibUse::default(), DylibUse::default(), passed, passed];
    let result = plan_with_previous(libraries, &uses, (&[], &[], &[]), &mut names, (&[], &[3, 2]));
    assert_eq!(install(&result), ["/opt/libA.dylib", "/usr/lib/libC.dylib", "/usr/lib/libD.dylib"]);
    assert_eq!(result.import_ordinal[&names.find(b"_x").unwrap()].raw(), 3);
}
