use bald_macho_core::DylibUse;
use bald_macho_dylib::MachoDylib;
use bald_macho_dylib_plan::{plan_with_previous, prefer_own_exports};
use bald_macho_names::NameTable;

fn names(prefix: &str, range: std::ops::Range<usize>) -> Vec<Vec<u8>> {
    range.map(|i| format!("{prefix}{i:06}").into_bytes()).collect()
}

/// A library keeps the inherited names it also exports itself, or that no
/// library exports itself, and leaves the rest to the one that does.
#[test]
fn inherited_names_go_to_the_library_that_exports_them() {
    const N: usize = 60_000;
    let provider = MachoDylib { exports: names("_b", 0..N), own_exports: N, ..Default::default() };
    // Its own names include some of the provider's, whose copies stay too.
    let own = [names("_a", 0..N), names("_b", 0..10)].concat();
    let inherited = [names("_b", 0..N), names("_c", 0..5)].concat();
    let mut dylibs = [
        MachoDylib {
            own_exports: own.len(),
            exports: [own.clone(), inherited.clone()].concat(),
            weak_exports: names("_b", 5..15),
            flat_inherited: inherited,
            ..Default::default()
        },
        provider,
    ];
    prefer_own_exports(&mut dylibs);
    assert_eq!(dylibs[0].exports, [own, names("_b", 0..10), names("_c", 0..5)].concat());
    assert_eq!(dylibs[0].weak_exports, names("_b", 5..10));
    assert_eq!(dylibs[1].exports, names("_b", 0..N));
}

/// Thread-local names the library no longer exports are dropped, whether
/// the list is short or long.
#[test]
fn thread_local_exports_are_exports() {
    for count in [3, 8, 9, 20_000] {
        let mut listed = names("_t", 0..count);
        listed.reverse();
        listed.extend(names("_moved", 0..count));
        listed.extend(names("_t", 0..count / 2));
        let library = MachoDylib {
            install_name: "/lib".into(),
            exports: [names("_f", 0..count * 5), names("_t", 1..count)].concat(),
            thread_local_exports: listed,
            ..Default::default()
        };
        let plan = plan_with_previous(
            vec![library],
            &[DylibUse::default()],
            (&[], &[], &[]),
            &mut NameTable::default(),
            (&[], &[]),
        );
        assert_eq!(plan.dylibs[0].thread_local_exports, names("_t", 1..count));
    }
}

/// A selector stub calls the dispatcher even if it is absent from the
/// input names. Only the explicitly referenced export changes provider.
#[test]
fn referenced_exports_keep_selector_dispatch_and_prefer_a_strong_provider() {
    for padding in [0, 1022, 1023] {
        let mut table = NameTable::default();
        for name in names("_pad", 0..padding) {
            table.intern_unchecked(&name);
        }
        let call = table.intern_unchecked(b"_call");
        table.intern_unchecked(b"_objc_msgSend$foo");
        let mut exports = names("_spare", 0..600);
        exports.extend([b"_other".to_vec(), b"_objc_msgSend".to_vec(), b"_call".to_vec()]);
        let weak = MachoDylib {
            install_name: "/libFirst".into(),
            exports,
            weak_exports: vec![b"_call".to_vec()],
            ..Default::default()
        };
        let strong =
            MachoDylib { install_name: "/libNext".into(), exports: vec![b"_call".to_vec()], ..Default::default() };
        let plan = bald_macho_dylib_plan::plan_referenced(
            vec![weak, strong],
            &[DylibUse::default(), DylibUse::default()],
            &mut table,
            &[],
        );
        let dispatcher = table.find(b"_objc_msgSend").unwrap();
        assert_eq!(plan.import_ordinal[&call].raw(), 2);
        assert_eq!(plan.import_ordinal[&dispatcher].raw(), 1);
        assert_eq!(plan.import_ordinal.len(), 2);
        assert!(table.find(b"_other").is_none());
        assert_eq!(table.len(), padding + 3);
    }
}
