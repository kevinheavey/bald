use super::*;
use bald_macho_name_map::NameMap;

/// The members that load for `roots`, with no input before the archives.
fn select(
    symbols: &[LtoModuleSymbols],
    positions: &[((usize, usize), usize)],
    forced: &[u8],
    providers: &NameMap<usize>,
    roots: &[NameId],
) -> Vec<bool> {
    let forced = if forced.is_empty() { &[0; 2] } else { forced };
    let selected = archive::select(symbols, positions, forced, providers, &[], roots, 2).unwrap();
    selected.iter().map(Option::is_some).collect()
}

#[test]
fn physical_archive_order_precedes_ir_storage_order() {
    let mut names = NameTable::default();
    let hook = names.try_intern(b"hook").unwrap();
    let other = names.try_intern(b"other").unwrap();
    let symbols = [
        LtoModuleSymbols { defined: vec![hook, other], undefined: vec![] },
        LtoModuleSymbols { defined: vec![hook], undefined: vec![] },
    ];
    let providers = bald_macho_name_map::NameMap::from_iter([(hook, 1), (other, 0)]);
    // Native is stored after IR but physically appears first in the archive.
    assert_eq!(select(&symbols, &[((0, 0), 1), ((0, 1), 0)], &[], &providers, &[hook, other]), [true, true]);
}

#[test]
fn forced_category_precedes_lazy_members_only_in_its_archive() {
    let mut names = NameTable::default();
    let hook = names.try_intern(b"hook").unwrap();
    let symbols = [
        LtoModuleSymbols { defined: vec![hook], undefined: vec![] },
        LtoModuleSymbols { defined: vec![hook], undefined: vec![] },
    ];
    let providers = bald_macho_name_map::NameMap::from_iter([(hook, 0)]);
    for (category_archive, expected) in [(0, [false, true]), (1, [true, true])] {
        assert_eq!(
            select(&symbols, &[((0, 0), 0), ((category_archive, 1), 1)], &[0, 1], &providers, &[hook],),
            expected
        );
    }
}

#[test]
fn physical_scan_revisits_earlier_members_for_new_references() {
    let mut names = NameTable::default();
    let entry = names.try_intern(b"entry").unwrap();
    let helper = names.try_intern(b"helper").unwrap();
    let symbols = [
        LtoModuleSymbols { defined: vec![helper], undefined: vec![] },
        LtoModuleSymbols { defined: vec![entry], undefined: vec![helper] },
    ];
    let providers = bald_macho_name_map::NameMap::from_iter([(helper, 0), (entry, 1)]);
    assert_eq!(select(&symbols, &[((0, 0), 0), ((0, 1), 1)], &[], &providers, &[entry]), [true, true]);
}
