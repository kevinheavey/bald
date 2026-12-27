//! Exercise the two inputs of MovedSymbolRowsKeep with the Rust range union and row filter.
use bald_elf_replace_elf::Symbol;
use bald_elf_replace_object::{Object, empty};
use bald_elf_replace_plan::{Old, Pinned, replaced};
use bald_elf_replace_symtab_rows::Rows;
use rustc_hash::{FxHashMap, FxHashSet};

#[test]
fn moved_data_and_retained_neighbours() {
    let object = bald_test_support_par::par(|par| Object::parse(par, empty())).unwrap();
    let pin = Pinned { address: 68, room: 4, function: false, size: 4, weak: false, visibility: None, shared: false };
    let mut data = Old { ranges: vec![(64, 8, false), (72, 0, true)], ..Old::default() };
    data.globals.insert(b"x".to_vec(), pin);
    let mut unchanged = Old { present: Some(FxHashMap::default()), ranges: vec![(72, 8, true)], ..Old::default() };
    unchanged.globals.insert(b"y".to_vec(), Pinned { address: 72, ..pin });
    let objects = [(&object, &unchanged), (&object, &data)];
    let spans = replaced::<false>(&objects);
    assert!(!replaced::<true>(&objects).contains(68));
    assert!(spans.contains(64) && spans.contains(71) && !spans.contains(72));
    let globals: FxHashSet<_> = objects.iter().flat_map(|(_, old)| old.globals.keys().map(Vec::as_slice)).collect();
    let rows = Rows {
        strings: b"\0x\0y\0z\0",
        old: &spans,
        globals: &globals,
        locals: &FxHashSet::default(),
        empty: &FxHashSet::default(),
        shared: &FxHashMap::default(),
        again: &FxHashSet::default(),
        defined: &[],
        moved: &[],
        rebound: None,
        unimported: &FxHashSet::default(),
        frames: &[],
        riscv: false,
        thread_local: |_: &Symbol| false,
        section_of: |_| 7,
        number: |_| 9,
    };
    let x = Symbol { name: 1, value: 68, info: 0x11, shndx: 1, size: 4, other: 0 };
    assert_eq!(rows.keep(&x, true), Ok(None));
    assert_eq!(rows.keep(&Symbol { info: 1, ..x }, false), Ok(None));
    let y = Symbol { name: 3, value: 72, ..x };
    assert_eq!(rows.keep(&y, true), Ok(Some(Symbol { shndx: 9, ..y })));
    let z = Symbol { name: 5, ..x };
    assert_eq!(rows.keep(&z, true), Ok(Some(Symbol { shndx: 7, ..z })));
    // Names come even from objects whose ranges stayed.
    assert_eq!(rows.keep(&Symbol { name: 3, ..x }, true), Ok(None));
    for info in [3, 4, 6] {
        assert!(rows.keep(&Symbol { info, ..x }, false).unwrap().is_some());
    }
}
