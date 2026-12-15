#![forbid(unsafe_code)]

use bald_validate_bindings::Bindings;
use bald_validate_elf::{Elf, Section, Symbol};
use bald_validate_placement::{Location, Locations};

#[test]
fn special_indices_in_one_file_can_be_real_sections_in_another() {
    let null = Symbol { name: b"", bind: 0, kind: 0, vis: 0, section: 0, value: 0, size: 0 };
    let label = Symbol { name: b"constant", section: 0xfff1, bind: 1, value: 3, ..null };
    let ordinary = Elf {
        kind: 1,
        entry: 0,
        phoff: 0,
        sections: vec![],
        segments: vec![],
        symbols: vec![null, label],
        relas: vec![],
    };
    let file = Symbol { name: b"a.c", kind: 4, section: usize::MAX, ..null };
    let x = Symbol { name: b"x", ..label };
    let y = Symbol { name: b"y", section: 0xfff2, ..label };
    let section = Section {
        name: b".bss",
        kind: 8,
        flags: 3,
        addr: 0,
        offset: 0,
        size: 4,
        align: 1,
        entsize: 0,
        link: 0,
        info: 0,
        data: &[],
    };
    let mut bindings = Bindings::default();
    bindings.add(0, &ordinary, &Default::default()).unwrap();
    let mut large = Elf { sections: vec![section; 0x10000], symbols: vec![null, file, x, y], ..ordinary };
    bindings.add(1, &large, &Default::default()).unwrap();

    let placements = Locations::from([
        ((1, x.section), Location { output: 2, address: 0x100 }),
        ((1, y.section), Location { output: 2, address: 0x104 }),
    ]);
    assert_eq!(bindings.value(label, &placements, 0).unwrap(), (0xfff1, 3));
    assert_eq!(bindings.value(x, &placements, 1).unwrap(), (2, 0x103));
    assert_eq!(bindings.value(y, &placements, 1).unwrap(), (2, 0x107));
    assert!(!bindings.has_common());

    // Firefox has an SHT_GROUP header at the index equal to raw SHN_ABS.
    // The FILE label must not define a symbol there, but a real definition
    // at that index is still an invalid extra symbol on the group header.
    large.symbols = vec![null, file, y];
    large.sections[1].kind = 2;
    large.sections[x.section] = Section {
        name: b".group",
        kind: 17,
        flags: 0,
        size: 8,
        align: 4,
        entsize: 4,
        link: 1,
        info: 2,
        data: &[1, 0, 0, 0, 0xf2, 0xff, 0, 0],
        ..section
    };
    large.sections[y.section].flags |= 0x200;
    bald_validate_groups::select(std::slice::from_ref(&large)).unwrap();
    large.symbols.push(x);
    assert!(bald_validate_groups::select(&[large]).is_err());
}

#[test]
fn unused_assembler_constants_have_no_binding_obligations() {
    let null = Symbol { name: b"", bind: 0, kind: 0, vis: 0, section: 0, value: 0, size: 0 };
    let label = Symbol { name: b"F_0_081", section: 0xfff1, value: 5329, ..null };
    let mut obj = Elf {
        kind: 1,
        entry: 0,
        phoff: 0,
        sections: vec![],
        segments: vec![],
        symbols: vec![null, label],
        relas: vec![],
    };
    let check = |input: &Elf<'_>| {
        let mut bindings = Bindings::default();
        bindings.add(0, input, &Default::default()).unwrap();
        assert_eq!(bindings.value(label, &Locations::default(), 0).unwrap(), (0xfff1, 5329));
        bindings.has_special_definitions(false, false, false)
    };
    assert!(!check(&obj));
    obj.symbols[1].bind = 1;
    assert!(check(&obj));
    obj.symbols[1].bind = 0;
    obj.relas.push(bald_validate_elf::Rela { section: 1, offset: 0, kind: 1, symbol: 1, addend: 0 });
    assert!(check(&obj));
}
