#![forbid(unsafe_code)]
use bald_validate_elf::{Elf, ReadError, Section, Symbol};
use bald_validate_placement::{Location, Locations};
use bald_validate_replacement::text::update_text;

fn code<'a>(name: &'a [u8], addr: u64, data: &'a [u8]) -> Section<'a> {
    Section {
        name,
        kind: 1,
        flags: 6,
        addr,
        offset: 0,
        size: data.len() as u64,
        data,
        align: 4,
        entsize: 0,
        link: 0,
        info: 0,
    }
}
fn function(name: &[u8], section: usize, value: u64, size: u64) -> Symbol<'_> {
    Symbol { name, section, value, size, bind: 0, vis: 0, kind: 2 }
}
fn elf<'a>(kind: u16, sections: Vec<Section<'a>>, symbols: Vec<Symbol<'a>>) -> Elf<'a> {
    Elf { kind, entry: 0, phoff: 0, sections, segments: vec![], symbols, relas: vec![] }
}
fn objects() -> [Elf<'static>; 2] {
    [
        elf(
            1,
            vec![code(b".text.a", 0, &[1; 4]), code(b".text.b", 0, &[2; 7]), code(b".text.c", 0, &[3; 9])],
            vec![function(b"a", 0, 0, 4), function(b"b", 1, 0, 7), function(b"c", 2, 0, 9)],
        ),
        elf(1, vec![code(b".text.d", 0, &[4; 4])], vec![function(b"d", 0, 0, 4)]),
    ]
}
fn at(address: u64) -> Location {
    Location { output: 0, address }
}
fn cold() -> Locations {
    Locations::from([((0, 0), at(0x1000)), ((0, 1), at(0x1004)), ((0, 2), at(0x100c)), ((1, 0), at(0x1018))])
}
fn image<'a>(main: &'a [u8], extra: &'a [u8]) -> Elf<'a> {
    elf(
        3,
        vec![code(b".text", 0x1000, main), code(b".bald.text", 0x2000, extra)],
        vec![
            function(b"a", 0, 0x1004, 4),
            function(b"b", 1, 0x2000, 7),
            function(b"c", 1, 0x2008, 9),
            function(b"d", 0, 0x1018, 4),
        ],
    )
}

#[test]
fn edits_use_only_released_slots_and_the_checked_extension() {
    // a uses b's old slot. b and c both move to new storage. d belongs
    // to an unchanged object. Gaps between cold slots are caller-owned.
    let main = [[0xcc; 4].as_slice(), &[1; 4], &[0xcc; 3], &[0x90], &[0xcc; 9], &[0; 3], &[4; 4]].concat();
    let extra = [[2; 7].as_slice(), &[0xcc], &[3; 9]].concat();
    let mut locations = cold();
    update_text(&objects(), &image(&main, &extra), &[0], &mut locations, &Default::default()).unwrap();
    assert_eq!(locations[&(0, 0)], at(0x1004));
    assert_eq!(locations[&(0, 1)], Location { output: 1, address: 0x2000 });
    assert_eq!(locations[&(0, 2)], Location { output: 1, address: 0x2008 });
    assert_eq!(locations[&(1, 0)], at(0x1018));
    let mut hidden = objects();
    hidden[0].symbols[1].bind = 1;
    hidden[0].symbols[1].vis = 2;
    update_text(&hidden, &image(&main, &extra), &[0], &mut cold(), &Default::default()).unwrap();
    hidden[0].symbols[1].vis = 0;
    assert!(matches!(
        update_text(&hidden, &image(&main, &extra), &[0], &mut cold(), &Default::default()),
        Err(ReadError::Malformed(_))
    ));
    let reject = |out: &Elf<'_>| {
        let mut locations = cold();
        assert!(matches!(
            update_text(&objects(), out, &[0], &mut locations, &Default::default()),
            Err(ReadError::Malformed(_))
        ));
        assert_eq!(locations, cold());
    };
    for off in [0, 3, 8, 10, 12, 20] {
        let mut wrong = main.clone();
        wrong[off] = 0xe9;
        reject(&image(&wrong, &extra));
    }
    for (i, output, address) in
        [(0, 0, 0x1018), (0, 0, 0x1010), (0, 1, 0x2000), (1, 0, 0x1000), (2, 1, 0x2004), (2, 1, 0x2009), (2, 1, 0x200c)]
    {
        let mut bad = image(&main, &extra);
        bad.symbols[i].section = output;
        bad.symbols[i].value = address;
        reject(&bad);
    }
    let mut bad = image(&main, &extra);
    bad.symbols.remove(1);
    reject(&bad);
    let mut bad = image(&main, &extra);
    bad.symbols[1].size = 6;
    reject(&bad);
    let mut bad = image(&main, &extra);
    bad.symbols.push(bad.symbols[0]);
    reject(&bad);
    let mut tail = extra.clone();
    tail.push(0xcc);
    reject(&image(&main, &tail));
    let mut gap = extra.clone();
    gap[7] = 0;
    reject(&image(&main, &gap));
    reject(&image(&main, &extra[..16]));
}

#[test]
fn aliases_share_a_location_but_each_anchor_can_only_match_once() {
    let main = [[0xcc; 4].as_slice(), &[1; 4], &[0xcc; 3], &[0x90], &[0xcc; 9], &[0; 3], &[4; 4]].concat();
    let extra = [[2; 7].as_slice(), &[0xcc], &[3; 9]].concat();
    let mut inputs = objects();
    inputs[0].symbols.push(function(b"alias", 1, 0, 7));
    let mut out = image(&main, &extra);
    let alias = function(b"alias", 1, 0x2000, 7);
    out.symbols.push(alias);
    update_text(&inputs, &out, &[0], &mut cold(), &Default::default()).unwrap();

    out.symbols.push(alias);
    let mut locations = cold();
    assert!(matches!(
        update_text(&inputs, &out, &[0], &mut locations, &Default::default()),
        Err(ReadError::Malformed(_))
    ));
    assert_eq!(locations, cold());
}

#[test]
fn an_anchor_cannot_shorten_a_multi_function_section() {
    let mut inputs = objects();
    inputs[0].symbols[1].size = 4;
    inputs[0].symbols.push(function(b"second", 1, 4, 3));
    let main = [[0xcc; 4].as_slice(), &[1; 4], &[0xcc; 3], &[0x90], &[0xcc; 9], &[0; 3], &[4; 4]].concat();
    let extra = [[2; 7].as_slice(), &[0xcc], &[3; 9]].concat();
    let mut out = image(&main, &extra);
    out.symbols[1].size = 4;
    out.symbols.push(function(b"second", 1, 0x2004, 3));
    update_text(&inputs, &out, &[0], &mut cold(), &Default::default()).unwrap();
    // c must not overlap the second function, even though its base is
    // aligned and falls immediately after the first function.
    out.symbols[2].value = 0x2004;
    out.sections[1].data = &extra[..13];
    out.sections[1].size = 13;
    assert!(matches!(update_text(&inputs, &out, &[0], &mut cold(), &Default::default()), Err(ReadError::Malformed(_))));
}

#[test]
fn newly_live_functions_and_retired_slots_have_independent_cardinalities() {
    let mut previous = bald_validate_slots::Inputs::default();
    let mut old = cold();
    old.retain(|&(file, _), _| file != 0);
    let main = [[0xcc; 4].as_slice(), &[1; 4], &[0xcc; 3], &[0x90], &[0xcc; 9], &[0; 3], &[4; 4]].concat();
    let extra = [[2; 7].as_slice(), &[0xcc], &[3; 9]].concat();
    let out = image(&main, &extra);
    // The three current functions can use two vacated slots and the
    // extension, or four slots and the extension. Vacated tail bytes
    // cannot explain an unaccounted executable byte.
    for addresses in [vec![(0x1000, 4), (0x1004, 7)], vec![(0x1000, 4), (0x1004, 7), (0x100c, 4), (0x1010, 5)]] {
        previous.released.insert(
            0,
            bald_validate_placement::ordinary::Released { addresses, live: vec![0, 1, 2], ..Default::default() },
        );
        let mut locations = old.clone();
        update_text(&objects(), &out, &[0], &mut locations, &previous).unwrap();
        assert_eq!(locations.len(), 4);
        assert_eq!(locations[&(0, 0)], at(0x1004));
        assert_eq!(locations[&(0, 2)], Location { output: 1, address: 0x2008 });
        let mut damaged = main.clone();
        damaged[1] = 0x90;
        assert!(update_text(&objects(), &image(&damaged, &extra), &[0], &mut old.clone(), &previous).is_err());
        let mut missing = image(&main, &extra);
        missing.symbols.remove(0);
        assert!(update_text(&objects(), &missing, &[0], &mut old.clone(), &previous).is_err());
    }
}
