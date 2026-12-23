//! A re-placing link's debug sections: the edited object's old unit is
//! emptied where it stands and its new contributions are appended.
#![forbid(unsafe_code)]

use bald_validate_compression::prepare;
use bald_validate_elf::{Elf, ReadError, Rela, Section, Symbol};

fn section<'a>(name: &'a [u8], data: &'a [u8]) -> Section<'a> {
    Section {
        name,
        kind: 1,
        flags: 0,
        addr: 0,
        offset: 0,
        size: data.len() as u64,
        align: 1,
        entsize: 0,
        link: 0,
        info: 0,
        data,
    }
}

/// A DWARF 4 compile unit naming abbreviations at `abbrev`.
fn unit(abbrev: u32, body: &[u8]) -> Vec<u8> {
    let mut unit = ((2 + 4 + 1 + body.len()) as u32).to_le_bytes().to_vec();
    unit.extend_from_slice(&[4, 0]);
    unit.extend_from_slice(&abbrev.to_le_bytes());
    unit.push(8);
    unit.extend_from_slice(body);
    unit
}

/// An emptied unit of `unit`'s length, naming the table at `stub`.
fn emptied(unit: &[u8], stub: u32) -> Vec<u8> {
    let mut empty = unit.to_vec();
    empty[6..10].copy_from_slice(&stub.to_le_bytes());
    empty[11] = 1;
    empty[12..].fill(0);
    empty[12] = (unit.len() - 13) as u8;
    empty
}

const STUB: [u8; 14] = [1, 0x11, 0, 0x80, 0x40, 0x09, 0, 0, 2, 0x11, 0, 0, 0, 0];

/// An object whose unit's abbreviation offset is a field against its table.
fn object<'a>(info: &'a [u8], abbrev: &'a [u8]) -> Elf<'a> {
    let null = Section { kind: 0, ..section(b"", &[]) };
    let symbols = vec![
        Symbol { name: b"", bind: 0, kind: 0, vis: 0, section: 0, value: 0, size: 0 },
        Symbol { name: b"", bind: 0, kind: 3, vis: 0, section: 2, value: 0, size: 0 },
    ];
    Elf {
        kind: 1,
        entry: 0,
        phoff: 0,
        sections: vec![null, section(b".debug_info", info), section(b".debug_abbrev", abbrev)],
        segments: vec![],
        relas: vec![Rela { section: 1, offset: 6, kind: 10, symbol: 1, addend: 0 }],
        symbols,
    }
}

fn image<'a>(info: &'a [u8], abbrev: &'a [u8], replaced: bool) -> Elf<'a> {
    let null = Section { kind: 0, ..section(b"", &[]) };
    let mut sections = vec![null, section(b".debug_info", info), section(b".debug_abbrev", abbrev)];
    if replaced {
        sections.push(Section { flags: 6, addr: 0x40_1000, ..section(b".bald.text", &[0xc3]) });
    }
    Elf { kind: 2, entry: 0, phoff: 0, sections, segments: vec![], relas: vec![], symbols: vec![] }
}

#[test]
fn an_edited_unit_is_appended_and_its_old_one_emptied() {
    let (old_abbrev, b_abbrev, new_abbrev) = (vec![1, 0x11, 1, 3, 8, 0, 0, 0], vec![2, 0x2e, 0, 0, 0, 0], vec![3; 9]);
    let old_a = unit(0, &[1, b'a', 0]);
    let b = unit(0, &[2, b'b', b'b', 0]);
    let new_a = unit(0, &[1, b'a', b'2', b'2', 0]);
    let at = |n: usize| n as u32;
    let (b_at, stub_at) = (at(old_abbrev.len()), at(old_abbrev.len() + b_abbrev.len()));
    let new_at = stub_at + STUB.len() as u32;
    let current = [object(&new_a, &new_abbrev), object(&b, &b_abbrev)];
    let inputs: [&[u8]; 2] = [&[], &[]];

    let relocate = |u: &[u8], abbrev: u32| [&u[..6], &abbrev.to_le_bytes(), &u[10..]].concat();
    let abbrev = [&old_abbrev[..], &b_abbrev, &STUB, &new_abbrev].concat();
    let info = |old: &[u8], new_at: u32| [old, &relocate(&b, b_at), &relocate(&new_a, new_at)].concat();
    let check = |info: &[u8], abbrev: &[u8], replaced: bool| {
        prepare(&image(info, abbrev, replaced), None, &current, &inputs, false).map(|_| ())
    };
    let refused =
        |result: Result<(), ReadError>, why: &str| matches!(result, Err(ReadError::Malformed(s)) if s.contains(why));
    let stale = "a record outside every current contribution is not emptied";

    check(&info(&emptied(&old_a, stub_at), new_at), &abbrev, true).unwrap();
    // The old unit left as it was still describes the old code.
    assert!(refused(check(&info(&relocate(&old_a, 0), new_at), &abbrev, true), stale));
    // The appended unit must name its own appended table.
    assert!(refused(check(&info(&emptied(&old_a, stub_at), b_at), &abbrev, true), "missing DWARF contribution"));
    // The emptied unit's table must be the stub.
    let no_stub = [&old_abbrev[..], &b_abbrev, &[9; 14], &new_abbrev].concat();
    assert!(refused(check(&info(&emptied(&old_a, stub_at), new_at), &no_stub, true), stale));
    // Only a re-placing link may append and empty.
    assert!(refused(check(&info(&emptied(&old_a, stub_at), new_at), &abbrev, false), "changed DWARF bytes"));
}

/// Units that name their strings by index can be byte-identical across
/// objects: each must stand where its own fields land on its own tables.
#[test]
fn identical_units_are_told_apart_by_their_targets() {
    let (old_abbrev, b_abbrev, new_abbrev) = (vec![5; 8], vec![6; 6], vec![7; 9]);
    let same = unit(0, &[1, 2, 3, 0]);
    let (b_at, stub_at) = (old_abbrev.len() as u32, (old_abbrev.len() + b_abbrev.len()) as u32);
    let new_at = stub_at + STUB.len() as u32;
    let current = [object(&same, &new_abbrev), object(&same, &b_abbrev)];
    let inputs: [&[u8]; 2] = [&[], &[]];
    let relocate = |abbrev: u32| [&same[..6], &abbrev.to_le_bytes(), &same[10..]].concat();
    let abbrev = [&old_abbrev[..], &b_abbrev, &STUB, &new_abbrev].concat();
    let info = |new: u32| [emptied(&same, stub_at), relocate(b_at), relocate(new)].concat();
    let check = |info: &[u8]| prepare(&image(info, &abbrev, true), None, &current, &inputs, false).map(|_| ());
    check(&info(new_at)).unwrap();
    // Both units naming the second object's table leave the first unplaced.
    assert!(matches!(check(&info(b_at)), Err(ReadError::Malformed(s)) if s.contains("missing DWARF contribution")));
}
