//! Every CodeView symbol kind, in an object whose types and items the merge
//! renumbers: its record in the PDB must be the one lld-link writes, or for
//! a kind lld-link does not know, keep its fields with the new numbers.

use crate::lld_link_fixture::{Fixture, LINKERS, Linker};
use bald_test_support_pe::coff_object::section;
use bald_test_support_pe::pe::pdb_stream;

const DEBUG: u32 = 0x4210_0040;
const FIRST: u32 = 0x1000;
/// The object's types and as many items; more than the words of a record.
const COUNT: u32 = 24;
const WORDS: u32 = 12;

fn record(kind: u16, fields: &[u8]) -> Vec<u8> {
    let mut body = [&kind.to_le_bytes()[..], fields].concat();
    // The length field makes the whole record a multiple of four bytes.
    body.resize((body.len() + 2).next_multiple_of(4) - 2, 0);
    [&(body.len() as u16).to_le_bytes()[..], &body].concat()
}

fn words(values: &[u32]) -> Vec<u8> {
    values.iter().flat_map(|value| value.to_le_bytes()).collect()
}

/// `.debug$T`: a pointer to each basic type from `pointee` on, then `items`
/// function IDs with those as their types in turn.
fn types(pointee: u32, items: u32) -> Vec<u8> {
    let mut out = words(&[4]);
    for n in 0..COUNT {
        out.extend(record(0x1002, &words(&[pointee + n, 0x0001_000c])));
    }
    for n in 0..items {
        out.extend(record(0x1601, &[words(&[0, FIRST + n % COUNT]), format!("f{n}\0").into_bytes()].concat()));
    }
    out
}

/// The items the first object has before the second one's.
const ITEMS_BEFORE: u32 = 2 * COUNT;

/// What a word of a symbol record becomes.
#[derive(Clone, Copy)]
enum Word {
    Type(usize),
    Item(usize),
    /// The type of the function an item names.
    ItemType(usize),
    /// Everything stays.
    None,
}

/// The kinds lld-link skips or leaves alone, though they have scopes or
/// numbers a PDB reader needs: the kind written and the word translated.
const UNKNOWN_TO_LLD: &[(u16, u16, Word)] = &[
    (0x1019, 0x1019, Word::None),
    (0x1104, 0x1104, Word::None),
    (0x1109, 0x1109, Word::Type(0)),
    (0x110e, 0x110e, Word::None),
    (0x112a, 0x112a, Word::None),
    (0x112b, 0x112b, Word::None),
    (0x112c, 0x112c, Word::None),
    (0x112d, 0x112d, Word::Type(0)),
    (0x1132, 0x1132, Word::None),
    (0x1136, 0x1136, Word::None),
    (0x1137, 0x1137, Word::None),
    (0x1138, 0x1138, Word::None),
    (0x113f, 0x113f, Word::None),
    (0x1155, 0x1155, Word::Type(6)),
    (0x1156, 0x1155, Word::ItemType(6)),
    (0x115d, 0x115d, Word::Item(2)),
    (0x1169, 0x1169, Word::Item(0)),
    (0x1176, 0x1176, Word::None),
];

/// What closes the scope a record of `kind` opens.
fn closer(kind: u16) -> Option<u16> {
    match kind {
        0x1102..=0x1104 | 0x110f | 0x1110 | 0x112a | 0x112b | 0x1132 | 0x1155 => Some(0x0006),
        0x1146 | 0x1147 | 0x1156 => Some(0x114f),
        0x114d | 0x115d => Some(0x114e),
        _ => None,
    }
}

/// `kind`'s record, its words the numbers of consecutive types, or items
/// where the kind refers to those.
fn symbol(kind: u16) -> Vec<u8> {
    let items = matches!(kind, 0x1146 | 0x1147 | 0x114c | 0x114d | 0x1156 | 0x115a | 0x115b | 0x115d | 0x1168 | 0x1169);
    let first = FIRST + if items { COUNT } else { 0 };
    let mut fields: Vec<u32> = (first..first + WORDS).collect();
    match kind {
        // S_CALLEES, S_CALLERS and S_INLINEES start with a count.
        0x115a | 0x115b | 0x1168 => fields[0] = 5,
        // S_STATICLOCAL has just two addresses.
        0x1176 => fields.truncate(3),
        _ => {}
    }
    record(kind, &words(&fields))
}

/// `.debug$S`: a subsection for each kind.
fn symbols(kinds: &[u16]) -> Vec<u8> {
    let mut out = words(&[4]);
    let mut subsection = |kind: u32, body: &[u8]| {
        out.extend(words(&[kind, body.len() as u32]));
        out.extend(body);
        out.resize(out.len().next_multiple_of(4), 0);
    };
    // S_OBJNAME: without one Bald adds the object's.
    subsection(0xf1, &record(0x1101, b"\0\0\0\0kinds.obj\0"));
    for &kind in kinds {
        let mut body = symbol(kind);
        body.extend(closer(kind).into_iter().flat_map(|kind| record(kind, &[])));
        subsection(0xf1, &body);
    }
    // S_FILESTATIC names its file by an offset in the string table.
    subsection(0xf3, &[&[b'a'; 0x1fff][..], &[0]].concat());
    out
}

fn word(bytes: &[u8], at: usize) -> u32 {
    u32::from_le_bytes(bytes[at..at + 4].try_into().unwrap())
}

fn half(bytes: &[u8], at: usize) -> u16 {
    u16::from_le_bytes([bytes[at], bytes[at + 1]])
}

fn split(bytes: &[u8]) -> Vec<Vec<u8>> {
    let (mut at, mut found) = (0, Vec::new());
    while at < bytes.len() {
        let end = at + usize::from(half(bytes, at)) + 2;
        found.push(bytes[at..end].to_vec());
        at = end;
    }
    found
}

/// The records of the module named `object`, and the global symbols'.
fn records(pdb: &[u8], object: &str) -> [Vec<Vec<u8>>; 2] {
    let dbi = pdb_stream(pdb, 3);
    let mut at = 64;
    loop {
        let module = &dbi[at..];
        let mut names = module[64..].split(|&byte| byte == 0).map(String::from_utf8_lossy);
        let (name, archive) = (names.next().unwrap(), names.next().unwrap());
        if name.ends_with(object) {
            let stream = pdb_stream(pdb, usize::from(half(module, 34)));
            let globals = pdb_stream(pdb, usize::from(half(&dbi, 20)));
            return [split(&stream[4..word(module, 36) as usize]), split(&globals)];
        }
        at += (64 + name.len() + archive.len() + 2).next_multiple_of(4);
    }
}

/// `record` without what may differ: the next procedure, which Bald clears;
/// a string's place in the PDB's table; and what a skipped record held.
fn comparable(record: &[u8]) -> Vec<u8> {
    let mut record = record.to_vec();
    let hidden = match half(&record, 2) {
        0x0007 => 4..record.len(),
        0x1102 | 0x110f | 0x1110 => 12..16,
        0x1140 => 4..8,
        0x1153 => 8..12,
        _ => 0..0,
    };
    record[hidden].fill(0);
    record
}

#[test]
fn every_symbol_kind_is_translated_like_lld_link() {
    let Some(f) = Fixture::with_tools(&[]) else { return };
    let entry = f.raw_entry();
    let debug = |name: &str, types: &[u8], symbols: &[u8]| {
        let sections = [section(".debug$T", types, DEBUG, &[]), section(".debug$S", symbols, DEBUG, &[])];
        f.object(name, &sections, &[], 0x8664)
    };
    // The first object's types take the numbers the second one's start with.
    let before = debug("before", &types(0x10, ITEMS_BEFORE), &words(&[4]));
    // Without what closes a scope, the object's name, and the references to
    // procedures that only a PDB has.
    let apart = [0x0006, 0x114e, 0x114f, 0x1101, 0x1125, 0x1127];
    let kinds: Vec<u16> = (1..0x10).chain(0x1000..0x1180).filter(|kind| !apart.contains(kind)).collect();
    let object = debug("kinds", &types(0x40, COUNT), &symbols(&kinds));
    let [[bald, bald_globals], [lld, lld_globals]] = LINKERS.map(|linker| {
        let name = if linker == Linker::Bald { "bald" } else { "lld" };
        let pdb = format!("/pdb:{name}.pdb");
        f.link(linker, name, &[&entry, &before, &object], &["/debug:full", &pdb]);
        records(&std::fs::read(f.path(&format!("{name}.pdb"))).unwrap(), "kinds.obj")
    });
    // S_CONSTANT, S_UDT, S_GDATA32 and S_GMANDATA are only global, and each
    // of the others stands in its place.
    let global = |kind: u16| matches!(kind, 0x1107 | 0x1108 | 0x110d | 0x1113);
    let inputs = kinds
        .iter()
        .filter(|&&kind| !global(kind))
        .flat_map(|&kind| [symbol(kind)].into_iter().chain(closer(kind).map(|kind| record(kind, &[]))));
    assert_eq!(bald.len(), lld.len());
    let mut unknown = 0;
    for ((input, ours), theirs) in inputs.zip(&bald[1..]).zip(&lld[1..]) {
        let kind = half(&input, 2);
        let Some(&(_, written, translated)) = UNKNOWN_TO_LLD.iter().find(|row| row.0 == kind) else {
            assert_eq!(comparable(ours), comparable(theirs), "kind {kind:#x}");
            continue;
        };
        unknown += 1;
        let mut expected = input.clone();
        expected[2..4].copy_from_slice(&written.to_le_bytes());
        let (at, number) = match translated {
            Word::Type(at) => (at, FIRST + COUNT + at as u32),
            Word::Item(at) => (at, FIRST + ITEMS_BEFORE + at as u32),
            Word::ItemType(at) => (at, FIRST + COUNT + at as u32),
            Word::None => (0, word(&input, 4)),
        };
        expected[4 + at * 4..8 + at * 4].copy_from_slice(&number.to_le_bytes());
        // A scope's place and the next procedure, or a program's name.
        let kept = if closer(kind).is_some() { if kind == 0x115d { 12 } else { 16 } } else { 4 };
        let kept = if kind == 0x113f { 8 } else { kept };
        assert_eq!((&ours[..4], &ours[kept..]), (&expected[..4], &expected[kept..]), "kind {kind:#x}");
        if closer(kind).is_some() {
            assert_eq!(word(ours, 4), 0, "kind {kind:#x} has no parent");
            let end: usize =
                4 + bald.iter().take_while(|record| !std::ptr::eq(*record, ours)).map(Vec::len).sum::<usize>();
            assert_eq!(word(ours, 8) as usize, end + ours.len(), "kind {kind:#x} ends with its closer");
        }
    }
    assert_eq!(unknown, UNKNOWN_TO_LLD.len());
    // The global records are found through their hash table, in any order.
    let [ours, theirs] = [bald_globals, lld_globals].map(|globals| {
        let mut records: Vec<_> = globals.iter().map(|record| comparable(record)).collect();
        records.sort();
        records
    });
    assert_eq!(ours, theirs);
}
