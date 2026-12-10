use std::fs;

use bald_binary_read::endian::{ByteOrder, Le};
use bald_test_support_pe::pe::{P, pe_has_section, pe_section, pe_section_bytes, run_err};

use super::coff::{
    ADDR32NB, ADDR64, CODE, COMDAT, DATA, READ_ONLY, REL32, Section, Symbol, X64, archive, console, entry, link_image,
    object, write,
};
use super::image::optional_header;
use super::inputs::reference;

const NO_DUPLICATES: u8 = 1;
const ANY: u8 = 2;
const SAME_SIZE: u8 = 3;
const EXACT_MATCH: u8 = 4;
const ASSOCIATIVE: u8 = 5;
const LARGEST: u8 = 6;

fn provider(t: &P, file: &str, section: &str, bytes: &[u8], selection: u8) -> std::path::PathBuf {
    write(
        t,
        file,
        X64,
        &[Section::new(section, bytes, DATA | COMDAT)],
        &[Symbol::definition(section, 1, bytes.len() as u32, selection, 0), Symbol::external("key", 1, 0)],
    )
}

#[test]
fn comdat_any() {
    let t = P::new();
    let root = reference(&t, "key");
    let one = provider(&t, "one.obj", ".test$mn", b"1", ANY);
    let two = provider(&t, "two.obj", ".test$mn", b"2", ANY);
    for (inputs, expected) in [([&one, &two, &root], b"1"), ([&two, &one, &root], b"2")] {
        let path = link_image(&t, "any.exe", &["/opt:ref,noicf"], &inputs.map(|path| path.as_path()));
        assert_eq!(pe_section_bytes(&path, b".test"), expected);
    }
}

#[test]
fn comdat_no_duplicates() {
    let t = P::new();
    let root = reference(&t, "key");
    let first = provider(&t, "one.obj", ".test", b"a", NO_DUPLICATES);
    let second = provider(&t, "two.obj", ".test", b"a", NO_DUPLICATES);
    let error = run_err(console(&t, "duplicate.exe").args([&first, &second, &root]));
    assert!(error.contains("key"), "{error}");
    let path = link_image(&t, "single.exe", &[], &[&first, &root]);
    assert_eq!(pe_section_bytes(&path, b".test"), b"a");
}

#[test]
fn comdat_same_size() {
    let t = P::new();
    let root = reference(&t, "key");
    let a = provider(&t, "a.obj", ".a", b"a", SAME_SIZE);
    let b = provider(&t, "b.obj", ".b", b"b", SAME_SIZE);
    let c = provider(&t, "c.obj", ".c", b"cc", SAME_SIZE);
    let path = link_image(&t, "same.exe", &[], &[&a, &b, &root]);
    assert_eq!(pe_section_bytes(&path, b".a"), b"a");
    assert!(!pe_has_section(&path, b".b"));
    let error = run_err(console(&t, "different.exe").args([&a, &b, &c, &root]));
    assert!(error.contains("key"), "{error}");
}

#[test]
fn comdat_exact_match() {
    let t = P::new();
    let root = reference(&t, "key");
    let a = provider(&t, "a.obj", ".a", b"a", EXACT_MATCH);
    let a2 = provider(&t, "a2.obj", ".a2", b"a", EXACT_MATCH);
    let b = provider(&t, "b.obj", ".b", b"b", EXACT_MATCH);
    let error = run_err(console(&t, "different.exe").args([&root, &a, &b]));
    assert!(error.contains("key"), "{error}");
    let path = link_image(&t, "same.exe", &[], &[&root, &a2, &a]);
    assert_eq!(pe_section_bytes(&path, b".a2"), b"a");
    assert!(!pe_has_section(&path, b".a"));
}

#[test]
fn comdat_largest() {
    let t = P::new();
    let root = reference(&t, "key");
    let small = provider(&t, "small.obj", ".a", b"a", LARGEST);
    let large = provider(&t, "large.obj", ".b", b"bb", LARGEST);
    for [a, b] in [[&small, &large], [&large, &small]] {
        let path = link_image(&t, "largest.exe", &[], &[a, b, &root]);
        let (rva, bytes) = pe_section(&path, b".b");
        assert_eq!(bytes, b"bb");
        assert!(!pe_has_section(&path, b".a"));
        assert_eq!(u64::from(Le::get_at::<u32>(&pe_section_bytes(&path, b".text"), 3)), rva);
    }
}

#[test]
fn comdat_associative() {
    let t = P::new();
    let root = reference(&t, "key");
    let make_group = |file, parent, child| {
        write(
            &t,
            file,
            X64,
            &[Section::new(".parent", parent, DATA | COMDAT), Section::new(".child", child, DATA | COMDAT)],
            &[
                Symbol::definition(".parent", 1, 1, ANY, 0),
                Symbol::external("key", 1, 0),
                Symbol::definition(".child", 2, 1, ASSOCIATIVE, 1),
            ],
        )
    };
    let first = make_group("first.obj", b"a", b"x");
    let second = make_group("second.obj", b"b", b"y");
    for (a, b, parent, child) in [(&first, &second, b"a", b"x"), (&second, &first, b"b", b"y")] {
        let path = link_image(&t, "associative.exe", &["/opt:ref,noicf"], &[a, b, &root]);
        assert_eq!(pe_section_bytes(&path, b".parent"), parent);
        assert_eq!(pe_section_bytes(&path, b".child"), child);
    }
}

fn rejects_bad_association(parent_flags: u32, first_parent: i16, second_parent: i16) {
    let t = P::new();
    let root = reference(&t, "key");
    let provider = write(
        &t,
        "bad.obj",
        X64,
        &[Section::new(".parent", b"a", parent_flags), Section::new(".child", b"b", DATA | COMDAT)],
        &[
            Symbol::definition(".parent", 1, 1, if first_parent == 0 { ANY } else { ASSOCIATIVE }, first_parent),
            Symbol::external("key", 1, 0),
            Symbol::definition(".child", 2, 1, ASSOCIATIVE, second_parent),
        ],
    );
    let error = run_err(console(&t, "bad.exe").args([&root, &provider]));
    assert!(error.contains("associat") || error.contains("COMDAT"), "{error}");
}

#[test]
fn comdat_associative_loop() {
    rejects_bad_association(DATA | COMDAT, 2, 1);
}

#[test]
fn comdat_associative_non_comdat() {
    let t = P::new();
    let root = reference(&t, "key");
    let provider = write(
        &t,
        "associated.obj",
        X64,
        &[Section::new(".a", b"a", DATA), Section::new(".b", b"b", DATA | COMDAT)],
        &[Symbol::external("key", 1, 0), Symbol::definition(".b", 2, 1, ASSOCIATIVE, 1)],
    );
    let path = link_image(&t, "associated.exe", &[], &[&root, &provider]);
    assert_eq!(pe_section_bytes(&path, b".a"), b"a");
    assert_eq!(pe_section_bytes(&path, b".b"), b"b");
}

#[test]
fn comdat_associative_out_of_bounds() {
    rejects_bad_association(DATA | COMDAT, 0, 127);
}

fn common_vs_definition(comdat: bool) {
    let t = P::new();
    let common = write(&t, "common.obj", X64, &[], &[Symbol::external("key", 0, 4)]);
    let definition = if comdat {
        provider(&t, "definition.obj", ".data", b"test", LARGEST)
    } else {
        write(&t, "definition.obj", X64, &[Section::new(".data", b"test", DATA)], &[Symbol::external("key", 1, 0)])
    };
    let root = reference(&t, "key");
    for [a, b] in [[&common, &definition], [&definition, &common]] {
        let path = link_image(&t, "common.exe", &[], &[a, b, &root]);
        let (rva, bytes) = pe_section(&path, b".data");
        assert!(bytes.starts_with(b"test") && bytes[4..].iter().all(|&byte| byte == 0));
        assert_eq!(u64::from(Le::get_at::<u32>(&pe_section_bytes(&path, b".text"), 3)), rva);
    }
}

#[test]
fn communal_var_vs_regular() {
    common_vs_definition(false);
}

#[test]
fn communal_var_vs_regular_comdat() {
    common_vs_definition(true);
}

fn vftable_reference(t: &P, offset: u32, force_selected: bool) -> std::path::PathBuf {
    let mut relocations = vec![(0, 2, ADDR64)];
    if force_selected {
        relocations.push((8, 4, ADDR64));
    }
    let mut symbols = vec![
        Symbol::definition(".rdata", 1, 16, ANY, 0),
        Symbol::external("??_7X@@6B@", 1, offset),
        Symbol::external("entry", 3, 0),
    ];
    if force_selected {
        symbols.push(Symbol::external("force_selected", 0, 0));
    }
    write(
        t,
        "ref.obj",
        X64,
        &[
            Section::new(".rdata", &[0; 16], READ_ONLY | COMDAT),
            Section::new(".data", &[0; 16], DATA).with_relocations(&relocations),
            Section::new(".text", b"\x48\x8d\x05\0\0\0\0\xc3", CODE).with_relocations(&[(3, 2, REL32)]),
        ],
        &symbols,
    )
}

fn assert_vftable_reference(path: &std::path::Path, offset: u64) {
    let image = fs::read(path).unwrap();
    let base_at = optional_header(&image) + 24;
    let base = u64::from_le_bytes(image[base_at..base_at + 8].try_into().unwrap());
    let target_rva = pe_section(path, b".rdata").0 + offset;
    let pointer = pe_section_bytes(path, b".data");
    assert_eq!(u64::from_le_bytes(pointer[..8].try_into().unwrap()), base + target_rva);
    let (text_rva, text) = pe_section(path, b".text");
    let displacement = i32::from_le_bytes(text[3..7].try_into().unwrap());
    assert_eq!((text_rva + 7).checked_add_signed(i64::from(displacement)), Some(target_rva));
}

fn comdat_reference(leader_offset: u32, reference_offset: u32) {
    let t = P::new();
    let leader = write(
        &t,
        "leader.obj",
        X64,
        &[Section::new(".rdata", &[0; 16], READ_ONLY | COMDAT)],
        &[Symbol::definition(".rdata", 1, 16, ANY, 0), Symbol::external("??_7X@@6B@", 1, leader_offset)],
    );
    let refs = vftable_reference(&t, reference_offset, false);
    let path = link_image(&t, "vftable.exe", &["/opt:ref,noicf"], &[&leader, &refs]);
    assert_vftable_reference(&path, leader_offset.into());
}

#[test]
fn comdat_external_symbol_at_nonzero_offset() {
    comdat_reference(8, 8);
}

#[test]
fn comdat_external_symbol_at_zero_offset() {
    comdat_reference(0, 0);
}

#[test]
fn comdat_external_symbol_uses_leader_offset() {
    comdat_reference(8, 0);
}

#[test]
fn comdat_largest_external_symbol_uses_selected_offset() {
    let t = P::new();
    let selected = object(
        X64,
        &[Section::new(".rdata", &[0; 24], READ_ONLY | COMDAT), Section::new(".text", b"\xc3", CODE)],
        &[
            Symbol::definition(".rdata", 1, 24, LARGEST, 0),
            Symbol::external("??_7X@@6B@", 1, 8),
            Symbol::external("force_selected", 2, 0),
        ],
    );
    let lib = archive(&t, "selected.lib", &[("selected.obj", &selected, &["??_7X@@6B@", "force_selected"])], true);
    let refs = vftable_reference(&t, 0, true);
    let path = link_image(&t, "selected.exe", &["/include:force_selected", "/opt:ref,noicf"], &[&refs, &lib]);
    assert_vftable_reference(&path, 8);
}

#[test]
fn comdat_with_offset() {
    let t = P::new();
    let winner = write(
        &t,
        "large.obj",
        X64,
        &[Section::new(".rdata", b"1Hello, World!\0", READ_ONLY | COMDAT)],
        &[Symbol::definition(".rdata", 1, 15, LARGEST, 0), Symbol::external("key", 1, 1)],
    );
    let loser = provider(&t, "small.obj", ".rdata", b"Hello, World!\0", LARGEST);
    let path = link_image(&t, "offset.exe", &[], &[&winner, &loser, &reference(&t, "key")]);
    let (data, payload) = pe_section(&path, b".rdata");
    assert_eq!(&payload, b"1Hello, World!\0");
    assert_eq!(u64::from(Le::get_at::<u32>(&pe_section_bytes(&path, b".text"), 3)), data + 1);
}

#[test]
#[ignore = "Bald rejects this local relocation into the discarded COMDAT"]
fn reloc_against_removed_comdat() {
    let t = P::new();
    let winner = provider(&t, "winner.obj", ".rdata", b"1Hello, World!\0", LARGEST);
    let loser = write(
        &t,
        "loser.obj",
        X64,
        &[
            Section::new(".rdata", b"H\0\0", DATA | COMDAT),
            Section::new(".data", &[0; 4], DATA).with_relocations(&[(0, 3, ADDR32NB)]),
        ],
        &[Symbol::definition(".rdata", 1, 3, LARGEST, 0), Symbol::external("key", 1, 0), Symbol::local("static", 1, 2)],
    );
    let path = link_image(&t, "relocation.exe", &[], &[&winner, &loser, &reference(&t, "key")]);
    let rva = pe_section(&path, b".rdata").0;
    assert_eq!(u64::from(Le::get_at::<u32>(&pe_section_bytes(&path, b".data"), 0)), rva + 2);
}

#[test]
fn zero_length_comdat_referenced_by_reloc() {
    let t = P::new();
    let refs = write(
        &t,
        "refs.obj",
        X64,
        &[
            Section::new(".rdata$a", b"xy", READ_ONLY),
            Section::new(".rdata$b", b"", READ_ONLY | COMDAT),
            Section::new(".data", &[0; 8], DATA).with_relocations(&[(0, 2, ADDR64)]),
        ],
        &[Symbol::definition(".rdata$b", 2, 0, ANY, 0), Symbol::external("EMPTY", 2, 0)],
    );
    let path = link_image(&t, "empty.exe", &["/opt:ref"], &[&entry(&t), &refs]);
    let (rva, read_only) = pe_section(&path, b".rdata");
    assert_eq!(&read_only, b"xy");
    let pointer = pe_section_bytes(&path, b".data");
    assert_eq!(u64::from_le_bytes(pointer[..8].try_into().unwrap()), 0x1_4000_0000 + rva + 2);
}

#[test]
#[ignore = "Bald does not prefer COMDAT ANY entries with a nonzero prefix"]
fn comdat_any_nonzero_prefix() {
    let t = P::new();
    let plain: &[u8] = b"\xb8\x01\0\0\0\xc3";
    let zero: &[u8] = b"\0\0\0\0\xb8\x02\0\0\0\xc3";
    let nonzero: &[u8] = b"\0\0\0\xa5\xb8\x03\0\0\0\xc3";
    let nonzero2: &[u8] = b"\x5a\0\0\0\xb8\x04\0\0\0\xc3";
    for (payloads, offsets, selections, fixed_winner) in [
        ([plain, nonzero], [0, 4], [ANY, ANY], Some(1)),
        ([zero, nonzero], [4, 4], [ANY, ANY], Some(1)),
        ([nonzero, nonzero2], [4, 4], [ANY, ANY], None),
        ([plain, zero], [0, 4], [ANY, ANY], None),
        ([plain, plain], [0, 0], [ANY, ANY], None),
        ([zero, zero], [4, 4], [ANY, ANY], None),
        ([plain, nonzero], [7, 4], [ANY, ANY], Some(1)),
        ([plain, nonzero], [u32::MAX, 4], [ANY, ANY], Some(1)),
        ([zero, nonzero], [4, 4], [LARGEST, LARGEST], None),
        ([zero, nonzero], [4, 4], [SAME_SIZE, SAME_SIZE], None),
        ([zero, nonzero], [4, 4], [ANY, LARGEST], None),
    ] {
        let [first, second] = [0, 1].map(|i| {
            write(
                &t,
                if i == 0 { "first.obj" } else { "second.obj" },
                X64,
                &[Section::new(".text", payloads[i], CODE | COMDAT)],
                &[
                    Symbol::definition(".text", 1, payloads[i].len() as u32, selections[i], 0),
                    Symbol::external("entry", 1, offsets[i]),
                ],
            )
        });
        for (reverse, inputs) in [[&first, &second], [&second, &first]].into_iter().enumerate() {
            let path = link_image(&t, "prefix.exe", &["/opt:ref,noicf"], &inputs.map(|path| path.as_path()));
            let image = fs::read(&path).unwrap();
            let entry = Le::get_at::<u32>(&image, optional_header(&image) + 16);
            let (rva, text) = pe_section(&path, b".text");
            let winner = fixed_winner.unwrap_or(reverse);
            assert_eq!(u64::from(entry), rva + u64::from(offsets[winner]));
            assert_eq!(text, payloads[winner], "{offsets:?}, {selections:?}, reversed={reverse}");
        }
    }
}

#[test]
#[ignore = "Bald prefers the COMDAT definition to the larger common"]
fn comdat_vs_larger_common() {
    use super::image::section_header;

    let t = P::new();
    let defined = provider(&t, "defined.obj", ".rdata", &[1, 2, 3, 4], ANY);
    let common = write(&t, "common.obj", X64, &[], &[Symbol::external("key", 0, 16)]);
    let root = reference(&t, "key");
    for [a, b] in [[&defined, &common], [&common, &defined]] {
        let path = link_image(&t, "common.exe", &["/opt:noref,noicf"], &[a, b, &root]);
        let image = fs::read(&path).unwrap();
        let header = section_header(&image, b".data");
        let rva = Le::get_at::<u32>(header, 12);
        let extent = Le::get_at::<u32>(header, 8);
        let target = Le::get_at::<u32>(&pe_section_bytes(&path, b".text"), 3);
        assert!(extent >= 16);
        assert!((rva..rva + extent).contains(&target));
    }
}

#[test]
fn opt_ref_dangling_section() {
    let t = P::new();
    let a = write(
        &t,
        "a.obj",
        X64,
        &[Section::new(".data", b"A0000\0", DATA | COMDAT).with_relocations(&[(0, 0, ADDR32NB)])],
        &[Symbol::external("q", 0, 0), Symbol::definition(".data", 1, 6, LARGEST, 0), Symbol::external("f", 1, 0)],
    );
    let b = object(
        X64,
        &[Section::new(".q", &[1, 2, 3, 4], DATA), Section::new(".data", b"BBBBBBBBBBBBBBB\0", DATA | COMDAT)],
        &[Symbol::external("q", 1, 0), Symbol::definition(".data", 2, 16, LARGEST, 0), Symbol::external("f", 2, 0)],
    );
    let lib = archive(&t, "b.lib", &[("b.obj", &b, &["f", "q"])], true);
    let path = link_image(&t, "dangling.exe", &[], &[&reference(&t, "f"), &a, &lib]);
    assert_eq!(pe_section_bytes(&path, b".q"), &[1, 2, 3, 4]);
    assert_eq!(pe_section_bytes(&path, b".data"), b"BBBBBBBBBBBBBBB\0");
}

#[test]
#[ignore = "Bald omits the zero-length section targeted by the local relocation"]
fn zero_length_static_comdat_referenced_by_reloc() {
    let t = P::new();
    let input = write(
        &t,
        "empty.obj",
        X64,
        &[
            Section::new(".rdata", b"", READ_ONLY | COMDAT),
            Section::new(".text", b"\x48\x8d\x05\0\0\0\0\xc3", CODE | COMDAT).with_relocations(&[(3, 2, REL32)]),
        ],
        &[
            Symbol::definition(".rdata", 1, 0, NO_DUPLICATES, 0),
            Symbol::local("EMPTY", 1, 0),
            Symbol::definition(".text", 2, 8, NO_DUPLICATES, 0),
            Symbol::external("entry", 2, 0),
        ],
    );
    link_image(&t, "static-empty.exe", &["/opt:ref,noicf"], &[&input]);
}
