use std::{fs, path::Path};

use bald_binary_read::endian::{ByteOrder, Le};
use bald_test_support_pe::pe::{P, assert_ok, pe_has_section, pe_section, pe_section_bytes, run_err};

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
    // RAD redirects the local relocation to the surviving COMDAT.
    let error = run_err(console(&t, "relocation.exe").args([&winner, &loser, &reference(&t, "key")]));
    assert!(error.contains("relocation against local symbol `static` in a discarded section"), "{error}");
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
fn comdat_any_nonzero_prefix() {
    let t = P::new();
    let plain: &[u8] = b"\xb8\x01\0\0\0\xc3";
    let zero: &[u8] = b"\0\0\0\0\xb8\x02\0\0\0\xc3";
    let nonzero: &[u8] = b"\0\0\0\xa5\xb8\x03\0\0\0\xc3";
    let nonzero2: &[u8] = b"\x5a\0\0\0\xb8\x04\0\0\0\xc3";
    // RAD can prefer a COMDAT ANY copy with a nonzero prefix.
    for (payloads, offsets, selections) in [
        ([plain, nonzero], [0, 4], [ANY, ANY]),
        ([zero, nonzero], [4, 4], [ANY, ANY]),
        ([nonzero, nonzero2], [4, 4], [ANY, ANY]),
        ([plain, zero], [0, 4], [ANY, ANY]),
        ([plain, plain], [0, 0], [ANY, ANY]),
        ([zero, zero], [4, 4], [ANY, ANY]),
        ([plain, nonzero], [7, 4], [ANY, ANY]),
        ([plain, nonzero], [u32::MAX, 4], [ANY, ANY]),
        ([zero, nonzero], [4, 4], [LARGEST, LARGEST]),
        ([zero, nonzero], [4, 4], [SAME_SIZE, SAME_SIZE]),
        ([zero, nonzero], [4, 4], [ANY, LARGEST]),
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
        for (winner, inputs) in
            [[first.as_path(), second.as_path()], [second.as_path(), first.as_path()]].into_iter().enumerate()
        {
            if offsets[winner] as usize >= payloads[winner].len() {
                let error = run_err(console(&t, "bad-prefix.exe").arg("/opt:ref,noicf").args(inputs));
                assert!(error.contains("entry symbol `entry` is outside its defining section"), "{error}");
                continue;
            }
            let path = link_image(&t, "prefix.exe", &["/opt:ref,noicf"], &inputs);
            let image = fs::read(&path).unwrap();
            let entry = Le::get_at::<u32>(&image, optional_header(&image) + 16);
            let (rva, text) = pe_section(&path, b".text");
            assert_eq!(u64::from(entry), rva + u64::from(offsets[winner]));
            assert_eq!(text, payloads[winner], "{offsets:?}, {selections:?}, first input={winner}");
        }
    }
}

const AUTORTFM_TAG: u64 = 0xa273_0000_0000_0000;

fn autortfm_object(anchor: &str, marker: u8, prefix: &[u8], relocs: &[(u32, u32, u16)], selection: u8) -> Vec<u8> {
    let code = [prefix, &[0xb8, marker, 0, 0, 0, 0xc3]].concat();
    object(
        X64,
        &[
            Section::new(".text", &code, CODE | COMDAT).with_relocations(relocs),
            Section::new(".text$z", b"\xb8\x4d\0\0\0\xc3\xc3", CODE),
        ],
        &[
            Symbol::definition(".text", 1, code.len() as u32, selection, 0),
            Symbol::external("entry", 1, prefix.len() as u32).function(),
            Symbol::local("closed", 2, 0).function(),
            Symbol::external(anchor, 2, 6).function(),
        ],
    )
}

fn assert_autortfm_entry(path: &Path, marker: u8, tag_distance: Option<usize>) {
    let image = fs::read(path).unwrap();
    let optional = optional_header(&image);
    let entry = u64::from(Le::get_at::<u32>(&image, optional + 16));
    let (rva, text) = pe_section(path, b".text");
    let offset = (entry - rva) as usize;
    assert_eq!(text[offset..offset + 6], [0xb8, marker, 0, 0, 0, 0xc3]);
    if let Some(distance) = tag_distance {
        let encoded = Le::get_at::<u64>(&text, offset - distance);
        assert_eq!(encoded & 0xffff_0000_0000_0000, AUTORTFM_TAG);
        let target_va = encoded & 0x0000_ffff_ffff_ffff;
        let base = Le::get_at::<u64>(&image, optional + 24);
        let closed = (target_va - base - rva) as usize;
        assert_eq!(text[closed..closed + 6], *b"\xb8\x4d\0\0\0\xc3");
    }
}

#[test]
fn comdat_any_autortfm_prefers_validated_tag() {
    let t = P::new();
    let tag = AUTORTFM_TAG.to_le_bytes();
    let ubsan = [0xfe, 0xca, 0x05, 0xc1, 1, 2, 3, 4];
    let tagged_ubsan = [tag, ubsan].concat();
    let reloc = [(0, 3, ADDR64)];
    // RAD #939 treats any nonzero prefix as instrumentation.
    for (first, second, distance) in [
        (&[][..], &tag[..], 8),
        (&[0; 8], &tag, 8),
        (&ubsan, &tag, 8),
        (&tag, &tag, 8), // The first copy lacks a relocation.
        (&ubsan, &tagged_ubsan, 16),
    ] {
        let plain = autortfm_object("force_plain", 1, first, &[], ANY);
        let tagged = autortfm_object("force_tagged", 2, second, &reloc, ANY);
        let a = t.path("plain.obj");
        let b = t.path("tagged.obj");
        fs::write(&a, &plain).unwrap();
        fs::write(&b, &tagged).unwrap();
        let a_lib = archive(&t, "plain.lib", &[("plain.obj", &plain, &["entry", "force_plain"])], true);
        let b_lib = archive(&t, "tagged.lib", &[("tagged.obj", &tagged, &["entry", "force_tagged"])], true);
        for [a, b] in [[&a, &b], [&a_lib, &b_lib]] {
            for order in [[a, b], [b, a]] {
                let path = link_image(
                    &t,
                    "tag.exe",
                    &["/include:force_plain", "/include:force_tagged", "/opt:ref,noicf"],
                    &order.map(|path| path.as_path()),
                );
                assert_autortfm_entry(&path, 2, Some(distance));
            }
        }
    }

    let a = t.path("plain.obj");
    let b = t.path("tagged.obj");
    let c = t.path("control.obj");
    fs::write(&a, autortfm_object("force_plain", 1, &[], &[], ANY)).unwrap();
    fs::write(&b, autortfm_object("force_tagged", 2, &tagged_ubsan, &reloc, ANY)).unwrap();
    fs::write(&c, autortfm_object("force_control", 3, &[0; 8], &[], LARGEST)).unwrap();
    let largest = link_image(&t, "largest.exe", &["/opt:ref,noicf"], &[&a, &b, &c]);
    assert_autortfm_entry(&largest, 3, None);
    fs::write(&c, autortfm_object("force_control", 3, &tagged_ubsan, &reloc, ANY)).unwrap();
    for (order, marker) in [([&a, &b, &c], 2), ([&a, &c, &b], 3)] {
        let path = link_image(&t, "tie.exe", &["/opt:ref,noicf"], &order.map(|path| path.as_path()));
        assert_autortfm_entry(&path, marker, Some(16));
    }
}

#[test]
fn autortfm_prefix_changes_force_comdat_reselection() {
    let t = P::new();
    let a = t.path("plain.obj");
    let b = t.path("changing.obj");
    let out = t.path("changing.exe");
    fs::write(&a, autortfm_object("force_plain", 1, &[], &[], ANY)).unwrap();
    let cached = || {
        let output = console(&t, "changing.exe")
            .env("BALD_CACHE", t.path("cache"))
            .args(["/incremental", "/opt:noref,noicf", "--stats"])
            .args([&a, &b])
            .output()
            .unwrap();
        assert_ok(&output);
        String::from_utf8_lossy(&output.stderr).into_owned()
    };
    for (prefix, winner, distance) in [(0u64, 1, None), (AUTORTFM_TAG, 2, Some(8)), (0u64, 1, None)] {
        fs::write(&b, autortfm_object("force_other", 2, &prefix.to_le_bytes(), &[(0, 3, ADDR64)], ANY)).unwrap();
        cached();
        assert_autortfm_entry(&out, winner, distance);
        let stats = cached();
        assert!(stats.contains("null-link"), "{stats}");
    }
}

#[test]
fn comdat_vs_larger_common() {
    let t = P::new();
    let defined = provider(&t, "defined.obj", ".rdata", &[1, 2, 3, 4], ANY);
    let common = write(&t, "common.obj", X64, &[], &[Symbol::external("key", 0, 16)]);
    let root = reference(&t, "key");
    // RAD resolves the reference to the larger common allocation.
    for [a, b] in [[&defined, &common], [&common, &defined]] {
        let path = link_image(&t, "common.exe", &["/opt:noref,noicf"], &[a, b, &root]);
        let (rva, bytes) = pe_section(&path, b".rdata");
        let target = Le::get_at::<u32>(&pe_section_bytes(&path, b".text"), 3);
        assert_eq!(bytes, [1, 2, 3, 4]);
        assert_eq!(u64::from(target), rva);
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
