use bald_test_support_pe::pe::{P, pe_section, pe_section_bytes};

use super::coff::{ADDR64, CODE, COMDAT, DATA, READ_ONLY, REL32, Section, Symbol, X64, link_image, write};

const NO_DUPLICATES: u8 = 1;
const ANY: u8 = 2;
const ASSOCIATIVE: u8 = 5;
const CALL: &[u8] = b"\xe8\0\0\0\0\xc3";
const RETURN: &[u8] = b"\x48\xc7\xc0\x01\0\0\0\xc3";

fn addresses(t: &P, sections: &[Section<'_>], symbols: &[Symbol<'_>], targets: &[u32], icf: bool) -> Vec<u64> {
    let data = vec![0; 8 * targets.len()];
    let relocs: Vec<_> = targets.iter().enumerate().map(|(i, &target)| ((i * 8) as u32, target, ADDR64)).collect();
    let mut all_sections = Vec::with_capacity(sections.len() + 2);
    all_sections.extend_from_slice(sections);
    all_sections.push(Section::new(".text", b"\xc3", CODE));
    all_sections.push(Section::new(".data", &data, DATA).with_relocations(&relocs));
    let mut all_symbols = Vec::with_capacity(symbols.len() + 2);
    all_symbols.extend_from_slice(symbols);
    all_symbols.push(Symbol::external("entry", sections.len() as i16 + 1, 0));
    all_symbols.push(Symbol::external("addresses", sections.len() as i16 + 2, 0));
    let input = write(t, "icf.obj", X64, &all_sections, &all_symbols);
    let mode = if icf { "/opt:ref,icf" } else { "/opt:ref,noicf" };
    let image = link_image(t, "icf.exe", &[mode, "/include:addresses"], &[&input]);
    let data = pe_section_bytes(&image, b".data");
    assert_eq!(data.len(), targets.len() * 8);
    let addresses: Vec<_> = data.as_chunks::<8>().0.iter().copied().map(u64::from_le_bytes).collect();
    assert!(addresses.iter().all(|&addr| addr != 0));
    addresses
}

fn key(section: i16, name: &str, len: usize) -> [Symbol<'_>; 2] {
    [Symbol::definition(".text$mn", section, len as u32, NO_DUPLICATES, 0), Symbol::external(name, section, 0)]
}

#[test]
fn icf_fold_two_funcs() {
    let t = P::new();
    let sections = [Section::new(".text$mn", RETURN, CODE | COMDAT), Section::new(".text$mn", RETURN, CODE | COMDAT)];
    let symbols = [key(1, "a", RETURN.len()), key(2, "b", RETURN.len())].concat();
    let without = addresses(&t, &sections, &symbols, &[2, 5], false);
    let with = addresses(&t, &sections, &symbols, &[2, 5], true);
    assert_ne!(without[0], without[1]);
    assert_eq!(with[0], with[1]);
}

#[test]
fn icf_fold_with_largest_align() {
    let t = P::new();
    for [a_align, b_align] in [[3, 4], [4, 3]] {
        let flags = (CODE & !0x00f0_0000) | COMDAT;
        let sections = [
            Section::new(".text$mn", RETURN, flags | (a_align << 20)),
            Section::new(".text$mn", RETURN, flags | (b_align << 20)),
        ];
        let symbols = [key(1, "a", RETURN.len()), key(2, "b", RETURN.len())].concat();
        let linked = addresses(&t, &sections, &symbols, &[2, 5], true);
        assert_eq!(linked[0], linked[1]);
        assert_eq!(linked[0] % 8, 0);
    }
}

#[test]
fn icf_cyclic_icf() {
    let t = P::new();
    let sections = [
        Section::new(".text$mn", CALL, CODE | COMDAT).with_relocations(&[(1, 5, REL32)]),
        Section::new(".text$mn", CALL, CODE | COMDAT).with_relocations(&[(1, 2, REL32)]),
    ];
    let symbols = [key(1, "a", CALL.len()), key(2, "b", CALL.len())].concat();
    let linked = addresses(&t, &sections, &symbols, &[2, 5], true);
    assert_eq!(linked[0], linked[1]);
    let image = t.path("icf.exe");
    let base = 0x1_4000_0000;
    let (text_rva, text) = pe_section(&image, b".text");
    let offset = (linked[0] - base - text_rva) as usize;
    assert_eq!(&text[offset..offset + 6], b"\xe8\xfb\xff\xff\xff\xc3");
}

#[test]
fn icf_nonzero_local_reloc_targets_do_not_fold() {
    let t = P::new();
    let code = b"\x48\x8d\x05\0\0\0\0\xc3\x90";
    let sections = [
        Section::new(".text$mn", code, CODE | COMDAT).with_relocations(&[(3, 6, REL32)]),
        Section::new(".text$mn", code, CODE | COMDAT).with_relocations(&[(3, 7, REL32)]),
    ];
    let mut symbols = [key(1, "a", code.len()), key(2, "b", code.len())].concat();
    symbols.extend([Symbol::local("local_a", 1, 7), Symbol::local("local_b", 2, 8)]);
    let linked = addresses(&t, &sections, &symbols, &[2, 5], true);
    assert_ne!(linked[0], linked[1]);
}

#[test]
fn icf_multihop_reloc_target_colors_do_not_fold() {
    let t = P::new();
    let other = b"\x48\xc7\xc0\x02\0\0\0\xc3";
    let sections = [
        Section::new(".text$mn", CALL, CODE | COMDAT).with_relocations(&[(1, 8, REL32)]),
        Section::new(".text$mn", CALL, CODE | COMDAT).with_relocations(&[(1, 11, REL32)]),
        Section::new(".text$mn", CALL, CODE | COMDAT).with_relocations(&[(1, 14, REL32)]),
        Section::new(".text$mn", CALL, CODE | COMDAT).with_relocations(&[(1, 17, REL32)]),
        Section::new(".text$mn", RETURN, CODE | COMDAT),
        Section::new(".text$mn", other, CODE | COMDAT),
    ];
    let symbols = [
        key(1, "top_a", CALL.len()),
        key(2, "top_b", CALL.len()),
        key(3, "mid_a", CALL.len()),
        key(4, "mid_b", CALL.len()),
        key(5, "leaf_a", RETURN.len()),
        key(6, "leaf_b", other.len()),
    ]
    .concat();
    let linked = addresses(&t, &sections, &symbols, &[2, 5, 8, 11, 14, 17], true);
    for pair in linked.as_chunks::<2>().0 {
        assert_ne!(pair[0], pair[1]);
    }
}

#[test]
fn icf_fold_diamond() {
    let t = P::new();
    let sections = [
        Section::new(".text$mn", CALL, CODE | COMDAT).with_relocations(&[(1, 8, REL32)]),
        Section::new(".text$mn", CALL, CODE | COMDAT).with_relocations(&[(1, 11, REL32)]),
        Section::new(".text$mn", CALL, CODE | COMDAT).with_relocations(&[(1, 14, REL32)]),
        Section::new(".text$mn", CALL, CODE | COMDAT).with_relocations(&[(1, 14, REL32)]),
        Section::new(".text$mn", RETURN, CODE | COMDAT),
    ];
    let symbols = [
        key(1, "top_a", CALL.len()),
        key(2, "top_b", CALL.len()),
        key(3, "mid_a", CALL.len()),
        key(4, "mid_b", CALL.len()),
        key(5, "leaf", RETURN.len()),
    ]
    .concat();
    let linked = addresses(&t, &sections, &symbols, &[2, 5, 8, 11, 14], true);
    assert_eq!(linked[0], linked[1]);
    assert_eq!(linked[2], linked[3]);
    assert_ne!(linked[0], linked[2]);
    assert_ne!(linked[2], linked[4]);
}

#[test]
fn icf_associative_child_prevents_fold() {
    let t = P::new();
    let sections = [
        Section::new(".text$mn", b"\xc3", CODE | COMDAT),
        Section::new(".text$mn", b"\xc3", CODE | COMDAT),
        Section::new(".xdata", &[1, 2, 3, 4], READ_ONLY | COMDAT),
        Section::new(".xdata", &[4, 3, 2, 1], READ_ONLY | COMDAT),
    ];
    let mut symbols = [key(1, "a", 1), key(2, "b", 1)].concat();
    symbols.extend([
        Symbol::definition(".xdata", 3, 4, ASSOCIATIVE, 1),
        Symbol::definition(".xdata", 4, 4, ASSOCIATIVE, 2),
    ]);
    let linked = addresses(&t, &sections, &symbols, &[2, 5], true);
    assert_ne!(linked[0], linked[1]);
}

#[test]
fn icf_identical_bytes_different_color_spaces_do_not_fold() {
    let t = P::new();
    let sections =
        [Section::new(".text$mn", b"\xc3", CODE | COMDAT), Section::new(".rdata$mn", b"\xc3", READ_ONLY | COMDAT)];
    let mut symbols = key(1, "code", 1).to_vec();
    symbols.extend([Symbol::definition(".rdata$mn", 2, 1, NO_DUPLICATES, 0), Symbol::external("??_7type@@6B@", 2, 0)]);
    let linked = addresses(&t, &sections, &symbols, &[2, 5], true);
    assert_ne!(linked[0], linked[1]);
}

#[test]
#[ignore = "Bald preserves distinct ordinary read-only COMDAT addresses for IMAGE_COMDAT_SELECT_ANY"]
fn icf_readonly_non_vftable_data_policy() {
    let t = P::new();
    let data = [1, 2, 3, 4];
    let sections = [Section::new(".rdata$mn", &data, READ_ONLY | COMDAT); 4];
    let symbols: Vec<_> = [("a", NO_DUPLICATES), ("b", NO_DUPLICATES), ("c", ANY), ("d", ANY)]
        .into_iter()
        .enumerate()
        .flat_map(|(i, (name, kind))| {
            let section = i as i16 + 1;
            [Symbol::definition(".rdata$mn", section, 4, kind, 0), Symbol::external(name, section, 0)]
        })
        .collect();
    let linked = addresses(&t, &sections, &symbols, &[2, 5, 8, 11], true);
    assert_ne!(linked[0], linked[1]);
    assert_eq!(linked[2], linked[3]);
}

#[test]
fn icf_same_but_different() {
    let t = P::new();
    let sections = [
        Section::new(".text$mn", CALL, CODE | COMDAT).with_relocations(&[(1, 8, REL32)]),
        Section::new(".text$mn", CALL, CODE | COMDAT).with_relocations(&[(1, 11, REL32)]),
        Section::new(".text$mn", RETURN, CODE | COMDAT),
        Section::new(".text$mn", b"\x48\xc7\xc0\x02\0\0\0\xc3", CODE | COMDAT),
    ];
    let symbols = [
        key(1, "call_one", CALL.len()),
        key(2, "call_two", CALL.len()),
        key(3, "one", RETURN.len()),
        key(4, "two", RETURN.len()),
    ]
    .concat();
    let linked = addresses(&t, &sections, &symbols, &[2, 5, 8, 11], true);
    assert_ne!(linked[0], linked[1]);
    assert_ne!(linked[2], linked[3]);
}

#[test]
fn icf_vftable_and_vbtable_policy() {
    let t = P::new();
    let bytes = [0x10u8; 8];
    let names = [
        ("??_7A@@6B@", READ_ONLY),
        ("??_7B@@6B@", READ_ONLY),
        ("??_8A@@7B@", READ_ONLY),
        ("??_8B@@7B@", READ_ONLY),
        ("regular_a", READ_ONLY),
        ("regular_b", READ_ONLY),
        ("writable_a", DATA),
        ("writable_b", DATA),
    ];
    let sections: Vec<_> = names.iter().map(|&(_, flags)| Section::new(".rdata$mn", &bytes, flags | COMDAT)).collect();
    let symbols: Vec<_> = names
        .iter()
        .enumerate()
        .flat_map(|(i, &(name, _))| {
            let section = i as i16 + 1;
            [Symbol::definition(".rdata$mn", section, 8, NO_DUPLICATES, 0), Symbol::external(name, section, 0)]
        })
        .collect();
    let linked = addresses(&t, &sections, &symbols, &[2, 5, 8, 11, 14, 17, 20, 23], true);
    assert_eq!(linked[0], linked[1]);
    for pair in linked[2..].as_chunks::<2>().0 {
        assert_ne!(pair[0], pair[1]);
    }
}

fn unwind_addresses(same_function: bool) -> Vec<u64> {
    let t = P::new();
    let other: &[u8] = if same_function { RETURN } else { b"\x48\xc7\xc0\x02\0\0\0\xc3" };
    let unwind = [1, 0, 0, 0];
    let pdata = [0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0];
    let sections = [
        Section::new(".text$mn", RETURN, CODE | COMDAT),
        Section::new(".text$mn", other, CODE | COMDAT),
        Section::new(".xdata", &unwind, READ_ONLY | COMDAT),
        Section::new(".xdata", &unwind, READ_ONLY | COMDAT),
        Section::new(".pdata", &pdata, READ_ONLY | COMDAT).with_relocations(&[(0, 2, 3), (4, 2, 3), (8, 8, 3)]),
        Section::new(".pdata", &pdata, READ_ONLY | COMDAT).with_relocations(&[(0, 5, 3), (4, 5, 3), (8, 11, 3)]),
    ];
    let mut symbols = [key(1, "a", RETURN.len()), key(2, "b", other.len())].concat();
    for (section, name, symbol, size) in [
        (3, ".xdata", "unwind_a", 4),
        (4, ".xdata", "unwind_b", 4),
        (5, ".pdata", "pdata_a", 12),
        (6, ".pdata", "pdata_b", 12),
    ] {
        symbols
            .extend([Symbol::definition(name, section, size, NO_DUPLICATES, 0), Symbol::external(symbol, section, 0)]);
    }
    addresses(&t, &sections, &symbols, &[14, 17, 8, 11], true)
}

#[test]
fn icf_pdata_xdata_fold() {
    let linked = unwind_addresses(true);
    assert_eq!(linked[0], linked[1]);
    assert_eq!(linked[2], linked[3]);
}

#[test]
fn icf_pdata_differs_by_function_color() {
    let linked = unwind_addresses(false);
    assert_ne!(linked[0], linked[1]);
}

#[test]
#[ignore = "Bald rejects the local relocation to the discarded duplicate COMDAT"]
fn icf_comdat_reloc_targets_fold() {
    let t = P::new();
    let data = [0u8];
    let bytes = b"\x48\xb8\0\0\0\0\0\0\0\0\xc3";
    let objects: Vec<_> = [("a.obj", "fn_a"), ("b.obj", "fn_b")]
        .into_iter()
        .map(|(file, name)| {
            write(
                &t,
                file,
                X64,
                &[
                    Section::new(".text$mn", bytes, CODE | COMDAT).with_relocations(&[(2, 6, ADDR64)]),
                    Section::new(".rdata", &data, READ_ONLY | COMDAT),
                ],
                &[
                    Symbol::definition(".text$mn", 1, bytes.len() as u32, NO_DUPLICATES, 0),
                    Symbol::definition(".rdata", 2, data.len() as u32, ANY, 0),
                    Symbol::external(name, 1, 0),
                    Symbol::external("shared", 2, 0),
                    Symbol::local("shared_local", 2, 0),
                ],
            )
        })
        .collect();
    let entry = write(
        &t,
        "root.obj",
        X64,
        &[
            Section::new(".text", b"\xc3", CODE),
            Section::new(".data", &[0; 16], DATA).with_relocations(&[(0, 1, ADDR64), (8, 2, ADDR64)]),
        ],
        &[
            Symbol::external("entry", 1, 0),
            Symbol::external("fn_a", 0, 0),
            Symbol::external("fn_b", 0, 0),
            Symbol::external("addresses", 2, 0),
        ],
    );
    let path = link_image(&t, "icf.exe", &["/opt:ref,icf", "/include:addresses"], &[&entry, &objects[0], &objects[1]]);
    let data = pe_section_bytes(&path, b".data");
    assert_ne!(&data[..8], &[0; 8]);
    assert_eq!(&data[..8], &data[8..16]);
}
