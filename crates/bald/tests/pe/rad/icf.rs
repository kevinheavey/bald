use std::collections::BTreeSet;

use bald_coff_types::{IMAGE_SCN_MEM_EXECUTE, IMAGE_SCN_MEM_WRITE};
use bald_test_support_pe::pe::{P, pe_section, pe_section_bytes, run_err};

use super::coff::{
    ADDR64, CODE, COMDAT, DATA, READ_ONLY, REL32, REMOVE, Section, Symbol, X64, console, link_image, write,
};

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
fn icf_readonly_non_vftable_data_policy() {
    let t = P::new();
    let data = [1, 2, 3, 4];
    let mut sections = vec![Section::new(".rdata$mn", &data, READ_ONLY | COMDAT); 4];
    let symbols: Vec<_> = [("a", NO_DUPLICATES), ("b", NO_DUPLICATES), ("c", ANY), ("d", ANY)]
        .into_iter()
        .enumerate()
        .flat_map(|(i, (name, kind))| {
            let section = i as i16 + 1;
            [Symbol::definition(".rdata$mn", section, 4, kind, 0), Symbol::external(name, section, 0)]
        })
        .collect();
    let targets = [2, 5, 8, 11];
    // RAD folds the ANY pair even without an address-significance table.
    let mut distinct = addresses(&t, &sections, &symbols, &targets, true);
    distinct.sort_unstable();
    distinct.dedup();
    assert_eq!(distinct.len(), 4);

    sections.push(Section::new(".llvm_addrsig", &[2, 5], REMOVE));
    let linked = addresses(&t, &sections, &symbols, &targets, true);
    assert_ne!(linked[0], linked[1]);
    assert!(!linked[..2].contains(&linked[2]));
    assert_eq!(linked[2], linked[3]);
}

#[test]
fn icf_section_flag_eligibility() {
    let t = P::new();
    let non_executable_code = CODE & !IMAGE_SCN_MEM_EXECUTE;
    let code = b"\xc3".as_slice();
    let data = b"\x01\x02\x03\x04\x05\x06\x07\x08".as_slice();
    let cases = [
        (["exec_a", "exec_b"], ".text$mn", CODE | COMDAT, code, [true, true]),
        (["plain_a", "plain_b"], ".text$mn", CODE, code, [false, false]),
        (["rodata_a", "rodata_b"], ".rdata$mn", READ_ONLY | COMDAT, data, [false, true]),
        (["rwdata_a", "rwdata_b"], ".wdata", DATA | COMDAT, data, [false, false]),
        (["rocode_a", "rocode_b"], ".text$mn", non_executable_code | COMDAT, code, [false, true]),
        (
            ["rwcode_a", "rwcode_b"],
            ".text$mn",
            non_executable_code | IMAGE_SCN_MEM_WRITE | COMDAT,
            code,
            [false, false],
        ),
    ];
    let mut sections = Vec::new();
    let mut symbols = Vec::new();
    let mut targets = Vec::new();
    let mut symbol_index = 0;
    for (names, group, flags, bytes, _) in cases {
        for name in names {
            sections.push(Section::new(group, bytes, flags));
            let section = sections.len() as i16;
            if flags & COMDAT != 0 {
                symbols.push(Symbol::definition(group, section, bytes.len() as u32, ANY, 0));
                symbol_index += 2;
            }
            symbols.push(Symbol::external(name, section, 0));
            targets.push(symbol_index);
            symbol_index += 1;
        }
    }

    // RAD's disabled link.exe fixture expects the read-only pairs to fold without .llvm_addrsig.
    for (icf, addrsig) in [(false, false), (true, false), (true, true)] {
        if addrsig {
            sections.push(Section::new(".llvm_addrsig", &[], REMOVE));
        }
        let values = addresses(&t, &sections, &symbols, &targets, icf);
        let mut distinct = BTreeSet::new();
        for (pair, (names, _, _, _, folded)) in values.as_chunks::<2>().0.iter().zip(cases) {
            assert_eq!(
                pair[0] == pair[1],
                icf && folded[usize::from(addrsig)],
                "{names:?}, icf={icf}, addrsig={addrsig}"
            );
            assert!(distinct.insert(pair[0]), "{names:?} overlaps a different section kind");
            if pair[0] != pair[1] {
                assert!(distinct.insert(pair[1]), "{names:?} overlaps a different section kind");
            }
        }
    }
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
    // RAD redirects the discarded local target and folds the two callers.
    let error = run_err(console(&t, "icf.exe").args(["/opt:ref,icf", "/include:addresses"]).args([
        &entry,
        &objects[0],
        &objects[1],
    ]));
    assert!(error.contains("relocation against local symbol `shared_local` in a discarded section"), "{error}");
}

fn address_root(t: &P, names: &[&str]) -> std::path::PathBuf {
    let relocs: Vec<_> = names.iter().enumerate().map(|(i, _)| ((i * 8) as u32, (i + 2) as u32, ADDR64)).collect();
    let mut symbols = vec![Symbol::external("entry", 1, 0), Symbol::external("addresses", 2, 0)];
    symbols.extend(names.iter().map(|name| Symbol::external(name, 0, 0)));
    write(
        t,
        "root.obj",
        X64,
        &[
            Section::new(".text", b"\xc3", CODE),
            Section::new(".refs", &vec![0; names.len() * 8], DATA).with_relocations(&relocs),
        ],
        &symbols,
    )
}

fn pointer_values(image: &std::path::Path, section: &[u8]) -> Vec<u64> {
    let values: Vec<_> =
        pe_section_bytes(image, section).as_chunks::<8>().0.iter().map(|&word| u64::from_le_bytes(word)).collect();
    assert!(values.iter().all(|&value| value != 0));
    values
}

#[test]
fn icf_vftable_external_symbol_at_nonzero_offset() {
    let t = P::new();
    let object = write(
        &t,
        "vftable.obj",
        X64,
        &[
            Section::new(".rdata$vt", &[0; 16], READ_ONLY | COMDAT),
            Section::new(".rdata$vt", &[0; 16], READ_ONLY | COMDAT),
            Section::new(".text", b"\x48\x8d\x05\0\0\0\0\xc3", CODE).with_relocations(&[(3, 7, REL32)]),
            Section::new(".data", &[0; 16], DATA).with_relocations(&[(0, 5, ADDR64), (8, 7, ADDR64)]),
        ],
        &[
            Symbol::definition(".rdata$vt", 1, 16, ANY, 0),
            Symbol::definition(".rdata$vt", 2, 16, ANY, 0),
            Symbol::external("??_R4A@@6B@", 1, 0),
            Symbol::external("??_7A@@6B@", 1, 8),
            Symbol::external("??_R4B@@6B@", 2, 0),
            Symbol::external("??_7B@@6B@", 2, 8),
            Symbol::external("entry", 3, 0),
            Symbol::external("addresses", 4, 0),
        ],
    );
    let image = link_image(&t, "vftable.exe", &["/opt:ref,icf", "/include:addresses"], &[&object]);
    let pointers = pointer_values(&image, b".data");
    let (rva, data) = pe_section(&image, b".rdata");
    let base = 0x1_4000_0000;
    for &pointer in &pointers {
        assert!((base + rva..base + rva + data.len() as u64).contains(&pointer));
        assert_eq!((pointer - base - rva) % 16, 8);
    }
    let (rva, code) = pe_section(&image, b".text");
    let disp = i32::from_le_bytes(code[3..7].try_into().unwrap());
    assert_eq!((rva + 7).checked_add_signed(i64::from(disp)).unwrap(), pointers[1] - base);
}

#[test]
fn icf_reloc_target_symbol_types_do_not_fold() {
    let t = P::new();
    let names = ["regular", "common", "absolute"];
    let root = address_root(&t, &names);
    let code = b"\x48\xc7\xc0\0\0\0\0\xc3";
    let [regular, common, absolute] =
        [("regular", 2, 0), ("common", 0, 8), ("absolute", -1, 0x1234)].map(|(name, section, value)| {
            let mut sections = vec![Section::new(".text$mn", code, CODE | COMDAT).with_relocations(&[(3, 3, REL32)])];
            if section == 2 {
                sections.push(Section::new(".rdata", &[0], READ_ONLY));
            }
            let target = format!("{name}_target");
            write(
                &t,
                &format!("{name}.obj"),
                X64,
                &sections,
                &[
                    Symbol::definition(".text$mn", 1, code.len() as u32, NO_DUPLICATES, 0),
                    Symbol::external(name, 1, 0),
                    Symbol::external(&target, section, value),
                ],
            )
        });
    // RAD accepts the absolute REL32 at the default image base. A low base keeps it in range for Bald.
    let image =
        link_image(&t, "targets.exe", &["/opt:ref,icf", "/base:0x10000"], &[&root, &regular, &common, &absolute]);
    let mut values = pointer_values(&image, b".refs");
    values.sort_unstable();
    values.dedup();
    assert_eq!(values.len(), 3);
}

#[test]
fn icf_unresolved_reloc_targets_do_not_fold() {
    let t = P::new();
    let root = address_root(&t, &["strong", "weak"]);
    let code = b"\x48\xc7\xc0\0\0\0\0\xc3";
    let strong = write(
        &t,
        "strong.obj",
        X64,
        &[Section::new(".text$mn", code, CODE | COMDAT).with_relocations(&[(3, 3, REL32)])],
        &[
            Symbol::definition(".text$mn", 1, code.len() as u32, NO_DUPLICATES, 0),
            Symbol::external("strong", 1, 0),
            Symbol::external("missing", 0, 0),
        ],
    );
    let weak = write(
        &t,
        "weak.obj",
        X64,
        &[Section::new(".text$mn", code, CODE | COMDAT).with_relocations(&[(3, 4, REL32)])],
        &[
            Symbol::definition(".text$mn", 1, code.len() as u32, NO_DUPLICATES, 0),
            Symbol::external("weak", 1, 0),
            Symbol::external("fallback", -1, 0),
            Symbol::weak("maybe", 3, 1),
        ],
    );
    // The low image base keeps the absolute fallback in signed REL32 range.
    let image =
        link_image(&t, "unresolved.exe", &["/force", "/opt:ref,icf", "/base:0x10000"], &[&root, &strong, &weak]);
    let pointers = pointer_values(&image, b".refs");
    assert_ne!(pointers[0], pointers[1]);
}

#[test]
fn icf_comdat_symlink_chain() {
    let t = P::new();
    let large = b"\xc3\x90";
    let member = |file, name, kind| {
        write(
            &t,
            file,
            X64,
            &[Section::new(".text$mn", large, CODE | COMDAT)],
            &[Symbol::definition(".text$mn", 1, 2, kind, 0), Symbol::external(name, 1, 0)],
        )
    };
    let leader = member("leader.obj", "leader", NO_DUPLICATES);
    let winner = member("winner.obj", "duplicate", 6);
    let loser = write(
        &t,
        "loser.obj",
        X64,
        &[
            Section::new(".text$mn", b"\xc3", CODE | COMDAT),
            Section::new(".data", &[0; 24], DATA).with_relocations(&[(0, 3, ADDR64), (8, 5, ADDR64), (16, 2, ADDR64)]),
        ],
        &[
            Symbol::definition(".text$mn", 1, 1, 6, 0),
            Symbol::external("duplicate", 1, 0),
            Symbol::local("local_dup", 1, 0),
            Symbol::external("addresses", 2, 0),
            Symbol::external("leader", 0, 0),
        ],
    );
    let image = link_image(
        &t,
        "chain.exe",
        &["/opt:ref,icf", "/include:addresses"],
        &[&leader, &loser, &winner, &super::coff::entry(&t)],
    );
    let pointers = pointer_values(&image, b".data");
    // RAD redirects the losing local reference through the folded winner.
    assert_ne!(pointers[0], pointers[1]);
    assert_eq!(pointers[1], pointers[2]);
}

#[test]
fn icf_llvm_addrsig() {
    let t = P::new();
    let code = b"\xb8\x7b\0\0\0\xc3";
    let sections = [
        Section::new(".text$mn", code, CODE | COMDAT),
        Section::new(".text$mn", code, CODE | COMDAT),
        Section::new(".llvm_addrsig", &[2, 5], REMOVE),
    ];
    let symbols = [key(1, "foo", code.len()), key(2, "bar", code.len())].concat();
    let input = write(&t, "addrsig.obj", X64, &sections, &symbols);
    let root = address_root(&t, &["foo", "bar"]);
    // RAD preserves these code addresses under plain ICF. Bald does so with safe ICF.
    for (option, folded) in [("/opt:ref,icf", true), ("/opt:ref,safeicf", false)] {
        let image = link_image(&t, "addrsig.exe", &[option], &[&input, &root]);
        let addresses = pointer_values(&image, b".refs");
        assert_eq!(addresses[0] == addresses[1], folded, "{option}");
    }
}

#[test]
fn icf_llvm_addrsig_external_symbol() {
    let t = P::new();
    let root = write(
        &t,
        "ref.obj",
        X64,
        &[
            Section::new(".text", b"\xc3", CODE),
            Section::new(".refs", &[0; 16], DATA).with_relocations(&[(0, 1, ADDR64), (8, 2, ADDR64)]),
            Section::new(".llvm_addrsig", &[1], REMOVE),
        ],
        &[Symbol::external("entry", 1, 0), Symbol::external("external", 0, 0), Symbol::external("duplicate", 0, 0)],
    );
    let definitions = write(
        &t,
        "defs.obj",
        X64,
        &[
            Section::new(".text$mn", b"\xc3", CODE | COMDAT),
            Section::new(".text$mn", b"\xc3", CODE | COMDAT),
            Section::new(".llvm_addrsig", b"", REMOVE),
        ],
        &[key(1, "external", 1), key(2, "duplicate", 1)].concat(),
    );
    let image = link_image(&t, "external.exe", &["/opt:ref,safeicf"], &[&root, &definitions]);
    let addresses = pointer_values(&image, b".refs");
    assert_ne!(addresses[0], addresses[1]);
}

#[test]
fn icf_cpp_identical_functions_fold() {
    let t = P::new();
    let object = t.cc_flags(
        "x86_64-pc-windows-msvc",
        "fold.cpp",
        r#"
        extern "C" __declspec(noinline) int a(void) { return 42; }
        extern "C" __declspec(noinline) int b(void) { return 42; }
        extern "C" {
            int (* volatile pa)(void) = a;
            int (* volatile pb)(void) = b;
            int entry(void) { return pa == pb ? 0 : 1; }
        }
    "#,
        &["-ffunction-sections"],
    );
    let image =
        link_image(&t, "fold.exe", &["/opt:ref,icf", "/nodefaultlib", "/include:pa", "/include:pb"], &[&object]);
    let addresses = pointer_values(&image, b".data");
    assert_eq!(addresses.len(), 2);
    assert_eq!(addresses[0], addresses[1]);
}

#[test]
fn icf_cpp_multihop_functions_do_not_fold() {
    let t = P::new();
    let object = t.cc_flags(
        "x86_64-pc-windows-msvc",
        "multihop.c",
        r#"
        volatile int first = 1, second = 2;
        __declspec(noinline) int leaf_a(void) { return first; }
        __declspec(noinline) int leaf_b(void) { return second; }
        __declspec(noinline) int mid_a(void) { return leaf_a(); }
        __declspec(noinline) int mid_b(void) { return leaf_b(); }
        __declspec(noinline) int top_a(void) { return mid_a(); }
        __declspec(noinline) int top_b(void) { return mid_b(); }
        __declspec(allocate(".refs")) int (* volatile chain[])(void) = { top_a, top_b, mid_a, mid_b, leaf_a, leaf_b };
        int entry(void) { return chain[0]() + chain[1](); }
    "#,
        &["-ffunction-sections"],
    );
    let image = link_image(&t, "multihop.exe", &["/opt:ref,icf", "/nodefaultlib", "/include:chain"], &[&object]);
    let addresses = pointer_values(&image, b".refs");
    assert_eq!(addresses.len(), 6);
    for pair in addresses.as_chunks::<2>().0 {
        assert_ne!(pair[0], pair[1]);
    }
}
