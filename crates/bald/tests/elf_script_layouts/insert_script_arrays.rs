//! `INSERT` scripts that describe `.init_array` or `.fini_array`. The inputs
//! they leave unclaimed keep the built-in constructor order, compared with
//! GNU ld 2.44 and LLD.

use bald_test_support_host_tools::asm_links::AsmLinks;
use std::path::Path;

/// One entry per input section, numbered in input order.
fn array_objects(t: &AsmLinks) -> [String; 2] {
    let object = |name: &str, first: usize, sections: &[(&str, &str)]| {
        let mut source = String::new();
        for (at, (section, kind)) in sections.iter().enumerate() {
            source += &format!(".section {section},\"aw\",@{kind}\n.p2align 3\n.quad {}\n", first + at);
        }
        t.obj(name, &(source + ".section .note.GNU-stack,\"\",@progbits\n"))
    };
    [
        object(
            "first",
            1,
            &[
                (".init_array", "init_array"),
                (".mine", "progbits"),
                (".init_array.00300", "init_array"),
                (".ctors", "progbits"),
                (".ctors.00200", "progbits"),
                (".fini_array", "fini_array"),
                (".fini_array.00400", "fini_array"),
            ],
        ),
        object(
            "second",
            11,
            &[
                (".init_array.00200", "init_array"),
                (".init_array", "init_array"),
                (".mine", "progbits"),
                (".ctors.65000", "progbits"),
                (".fini_array.00100", "fini_array"),
                (".fini_array", "fini_array"),
            ],
        ),
    ]
}

/// The entries of every section called `name`, one list per section.
fn entries(t: &AsmLinks, name: &str) -> Vec<Vec<u64>> {
    let image = std::fs::read(t.path("out")).unwrap();
    let number = |field: &str| usize::from_str_radix(field, 16).unwrap();
    t.readelf("-SW")
        .lines()
        .filter_map(|line| {
            let fields: Vec<&str> = line.split_once(']')?.1.split_whitespace().collect();
            (fields.first() == Some(&name)).then(|| (number(fields[3]), number(fields[4])))
        })
        .map(|(offset, size)| {
            image[offset..offset + size].chunks(8).map(|entry| u64::from_le_bytes(entry.try_into().unwrap())).collect()
        })
        .collect()
}

fn check(t: &AsmLinks, linkers: &[impl AsRef<Path>], script: &str, name: &str, expected: &[&[u64]]) {
    let [first, second] = array_objects(t);
    t.write("script", &format!("SECTIONS {{ {script} }} INSERT AFTER .data;"));
    for linker in linkers {
        t.link_ok(linker.as_ref(), &["entry.o", &first, &second, "-T", "script"]);
        assert_eq!(entries(t, name), expected, "{}: {script}", linker.as_ref().display());
    }
}

/// Legacy `.ctors` inputs went to an `.init_array` of their own, apart from
/// the built-in one that `DT_INIT_ARRAY` covers.
#[test]
fn gnu_ld_keeps_unclaimed_constructors_in_one_array() {
    let Some(t) = AsmLinks::ready(&["clang", "readelf"], true) else { return };
    let [gnu, _] = t.pairs();
    let rest: &[u64] = &[11, 3, 14, 5, 1, 4, 12];
    check(&t, &gnu, ".init_array : { *(.mine) }", ".init_array", &[rest, &[2, 13]]);
}

/// A description that claims nothing is the built-in statement itself. Its
/// inputs stayed in input order.
#[test]
fn gnu_ld_sorts_constructors_an_empty_description_leaves() {
    let Some(t) = AsmLinks::ready(&["clang", "readelf"], true) else { return };
    let [gnu, _] = t.pairs();
    let sorted: &[u64] = &[11, 3, 14, 5, 1, 4, 12];
    check(&t, &gnu, ".init_array : { *(.nothing) }", ".init_array", &[sorted]);
    check(&t, &gnu, ".fini_array : { *(.nothing) }", ".fini_array", &[&[15, 7, 6, 16]]);
}

/// The unclaimed inputs stayed in input order, so prioritized constructors
/// ran after ordinary ones.
#[test]
fn lld_sorts_unclaimed_constructors_by_priority() {
    let Some(t) = AsmLinks::ready(&["clang", "readelf"], false) else { return };
    let [_, lld] = t.pairs();
    for (script, expected) in [
        // They join the last input description, which is sorted as a whole.
        ("*(.mine)", &[11, 3, 2, 13, 1, 12][..]),
        ("KEEP(*(.init_array))", &[11, 3, 1, 12]),
        ("*(.mine) KEEP(*(.init_array))", &[2, 13, 11, 3, 1, 12]),
        // Another command before the end leaves them a description of their own.
        ("*(.mine) QUAD(0)", &[2, 13, 0, 11, 3, 1, 12]),
        ("*(.mine) __end = .;", &[2, 13, 11, 3, 1, 12]),
    ] {
        check(&t, &lld, &format!(".init_array : {{ {script} }}"), ".init_array", &[expected]);
    }
    check(&t, &lld, ".fini_array : { *(.nothing) }", ".fini_array", &[&[15, 7, 6, 16]]);
}
