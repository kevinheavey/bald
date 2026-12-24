//! Where orphans go beside descriptions no input file feeds, and which
//! `MEMORY` region the default layout's sections enter, against GNU ld 2.44
//! and LLD 23.1.5.
#![cfg(target_os = "linux")]

use bald_test_support_base::elf_core::TestDir;
use bald_test_support_base::elf_tools::readelf_stdout;
use bald_test_support_host_tools::asm_links::AsmLinks;

const SOURCE: &str = ".globl _start\n.text\n_start: ret\n.section .text.hot,\"ax\"\nnop\n\
    .section .rodata,\"a\"\n.quad 1\n.section .extra,\"a\"\n.quad 2\n.data\n.quad 3\n\
    .bss\n.zero 8\n.section .bss.y,\"aw\",@nobits\n.zero 8\n\
    .section .note.GNU-stack,\"\",@progbits\n";

/// The addresses of the output's allocated sections, in order, then those of
/// its absolute and defined symbols.
fn link(flavor: &str, script: &str, options: &[&str]) -> Option<Vec<(String, u64)>> {
    let mut t = TestDir::x86_64()?;
    t.add_source("a.s", SOURCE);
    let script = t.write("s.ld", script);
    let mut arguments = vec!["-flavor", flavor, "-T", script.to_str().unwrap()];
    arguments.extend(options);
    let (image, output) = t.link(&arguments);
    assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
    let hex = |field: &str| u64::from_str_radix(field, 16).unwrap();
    let mut found: Vec<_> = readelf_stdout(&["-SW"], &image)
        .lines()
        .filter_map(|line| {
            let fields: Vec<_> = line.split_once("] ")?.1.split_whitespace().collect();
            (fields.len() > 7 && fields[6].contains('A')).then(|| (fields[0].to_owned(), hex(fields[2])))
        })
        .collect();
    found.extend(readelf_stdout(&["-sW"], &image).lines().filter_map(|line| {
        let fields: Vec<_> = line.split_whitespace().collect();
        (fields.len() == 8 && fields[3] == "NOTYPE").then(|| (fields[7].to_owned(), hex(fields[1])))
    }));
    Some(found)
}

fn at(found: &[(String, u64)], name: &str) -> u64 {
    found.iter().find(|entry| entry.0 == name).unwrap_or_else(|| panic!("no {name}: {found:x?}")).1
}

/// LLD removes an empty description that only a `KEEP` or an unreferenced
/// `PROVIDE` fills, so the symbol behind it still ends the code: startup code
/// copies `.data` from `_etext`, and an orphan before it shifted every byte.
#[test]
fn lld_symbols_after_a_removed_description_stay_before_orphans() {
    for body in ["KEEP(*(.unused))", "PROVIDE_HIDDEN(first = .); KEEP(*(.unused)) PROVIDE_HIDDEN(last = .);"] {
        let script = format!(
            "SECTIONS {{ . = 0x10000; .text : {{ *(.text) }} .unused : {{ {body} }} _etext = .;
             .data : {{ *(.data) }} }}"
        );
        let Some(found) = link("ld.lld", &script, &[]) else { return };
        assert_eq!(at(&found, "_etext"), at(&found, ".text") + 1, "{body}: {found:x?}");
        assert_eq!(at(&found, ".text.hot"), at(&found, "_etext"), "{body}: {found:x?}");
    }
}

/// LLD makes `.comment` and the symbol and string tables itself, so naming one
/// last keeps orphans before the assignments ahead of it even when no input
/// has such a section. `-s` leaves no symbol table to name.
#[test]
fn lld_orphans_stay_before_the_padding_ahead_of_a_linker_table() {
    let cases = [
        (".comment", &[][..], true),
        (".symtab", &[], true),
        (".strtab", &[], true),
        (".shstrtab", &[], true),
        (".symtab", &["-s"], false),
        (".shstrtab", &["-s"], true),
        (".stab", &[], false),
    ];
    for (name, options, before) in cases {
        let script = format!(
            "SECTIONS {{ .text : {{ *(.text .text.hot) }} .data : {{ *(.data) }} .bss : {{ *(.bss) }}
             . = ALIGN(0x10000); _end = .; {name} 0 : {{ *({name}) }} }}"
        );
        let Some(found) = link("ld.lld", &script, options) else { return };
        assert_eq!(at(&found, ".bss.y") < 0x10000, before, "{name} {options:?}: {found:x?}");
    }
}

/// GNU ld gives its own unused `.got` the flags of data, so `.data` follows it
/// rather than sharing the page of code before the alignment. An empty
/// `.sdata` is small data: no anchor for `.data`, but one for `.bss`.
#[test]
fn gnu_writable_orphans_search_the_flags_of_unused_tables() {
    for (table, data, bss) in [(".got", 0x2000, 0x2008), (".sdata", 0x1012, 0x2000), (".got.plt", 0x1012, 0x2000)] {
        let script =
            format!("SECTIONS {{ . = 0x1000; .text : {{ *(.text) }} . = ALIGN(0x1000); {table} : {{ *({table}) }} }}");
        let Some(found) = link("ld.bfd", &script, &[]) else { return };
        assert_eq!((at(&found, ".data"), at(&found, ".bss")), (data, bss), "{table}: {found:x?}");
    }
}

/// The linker's own `.plt` is code when GNU ld places orphans, so code no
/// description names follows it. bald knew the section only when `--build-id`
/// added a note: the option moved every orphan that searches for its flags.
#[test]
fn gnu_orphans_do_not_move_with_a_build_id() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source(
        "a.s",
        ".globl f\nf: call ext@PLT\n.section .init,\"ax\"\nnop\n.section .rodata,\"a\"\n.quad 1\n.data\n.quad 3\n",
    );
    let script = t.write(
        "s.ld",
        "SECTIONS { . = SIZEOF_HEADERS; .init : { *(.init) } .rodata : { *(.rodata) } .plt : { *(.plt) }
         .data : { *(.data) } }",
    );
    for options in [&[][..], &["--build-id"]] {
        let mut arguments = vec!["-flavor", "ld.bfd", "-shared", "-T", script.to_str().unwrap()];
        arguments.extend(options);
        let sections = readelf_stdout(&["-SW"], &t.link_ok(&arguments));
        let place = |name: &str| sections.find(&format!(" {name} ")).unwrap_or_else(|| panic!("{sections}"));
        assert!(place(".plt") < place(".text") && place(".text") < place(".data"), "{options:?}: {sections}");
    }
}

const REGIONS: &str = "MEMORY { ROM (rx) : ORIGIN = 0x400000, LENGTH = 1M  RAM (rw) : ORIGIN = 0x600000, LENGTH = 1M }";

/// To LLD only SECTIONS replaces the default layout: with `MEMORY` alone a
/// static glibc program still needs its merged `.init_array` and mapped
/// headers, and each section enters the region its flags select.
#[test]
fn lld_memory_alone_keeps_the_default_layout() {
    let Some(found) = link("ld.lld", REGIONS, &[]) else { return };
    assert!(found.iter().all(|entry| entry.0 != ".text.hot" && entry.0 != ".bss.y"), "{found:x?}");
    assert_eq!(at(&found, ".text") >> 20, 4, "{found:x?}");
    assert_eq!(at(&found, ".rodata") >> 20, 4, "{found:x?}");
    assert_eq!(at(&found, ".data"), 0x600000, "{found:x?}");
    assert_eq!(at(&found, ".bss"), 0x600008, "{found:x?}");
}

/// Beside INSERT, a default section continues only a region a description
/// before it names with `>`, not one another section's flags selected.
#[test]
fn lld_default_sections_beside_insert_choose_regions_by_flags() {
    for (region, extra) in [("", 4), (">RAM", 6)] {
        let script = format!("{REGIONS}\nSECTIONS {{ .ins : {{ *(.extra) }} {region} }} INSERT AFTER .data;");
        let Some(found) = link("ld.lld", &script, &[]) else { return };
        assert_eq!(at(&found, ".text") >> 20, 4, "{region}: {found:x?}");
        assert_eq!(at(&found, ".data"), 0x600000, "{region}: {found:x?}");
        assert_eq!(at(&found, ".ins") >> 20, extra, "{region}: {found:x?}");
        assert_eq!(at(&found, ".bss") >> 20, 6, "{region}: {found:x?}");
    }
}

/// Code whose output section starts with a note, such as a Multiboot or PVH
/// header, still anchors orphans: one placed ahead of it moved the header and
/// left the section's `MEMORY` region.
#[test]
fn gnu_orphans_follow_code_that_starts_with_a_note() {
    let Some(t) = AsmLinks::ready(&["clang", "readelf"], true) else { return };
    let object = t.obj(
        "a",
        ".globl _start\n.text\n_start: ret\n.data\n.quad 1\n.section .rodata,\"a\"\n.quad 2\n\
         .section .extra,\"a\"\n.quad 3\n.section .more,\"aw\"\n.quad 4\n.bss\n.zero 8\n\
         .section .boot,\"a\",@note\n.long 4,4,1\n.asciz \"abc\"\n.long 3\n",
    );
    let [[reference, bald], _] = t.pairs();
    for script in [
        "SECTIONS { . = 0x100000; .text : { *(.boot) *(.text) } }",
        "SECTIONS { . = 0x100000; .head : { *(.boot) *(.text) } .data : { *(.data) } }",
        "SECTIONS { . = 0x100000; .head : { *(.boot) } .data : { *(.data) } }",
        "SECTIONS { . = 0x100000; .head : { *(.boot) *(.data) *(.text) } }",
        "MEMORY { rom (rx) : ORIGIN = 0x400000, LENGTH = 64K ram (rwx) : ORIGIN = 0x800000, LENGTH = 64K }
         SECTIONS { .text : { *(.boot) *(.text) } > rom }",
    ] {
        t.write("t.ld", script);
        let addresses = |linker: &std::path::Path| {
            t.link_ok(linker, &["-T", "t.ld", &object]);
            let sections = t.readelf("-SW");
            let mut found: Vec<(String, String)> = (sections.lines())
                .filter_map(|line| {
                    let fields: Vec<_> = line.split_once("] ")?.1.split_whitespace().collect();
                    (fields.len() > 7 && fields[6].contains('A')).then(|| (fields[0].to_owned(), fields[2].to_owned()))
                })
                .collect();
            found.sort();
            found
        };
        assert_eq!(addresses(&bald), addresses(&reference), "{script}");
    }
}

/// With an `INSERT` script, a link of 8,192 sections reused the output of an
/// earlier `.init_array` for a PROGBITS input and lost LLD's change of type.
#[test]
fn large_lld_links_with_an_insert_script_change_a_mixed_array_to_progbits() {
    let Some(t) = AsmLinks::ready(&["clang", "readelf"], true) else { return };
    let stack = ".section .note.GNU-stack,\"\",@progbits\n";
    let array = t.obj(
        "a",
        &format!(".globl _start\n.text\n_start: ret\n.section .init_array.3,\"aw\",@init_array\n.quad 1\n{stack}"),
    );
    let mixed = t.obj("b", &format!(".section .init_array.12,\"aw\",@progbits\n.quad 2\n{stack}"));
    let padding: String = (0..8_192).map(|section| format!(".section .p{section},\"e\"\n.byte 0\n")).collect();
    let padding = t.obj("p", &format!("{padding}{stack}"));
    t.write("t.ld", "SECTIONS { .other : ALIGN(4096) { } } INSERT BEFORE .text;");
    let [_, [reference, bald]] = t.pairs();
    for linker in [&reference, &bald] {
        for objects in [vec![array.as_str(), &mixed], vec![array.as_str(), &mixed, &padding]] {
            t.link_ok(linker, &[&["-T", "t.ld"], objects.as_slice()].concat());
            let sections = t.readelf("-SW");
            let row = sections.lines().find_map(|line| line.split_once("] .init_array ")).unwrap().1;
            assert_eq!(row.split_whitespace().next(), Some("PROGBITS"), "{objects:?}");
        }
    }
}

/// Orphans named like two descriptions all join one of them. Bald sent each
/// to whichever description its own object had fed last, so the order of the
/// inputs split them.
#[test]
fn orphans_of_a_twice_described_name_stay_together() {
    let Some(t) = AsmLinks::ready(&["clang", "readelf"], true) else { return };
    let object = |name: &str, fed: &str, tag: u32| {
        let source = format!(
            ".globl _start\n.weak _start\n.text\n_start: ret\n.section {fed},\"aw\"\n.long {tag}\n\
             .section foo,\"aw\"\n.long {tag}0\n.section .note.GNU-stack,\"\",@progbits\n"
        );
        t.obj(name, &source)
    };
    let (first, second) = (object("a", ".b", 1), object("b", ".a", 2));
    t.write("t.ld", "SECTIONS { foo : { *(.a) } .text : { *(.text) } foo : { *(.b) } }");
    for [reference, bald] in t.pairs() {
        let sizes = |linker: &std::path::Path| {
            t.link_ok(linker, &["-T", "t.ld", &first, &second]);
            let sections = t.readelf("-SW");
            let sizes: Vec<_> = (sections.lines())
                .filter_map(|line| line.split_once("] foo ")?.1.split_whitespace().nth(3).map(str::to_owned))
                .collect();
            sizes
        };
        let sizes = [sizes(&bald), sizes(&reference)];
        assert_eq!(sizes[0], sizes[1]);
        assert_eq!(sizes[0], ["00000c", "000004"]);
    }
}

/// An `INSERT` script may describe an output with the name of mergeable
/// inputs it does not list. GNU ld places them there as orphans; Bald merged
/// them for the built-in layout, found no room and stopped with an internal error.
#[test]
fn gnu_mergeable_orphans_join_an_inserted_description() {
    let Some(t) = AsmLinks::ready(&["clang", "readelf"], true) else { return };
    let object = t.obj(
        "a",
        ".globl _start\n.text\n_start: ret\n.section .strs,\"aMS\",@progbits,1\n.asciz \"abc\"\n.asciz \"abc\"\n\
         .section .foo,\"aw\"\n.quad 1\n.section .note.GNU-stack,\"\",@progbits\n",
    );
    t.write("t.ld", "SECTIONS { .strs : { *(.foo) } } INSERT AFTER .text;");
    let [[reference, bald], _] = t.pairs();
    let size = |linker: &std::path::Path| {
        t.link_ok(linker, &["-T", "t.ld", &object]);
        let sections = t.readelf("-SW");
        let row = sections.lines().find_map(|line| line.split_once("] .strs ")).expect("the inserted description").1;
        row.split_whitespace().nth(3).unwrap().to_owned()
    };
    assert_eq!(size(&bald), size(&reference));
}

/// An `INSERT` script's `.text` or `.data` is another section than the one
/// GNU ld's default script describes. When it matched no input, Bald gave it
/// the default one's: `(NOLOAD)` dropped the code and the program moved. A
/// group anchored to such a description of its own was refused.
#[test]
fn gnu_inserted_descriptions_do_not_take_over_default_sections() {
    let Some(t) = AsmLinks::ready(&["clang", "readelf"], true) else { return };
    let object = t.obj(
        "a",
        ".globl _start\n.text\n_start: ret\n.data\n.quad 1\n.section .foo,\"aw\"\n.quad 2\n\
         .section .note.GNU-stack,\"\",@progbits\n",
    );
    let [[reference, bald], _] = t.pairs();
    // Bald places the orphan `.foo` elsewhere than GNU ld for two of these.
    for (script, in_order) in [
        ("SECTIONS { .text (NOLOAD) : { *(.none) } } INSERT AFTER .data;", true),
        ("SECTIONS { .data (NOLOAD) : { *(.none) } } INSERT BEFORE .data;", false),
        ("SECTIONS { .data (NOLOAD) : { BYTE(1) } } INSERT AFTER .data;", false),
        ("SECTIONS { bar : { *(.foo) } .data : { *(.none) } } INSERT AFTER .data;", true),
        ("SECTIONS { bar : { } .rodata : { *(.none) } .one : { *(.foo) } } INSERT AFTER .rodata;", true),
        ("SECTIONS { .one : { *(.foo) } .text : { } } INSERT AFTER .data;", true),
    ] {
        t.write("t.ld", script);
        let sections = |linker: &std::path::Path| {
            t.link_ok(linker, &["-T", "t.ld", &object]);
            let sections = t.readelf("-SW");
            let mut sections: Vec<_> = (sections.lines())
                .filter_map(|line| {
                    let fields: Vec<_> = line.split_once("] ")?.1.split_whitespace().collect();
                    let allocated = fields.len() > 7 && fields[6].contains('A');
                    allocated.then(|| [fields[0], fields[1], fields[4]].map(str::to_owned))
                })
                .collect();
            if !in_order {
                sections.sort();
            }
            sections
        };
        assert_eq!(sections(&bald), sections(&reference), "{script}");
    }
}

/// Note orphans whose flags select different `MEMORY` regions need a PT_NOTE
/// each: one over both also covered the gap between them, past the file's end.
#[test]
fn gnu_note_orphans_of_two_regions_get_a_segment_each() {
    let Some(t) = AsmLinks::ready(&["clang", "readelf"], true) else { return };
    let object = t.obj(
        "a",
        ".globl _start\n.text\n_start: ret\n.section .note.a,\"a\",@note\n.balign 4\n.long 4,4,5\n.asciz \"abc\"\n.long 1\n\
         .section .note.c,\"aw\",@note\n.balign 4\n.long 4,4,6\n.asciz \"abc\"\n.long 2\n\
         .section .note.GNU-stack,\"\",@progbits\n",
    );
    let [[reference, bald], _] = t.pairs();
    let notes = |linker: &std::path::Path| {
        t.link_ok(linker, &["-T", "t.ld", &object]);
        let segments = t.readelf("-lW");
        let notes: Vec<_> = (segments.lines().filter(|line| line.trim_start().starts_with("NOTE ")))
            .map(|line| {
                let fields: Vec<_> = line.split_whitespace().collect();
                [fields[2], fields[4], fields[5]].map(str::to_owned)
            })
            .collect();
        notes
    };
    // The second script's orphans both continue `rom`.
    for (sections, segments) in [("", 2), (".text : { *(.text) } > rom", 1)] {
        let script = format!(
            "MEMORY {{ rom (rx) : ORIGIN = 0x10000, LENGTH = 1M ram (rw) : ORIGIN = 0x800000, LENGTH = 1M }}
             SECTIONS {{ .other : {{ *(.other) }} {sections} }}"
        );
        t.write("t.ld", &script);
        let found = notes(&bald);
        assert_eq!(found.len(), segments, "{found:?}");
        assert_eq!(found, notes(&reference), "{script}");
    }
}

/// LLD drops a `.bss` description that got no input, so its `:NONE` does not
/// reach the orphans after it. Bald kept it for copied variables even when
/// nothing was copied, and left the orphans out of every LOAD.
#[test]
fn an_unused_lld_bss_description_does_not_unload_the_orphans_after_it() {
    let Some(t) = AsmLinks::ready(&["clang", "readelf"], true) else { return };
    let stack = ".section .note.GNU-stack,\"\",@progbits\n";
    let plain = t.obj(
        "a",
        &format!(".globl _start\n.text\n_start: ret\n.section .rodata,\"a\"\n.quad 1\n.data\n.quad 2\n{stack}"),
    );
    // A copied variable is an input of that description.
    let copying = t.obj("b", &format!(".globl _start\n.text\n_start: movl var, %eax\n.data\n.quad 2\n{stack}"));
    let library = t.obj("v", &format!(".data\n.globl var\n.type var,@object\n.size var,4\nvar: .long 42\n{stack}"));
    let [_, [reference, bald]] = t.pairs();
    t.link_to_ok(&reference, "libv.so", &["-shared", &library], false);
    t.write(
        "t.ld",
        "PHDRS { data PT_LOAD FLAGS(7); }
         SECTIONS { . = 0x10000; .data : { *(.data) } :data .bss : { *(.bss) } :NONE }",
    );
    for (objects, kept) in [(vec![plain.as_str()], false), (vec![copying.as_str(), "libv.so"], true)] {
        let layout = |linker: &std::path::Path| {
            t.link_ok(linker, &[&["-T", "t.ld"], objects.as_slice()].concat());
            let sections = t.readelf("-SW");
            let names: Vec<_> = ["] .data ", "] .bss ", "] .text "].map(|name| sections.find(name)).to_vec();
            let order = names[0] < names[2] && names[1].is_none_or(|bss| names[0] < Some(bss) && Some(bss) < names[2]);
            let segments = t.readelf("-lW");
            let members = segments.lines().find(|line| line.trim_start().starts_with("00 ")).unwrap_or_default();
            (names[1].is_some(), order, [".data", ".text"].map(|name| members.contains(name)))
        };
        let found = layout(&bald);
        assert_eq!(found, layout(&reference), "{objects:?}");
        assert_eq!((found.0, found.1), (kept, true), "{objects:?}");
    }
}

/// A `.bss` LLD makes and drops leaves the section that took it writable.
#[test]
fn an_unused_lld_bss_leaves_its_host_writable() {
    let script = "SECTIONS { . = 0x10000; .text : { *(.text) } .host : { *(.none) *(.bss) *(.extra) } }";
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source("a.s", ".globl _start\n.text\n_start: ret\n.section .extra,\"a\"\n.quad 2\n");
    let script = t.write("s.ld", script);
    let (image, output) = t.link(&["-flavor", "ld.lld", "-T", script.to_str().unwrap()]);
    assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
    let sections = readelf_stdout(&["-SW"], &image);
    let host = sections.lines().find(|line| line.contains(" .host ")).unwrap();
    assert!(host.contains(" WA "), "{host}");
}
