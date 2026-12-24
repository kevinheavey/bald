//! LLD mode: orphans beside empty sections that a symbol keeps, space a
//! read-only section only reserves, and overlays in an implicit region.
#![cfg(target_os = "linux")]

use bald_test_support_base::elf_core::TestDir;
use bald_test_support_base::elf_tools::readelf_stdout;

const SOURCE: &str = ".text\n.globl _start\n_start: ret\n\
    .section .note.a,\"a\",@note\n.long 4,4,1\n.asciz \"ABC\"\n.long 9\n\
    .section .rodata,\"a\"\n.quad __used\n\
    .section .except,\"a\"\n.long 1\n.section .one,\"aw\"\n.quad 1\n.section .two,\"aw\"\n.quad 2,2\n\
    .data\n.long 3\n.section .note.GNU-stack,\"\",@progbits\n";

/// A section's (name, type, address, size).
type Section = (String, String, u64, u64);

/// The output's sections, in order.
fn sections(script: &str) -> Option<Vec<Section>> {
    let mut t = TestDir::x86_64()?;
    t.add_source("a.s", SOURCE);
    let script = t.write("s.ld", script);
    let (image, output) = t.link(&["-flavor", "ld.lld", "--defsym=__used=1", "-T", script.to_str().unwrap()]);
    assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
    let hex = |field: &str| u64::from_str_radix(field, 16).unwrap();
    Some(
        readelf_stdout(&["-SW"], &image)
            .lines()
            .filter_map(|line| {
                let fields: Vec<_> = line.split_once("] ")?.1.split_whitespace().collect();
                (fields.len() > 6 && fields[0].starts_with('.'))
                    .then(|| (fields[0].into(), fields[1].into(), hex(fields[2]), hex(fields[4])))
            })
            .collect(),
    )
}

/// LLD 23.1.5 creates `.got` and `.rela.plt` for every link, so a description
/// naming one still attracts orphans when a symbol keeps it and the section
/// itself is unused. glibc's static `__rela_iplt_start` script put its notes
/// on the last page of code instead, which then lost its execute permission.
#[test]
fn an_unused_linker_section_kept_by_a_symbol_places_orphans() {
    for (before, body) in [
        ("", "*(.got) a = .;"),
        ("", "*(.got.plt) a = .;"),
        ("", "*(.got) BYTE(1);"),
        (".except : { *(.except) }", "*(.rela.plt) a = .;"),
        (".except : { *(.except) }", "*(.rela.plt) PROVIDE_HIDDEN(a = .);"),
    ] {
        let user = if body.contains("a = .") { "a" } else { "1" };
        let script = format!(
            "SECTIONS {{ . = 0x400000; .text : {{ *(.text) }} . = ALIGN(0x1000); {before}
             .kept : {{ {body} }} .rodata : {{ *(.rodata .except) }}
             .user : {{ LONG({user}) }} .data : {{ *(.data .one .two) }} }}"
        );
        let Some(sections) = sections(&script) else { return };
        let note = sections.iter().find(|section| section.0 == ".note.a").expect(".note.a");
        assert_eq!(note.2 & !0xfff, 0x401000, "{body}: {sections:x?}");
    }
}

/// A writable orphan ranks with `.got.plt` and follows it, as in LLD 23.1.5.
#[test]
fn a_writable_orphan_follows_the_scripts_got_plt() {
    let script = "SECTIONS { .text : { *(.text .rodata .except .note*) } .got.plt : { *(.got.plt) a = .; } }";
    let Some(sections) = sections(script) else { return };
    let at = |name: &str| sections.iter().position(|section| section.0 == name).expect(name);
    assert!(at(".got.plt") < at(".one") && at(".one") < at(".two"), "{sections:x?}");
}

/// Loaders cannot zero the end of a read-only segment (qemu refuses one), so
/// the space has bytes in the file. A writable section's stays NOBITS, and so
/// does `NOLOAD` space (LLD #108482) and that of a `PHDRS` script which loads no
/// ELF headers (LLD #81657).
#[test]
fn reserved_read_only_space_has_file_bytes() {
    let script = "SECTIONS { . = 0x400000; .text : { *(.text) } . = ALIGN(0x1000);
        .rodata : { *(.rodata .note*) } .gap : { . += 0x40; } . = ALIGN(0x1000);
        .data : { *(.data .one .two) } .heap : { . += 0x40; } .raw (NOLOAD) : { . += 0x40; } }";
    let Some(sections) = sections(script) else { return };
    let kind = |name: &str| sections.iter().find(|section| section.0 == name).map(|section| section.1.as_str());
    assert_eq!(
        [kind(".gap"), kind(".heap"), kind(".raw")],
        [Some("PROGBITS"), Some("NOBITS"), Some("NOBITS")],
        "{sections:x?}"
    );
}

/// The first section's space has file bytes too, also under the name of a table
/// this link does not need (such a section became writable and NOBITS, which put
/// an unloadable segment over the ELF headers) and under hosted `PHDRS`.
#[test]
fn reserved_read_only_space_may_come_first_or_have_a_linker_name() {
    let headers = "PHDRS { r PT_LOAD FILEHDR PHDRS; w PT_LOAD; }";
    for name in [".gap", ".interp", ".dynsym", ".eh_frame", ".dynamic", ".data.rel.ro"] {
        for (headers, to_r, to_w) in [("", "", ""), (headers, " :r", " :w")] {
            let script = format!(
                "{headers} SECTIONS {{ . = 0x400000 + SIZEOF_HEADERS; {name} : {{ *({name}) . += 0x40; }}{to_r}
                 .text : {{ *(.text .rodata .except .note*) }}{to_r} . = ALIGN(0x1000);
                 .data : {{ *(.data .one .two) }}{to_w} .plt : {{ *(.plt) . += 0x40; }}{to_w} }}"
            );
            let Some(sections) = sections(&script) else { return };
            let kind = |name: &str| sections.iter().find(|section| section.0 == name).map(|section| section.1.as_str());
            assert_eq!([kind(name), kind(".plt")], [Some("PROGBITS"), Some("NOBITS")], "{script}: {sections:x?}");
        }
    }
}

/// Where a script's section has no contents, LLD 23.1.5 places orphans by what
/// its patterns name: a class with members or a linker-made section attracts
/// them, a pattern that matched nothing does not. The orphan then takes the region of the section before it.
#[test]
fn orphans_follow_the_sections_that_lld_populated() {
    for (body, attracts) in [("CLASS(k)", true), ("CLASS(none)", false), ("*(.nope) x = .;", false)] {
        let script = format!(
            "MEMORY {{ one : ORIGIN = 0x1000, LENGTH = 0x1000 two : ORIGIN = 0x2000, LENGTH = 0x1000 }}
             SECTIONS {{ CLASS(k) {{ *(.except) }} CLASS(none) {{ *(.nothing) }}
             .first : {{ *(.rodata) CLASS(k) CLASS(none) }} >one .kept : {{ {body} }} >two
             .text : {{ *(.text) }} >one .data : {{ *(.data .one .two) }} >one }}"
        );
        let Some(sections) = sections(&script) else { return };
        let note = sections.iter().find(|section| section.0 == ".note.a").expect(".note.a");
        assert_eq!(note.2 >= 0x2000, attracts, "{body}: {sections:x?}");
    }
}

/// An `OVERWRITE_SECTIONS` description that `SECTIONS` does not mention is an
/// orphan, and continues the region before it. It was refused: "no memory
/// region specified for loadable section `.except`".
#[test]
fn an_overwritten_orphan_continues_the_region_before_it() {
    let script = "MEMORY { one : ORIGIN = 0x1000, LENGTH = 0x1000 two : ORIGIN = 0x2000, LENGTH = 0x1000 }
        SECTIONS { .rodata : { *(.rodata .note*) } >two .text : { *(.text) } >one .data : { *(.data .one .two) } >one }
        OVERWRITE_SECTIONS { .except : { *(.except) } }";
    let Some(sections) = sections(script) else { return };
    let at = |name: &str| sections.iter().find(|section| section.0 == name).expect(name);
    assert_eq!(at(".except").2, at(".rodata").2 + at(".rodata").3, "{sections:x?}");
    assert_eq!(at(".text").2, 0x1000, "{sections:x?}");
}

/// An overlay without `>region` takes the region its attributes select, and
/// its members share one address there. The section after it was refused:
/// "section .data LMA overlaps section .two LMA".
#[test]
fn an_overlay_in_an_implicit_region_leaves_room_for_the_next_section() {
    let script = "MEMORY { ram (rwx) : ORIGIN = 0x10000, LENGTH = 0x10000 }
        SECTIONS { .text : { *(.text .rodata .note*) }
        OVERLAY : { .one { *(.one) } .two { *(.two) } } .data : { *(.data) } }";
    let Some(sections) = sections(script) else { return };
    let at = |name: &str| sections.iter().find(|section| section.0 == name).expect(name);
    assert_eq!(at(".one").2, at(".two").2, "{sections:x?}");
    assert!(at(".data").2 >= at(".two").2 + at(".two").3, "{sections:x?}");
}

/// `--unique` gives each orphan an output section of its own, so orphans of
/// one name may differ in type and in SHF_TLS. A described section still
/// combines its inputs, which must agree.
#[test]
fn unique_orphans_of_one_name_may_differ_in_type() {
    use bald_test_support_host_tools::asm_links::AsmLinks;
    let Some(t) = AsmLinks::ready(&["clang", "readelf"], false) else { return };
    let stack = ".section .note.GNU-stack,\"\",@progbits\n";
    let first = t.obj(
        "first",
        &format!(".globl _start\n_start: ret\n.section .custom,\"a\",@0x6fff4c12\n.quad 1\n.section .mixed,\"aw\"\n.quad 2\n{stack}"),
    );
    let second = t.obj(
        "second",
        &format!(".section .custom,\"a\",@progbits\n.quad 3\n.section .mixed,\"awT\",@progbits\n.quad 4\n{stack}"),
    );
    t.write("described.ld", "SECTIONS { .custom : { *(.custom) } }");
    let [_, [reference, bald]] = t.pairs();
    for (args, accepted) in [
        (&["--unique"][..], true),
        (&[], false),
        (&["--unique", "-T", "described.ld"], false),
        (&["-r", "--unique"], true),
    ] {
        let sections = |linker: &std::path::Path| {
            let linked = t.link(linker, &[args, &[&first, &second]].concat());
            linked.status.success().then(|| {
                let sections = t.readelf("-SW");
                let mut sections: Vec<_> = (sections.lines())
                    .filter_map(|line| {
                        let fields: Vec<_> = line.split_once("] ")?.1.split_whitespace().collect();
                        matches!(fields.first()?, &".custom" | &".mixed")
                            .then(|| [fields[0], fields[1], fields[4], fields[6]].map(str::to_owned))
                    })
                    .collect();
                sections.sort();
                sections
            })
        };
        let found = sections(&bald);
        assert_eq!(found.as_ref().map(Vec::len), accepted.then_some(4), "{args:?}");
        assert_eq!(found, sections(&reference), "{args:?}");
    }
}
