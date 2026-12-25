#![cfg(target_os = "linux")]
//! Script statements GNU ld 2.44 or ld.lld 23 refuses or warns about, which
//! a link must not take in silence.
use crate::support::BinCase;

const SOURCE: &str = ".globl _start\n_start: ret\n.section .own,\"a\"\n.long 1\n.section .info,\"\"\n.long 1\n";

fn link(case: &BinCase, linker: &str, options: &[&str]) -> (bool, String) {
    let output = case.run(linker, &[options, &["a.o", "-o", "out"]].concat());
    (output.status.success(), String::from_utf8_lossy(&output.stderr).into_owned())
}

#[test]
fn gnu_insert_needs_a_described_anchor() {
    let case = BinCase::assembled("a.o", SOURCE);
    for (anchor, kinds) in [(".missing", &["-r", "-static"][..]), (".own", &["-r", "-static"])] {
        case.write("s.ld", &format!("SECTIONS {{ .x : {{ BYTE(1) }} }} INSERT AFTER {anchor};\n"));
        for kind in kinds {
            let (linked, stderr) = link(&case, "ld", &[kind, "-T", "s.ld"]);
            assert!(!linked && stderr.contains("not found"), "{anchor} {kind}: {stderr}");
        }
    }
    // ld.lld inserts beside an orphan.
    let (linked, stderr) = link(&case, "ld.lld", &["-T", "s.ld"]);
    assert!(linked, "{stderr}");
    // An INSERT without SECTIONS moves nothing, but keeps the default script.
    for kind in ["-r", "-static"] {
        case.write("s.ld", "INSERT AFTER .missing;\n");
        let (linked, stderr) = link(&case, "ld", &[kind, "-T", "s.ld"]);
        assert!(!linked && stderr.contains(".missing not found"), "{kind}: {stderr}");
        case.write("s.ld", "INSERT AFTER .text;\n");
        let (linked, stderr) = link(&case, "ld", &[kind, "-T", "s.ld"]);
        assert!(linked, "{kind}: {stderr}");
    }
    // The default script for -r also describes relocation sections.
    for anchor in [".data", ".rela.text", ".rela.data.rel.ro", ".rela.ifunc", ".rela.lbss", ".rela.plt"] {
        case.write("s.ld", &format!("SECTIONS {{ .x : {{ BYTE(1) }} }} INSERT AFTER {anchor};\n"));
        let (linked, stderr) = link(&case, "ld", &["-r", "-T", "s.ld"]);
        assert!(linked, "{anchor}: {stderr}");
    }
}

/// Which relocation sections GNU ld's script for -r describes is up to the
/// machine: those of PowerPC64's TOC, and of `.iplt` or `.ifunc`.
#[test]
fn gnu_relocatable_insert_anchors_are_the_machines() {
    let toc = [".rela.toc", ".rela.toc1", ".rela.tocbss", ".rela.opd", ".rela.iplt"];
    for (triple, emulation, taken, refused) in [
        ("powerpc64le-linux-gnu", "elf64lppc", &toc[..], &[".rela.ifunc"][..]),
        ("powerpc64-linux-gnu", "elf64ppc", &toc, &[".rela.ifunc"]),
        ("s390x-linux-gnu", "elf64_s390", &[".rela.ifunc"], &[".rela.iplt", ".rela.toc", ".rela.opd"]),
        ("arm-linux-gnueabihf", "armelf_linux_eabi", &[".rel.iplt"], &[".rel.ifunc", ".rel.toc"]),
    ] {
        if !bald_test_support_base::elf_tools::available(&format!("{triple}-gcc")) {
            eprintln!("skipping: no {triple} compiler");
            continue;
        }
        let case = BinCase::assembled("host.o", SOURCE);
        case.write("a.c", "int start;\n");
        let compiled = std::process::Command::new(format!("{triple}-gcc"))
            .args(["-c", "a.c", "-o", "a.o"])
            .current_dir(&case.dir)
            .status();
        assert!(compiled.unwrap().success());
        for (anchors, takes) in [(taken, true), (refused, false)] {
            for anchor in anchors {
                case.write("s.ld", &format!("SECTIONS {{ .x : {{ BYTE(1) }} }} INSERT AFTER {anchor};\n"));
                let (linked, stderr) = link(&case, "ld", &["-m", emulation, "-r", "-T", "s.ld"]);
                assert_eq!(linked, takes, "{triple} {anchor}: {stderr}");
            }
        }
    }
}

#[test]
fn gnu_reads_a_t_script_once() {
    let case = BinCase::assembled("a.o", SOURCE);
    case.write("x.ld", "x = 1;\n");
    case.write("y.ld", "y = 1;\n");
    case.write("include.ld", "INCLUDE x.ld\nz = 1;\n");
    for options in [
        &["-T", "x.ld", "-T", "x.ld"][..],
        &["-T", "x.ld", "x.ld"],
        &["x.ld", "-T", "x.ld"],
        &["-T", "include.ld", "-T", "x.ld"],
        &["-T", "x.ld", "-T", "include.ld"],
    ] {
        let (linked, stderr) = link(&case, "ld", options);
        assert!(
            !linked && stderr.contains("linker script file 'x.ld' appears multiple times"),
            "{options:?}: {stderr}"
        );
        let (linked, stderr) = link(&case, "ld.lld", options);
        assert!(linked, "ld.lld {options:?}: {stderr}");
    }
    for options in [&["-T", "x.ld", "-T", "y.ld"][..], &["x.ld", "x.ld"], &["-T", "include.ld", "x.ld"]] {
        let (linked, stderr) = link(&case, "ld", options);
        assert!(linked, "{options:?}: {stderr}");
    }
}

#[test]
fn gnu_defined_and_exclude_file_need_names() {
    let case = BinCase::assembled("a.o", SOURCE);
    for script in ["x = DEFINED(1);\n", "SECTIONS { .text : { *(EXCLUDE_FILE() .text) } }\n"] {
        case.write("s.ld", script);
        let (linked, stderr) = link(&case, "ld", &["-T", "s.ld"]);
        assert!(!linked && stderr.contains("failed to parse linker script"), "{script}: {stderr}");
    }
}

#[test]
fn lld_warns_about_script_statements_without_effect() {
    let case = BinCase::assembled("a.o", SOURCE);
    for (script, warning) in [
        ("NOCROSSREFS(.text)\nSECTIONS { .text : { *(.text) } }\n", "ignored with fewer than 2 output sections"),
        (
            "MEMORY { r : ORIGIN = 0x800000, LENGTH = 0x10000 }\n\
             SECTIONS { .text : { *(.text) } >r .own : { *(.own) } >r .info : { *(.info) } >r }\n",
            "ignoring memory region assignment for non-allocatable section '.info'",
        ),
    ] {
        case.write("s.ld", script);
        let (linked, stderr) = link(&case, "ld.lld", &["-T", "s.ld"]);
        assert!(linked && stderr.matches(warning).count() == 1, "{script}: {stderr}");
        let (linked, stderr) = link(&case, "ld", &["-T", "s.ld"]);
        assert!(linked && !stderr.contains(warning), "{script}: {stderr}");
    }
}

#[test]
fn gnu_needs_placed_sections_in_addresses() {
    let case = BinCase::assembled("a.o", SOURCE);
    let data = ".own 0x2000 : { *(.own) }";
    for (header, name, message) in [
        ("ADDR(.text) :", ".text", "forward reference address expression for section .text"),
        ("ADDR(.own) :", ".text", "forward reference address expression for section .text"),
        ("ADDR(.own) :", ".none", "forward reference address expression for section .none"),
        (": SUBALIGN(LOADADDR(.own))", ".text", "nonconstant expression for subsection alignment"),
        ("SIZEOF(.own) :", ".text", ""),
        (": SUBALIGN(0 ? ADDR(.own) : 8)", ".text", ""),
        (": SUBALIGN(ADDR(.own))", ".none", ""),
    ] {
        case.write("s.ld", &format!("SECTIONS {{ {name} {header} {{ *({name}) }} {data} }}\n"));
        for kind in ["-r", "-static"] {
            let (linked, stderr) = link(&case, "ld", &[kind, "-T", "s.ld"]);
            assert_eq!(linked, message.is_empty(), "{name} {header} {kind}: {stderr}");
            assert!(stderr.contains(message), "{name} {header} {kind}: {stderr}");
        }
    }
    case.write(
        "s.ld",
        &format!("SECTIONS {{ {data} .text ADDR(.own) + 0x1000 : SUBALIGN(ADDR(.own)) {{ *(.text) }} }}\n"),
    );
    let (linked, stderr) = link(&case, "ld", &["-T", "s.ld"]);
    assert!(linked, "{stderr}");
}

#[test]
fn lld_evaluates_a_partial_links_load_addresses() {
    let case = BinCase::assembled("a.o", SOURCE);
    for (at, message) in [("nosuch", "nosuch"), ("1 / 0", "division by zero"), ("0x5000", "")] {
        case.write("s.ld", &format!("SECTIONS {{ .text : AT({at}) {{ *(.text) }} }}\n"));
        let (linked, stderr) = link(&case, "ld.lld", &["-r", "-T", "s.ld"]);
        assert_eq!(linked, message.is_empty(), "{at}: {stderr}");
        assert!(stderr.contains(message), "{at}: {stderr}");
    }
}

#[test]
fn lld_asserts_before_the_first_section_see_a_zero_dot() {
    // LLD places orphans after a leading ASSERT, as after an assignment to `.`.
    let case = BinCase::assembled("a.o", SOURCE);
    for (condition, accepted) in [(". == 0", true), (". != 0", false)] {
        case.write(
            "s.ld",
            &format!("ASSERT({condition}, \"dot\"); SECTIONS {{ . = 0x1000; .text : {{ *(.text) }} }}\n"),
        );
        let (linked, stderr) = link(&case, "ld.lld", &["-T", "s.ld"]);
        assert_eq!(linked, accepted, "{condition}: {stderr}");
    }
}
