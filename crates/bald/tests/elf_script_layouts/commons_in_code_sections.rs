//! COMMON symbols that a script places in a code section.
#![cfg(target_os = "linux")]

use bald_test_support_base::bald_as;
use bald_test_support_base::bald_bfd_executable;
use bald_test_support_base::elf_core::TestDir;
use bald_test_support_base::elf_tools::{readelf_stdout, sym_addr};
use bald_test_support_drivers::{CheckedCommand, uncached};
use bald_test_support_host_tools::asm_links::AsmLinks;
use std::path::{Path, PathBuf};

/// Link with `script`, as `ld.lld` when `lld`; the image's path.
fn link(t: &TestDir, object: &Path, script: &str, lld: bool) -> PathBuf {
    t.write("script.ld", script);
    let program = if lld { bald_as(t.dir.path(), "ld.lld") } else { bald_bfd_executable() };
    let image = t.path(if lld { "image-lld" } else { "image-gnu" });
    let _ = std::fs::remove_file(&image);
    uncached(program).args(["--no-fork", "-T"]).arg(t.path("script.ld")).input_output(object, &image).checked_output();
    image
}

/// (address, file offset) of the section `name`.
fn section(image: &Path, name: &str) -> (u64, usize) {
    readelf_stdout(&["-SW"], image)
        .lines()
        .find_map(|line| {
            let fields: Vec<_> = line.split(']').nth(1)?.split_whitespace().collect();
            (fields.first() == Some(&name))
                .then(|| (u64::from_str_radix(fields[2], 16).unwrap(), usize::from_str_radix(fields[3], 16).unwrap()))
        })
        .unwrap_or_else(|| panic!("no {name}"))
}

/// Code run from RAM often keeps its variables beside it. The storage of a
/// COMMON symbol there reads as zero, unlike the gaps around it.
#[test]
fn commons_in_a_code_section_are_zero() {
    let Some(mut t) = TestDir::x86_64_quiet() else { return };
    let object = t.object(
        "o.s",
        ".text\n.globl _start\n_start: ret\n.comm small,4,4\n.comm big,64,32\n\
         .data\n.long 1\n.section .note.GNU-stack,\"\",@progbits\n",
    );
    for fill in ["", " =0x90909090"] {
        let script =
            format!("SECTIONS {{ . = 0x10000; .text : {{ *(.text) *(COMMON) }}{fill} .data : {{ *(.data) }} }}");
        for lld in [false, true] {
            let image = link(&t, &object, &script, lld);
            let bytes = std::fs::read(&image).unwrap();
            let (address, offset) = section(&image, ".text");
            assert_eq!(bytes[offset], 0xc3);
            for (name, size) in [("small", 4), ("big", 64)] {
                let start = offset + (sym_addr(&image, name) - address) as usize;
                assert_eq!(bytes[start..start + size], vec![0; size], "{name}, fill `{fill}', lld {lld}");
            }
        }
    }
}

/// A description takes the COMMON symbols of the files it names. GNU ld puts
/// those of the other files in the first section that spells out `COMMON`;
/// a wildcard does not count, and LLD puts them in .bss.
#[test]
fn commons_of_files_a_script_does_not_name_stay_out_of_its_sections() {
    let Some(t) = AsmLinks::ready(&["clang", "readelf"], true) else { return };
    let first = t.obj("first", ".globl _start\n_start: ret\n.comm one,64,16\n.data\n.quad 1\n");
    let second = t.obj("second", ".comm two,8,8\n");
    // Enough sections for a parallel layout.
    let many: String = (0..9000).map(|i| format!(".section .text.{i},\"ax\"\nret\n")).collect();
    let many = t.obj("many", &many);
    let empty = t.obj("empty", "");
    let homes = |linker: &Path, script: &str, rest: &str| {
        t.write("t.ld", &format!("SECTIONS {{ .text : {{ *(.text .text.*) }} {script} }}"));
        let out = t.link(linker, &["-T", "t.ld", &first, &second, rest]);
        assert!(out.status.success(), "{script}: {}", String::from_utf8_lossy(&out.stderr));
        let image = t.path("out");
        let sections = readelf_stdout(&["-SW"], &image);
        let symbols = readelf_stdout(&["-sW"], &image);
        ["one", "two"].map(|name| {
            let row = symbols.lines().find(|line| line.ends_with(&format!(" {name}"))).unwrap();
            let index = format!("[{:>2}]", row.split_whitespace().nth(6).unwrap());
            let section = sections.lines().find_map(|line| line.trim_start().strip_prefix(&index)).unwrap();
            section.split_whitespace().next().unwrap().to_owned()
        })
    };
    for [reference, bald] in t.pairs() {
        for script in [
            ".x : { *(.data) *first.o(COMMON) }",
            ".x : { *(.data) *second.o(COMMON) }",
            ".x : { *(.data) *none.o(COMMON) }",
            ".x : { *(.data) *none.o(*) }",
            ".x : { *(.data) *second.o(*) }",
            ".x : { *(.data) *second.o }",
            ".x : { *(.data) *(EXCLUDE_FILE(*first.o) COMMON) }",
            ".x : { *(.data) *first.o(COMMON) } .y : { *none.o(COMMON) }",
            ".x : { *(.data) *none.o(*) } .y : { *none.o(COMMON) } .z : { BYTE(1) *second.o(COMMON) }",
            ".x : { *(.data) *first.o(COMMON) } .bss : { *(COMMON) }",
        ] {
            let expected = homes(&reference, script, &empty);
            for rest in [&empty, &many] {
                assert_eq!(homes(&bald, script, rest), expected, "{} {rest} {script}", bald.display());
            }
        }
    }
}

/// GNU ld sends the leftover COMMON symbols to the first description that
/// spells out `COMMON`, also when that description is `/DISCARD/`.
#[test]
fn commons_follow_a_discard_that_names_common_first() {
    let Some(t) = AsmLinks::ready(&["clang", "readelf"], true) else { return };
    let first = t.obj("first", ".globl _start\n_start: ret\n.comm one,64,16\n");
    let second = t.obj("second", ".comm two,8,8\n");
    let user = t.obj("user", ".data\n.quad two\n");
    for [reference, bald] in t.pairs() {
        for script in [
            "/DISCARD/ : { *none.o(COMMON) }",
            "/DISCARD/ : { *second.o(COMMON) }",
            "/DISCARD/ : { *none.o(COMMON) } .bss : { *first.o(COMMON) }",
            "/DISCARD/ : { *second.o(COMMON) } .bss : { *(COMMON) }",
            ".bss : { *second.o(COMMON) } /DISCARD/ : { *(COMMON) }",
            ".bss : { *none.o(COMMON) } /DISCARD/ : { *second.o(COMMON) }",
        ] {
            t.write("t.ld", &format!("SECTIONS {{ .text : {{ *(.text) }} {script} }}"));
            let commons = |linker: &Path, inputs: &[&str]| {
                let out = t.link(linker, &[&["-T", "t.ld", first.as_str(), second.as_str()], inputs].concat());
                out.status.success().then(|| ["one", "two"].map(|name| t.has_symbol(name)))
            };
            for inputs in [&[][..], &[user.as_str()]] {
                assert_eq!(commons(&bald, inputs), commons(&reference, inputs), "{} {script}", bald.display());
            }
        }
    }
}

/// Leftover COMMON symbols go to the script's `.bss`, at its address, also when
/// no object has a `.bss` section (clang writes none).
#[test]
fn leftover_commons_go_to_a_bss_description_without_inputs() {
    let Some(t) = AsmLinks::ready(&["clang", "readelf"], true) else { return };
    let object = t.obj("first", ".globl _start\n_start: ret\n.comm one,64,16\n");
    for [reference, bald] in t.pairs() {
        for (body, one) in [
            ("", 0x51_0000),
            ("*(.bss .bss.*)", 0x51_0000),
            ("bss_start = .; *(.bss .bss.*)", 0x51_0000),
            (". += 4;", 0x51_0010),
            (". = ALIGN(8); *(.bss)", 0x51_0000),
        ] {
            t.write(
                "t.ld",
                &format!(
                    "SECTIONS {{ .text 0x10000 : {{ *(.text) }} .bss 0x510000 : {{ {body} }} .tail : {{ LONG(1) }} q = one; }}"
                ),
            );
            for linker in [&reference, &bald] {
                let out = t.link(linker, &["-T", "t.ld", object.as_str()]);
                assert!(out.status.success(), "{} {body}: {out:?}", linker.display());
                assert_eq!(sym_addr(&t.path("out"), "one"), one, "{} {body}", linker.display());
                assert_eq!(section(&t.path("out"), ".bss").0, 0x51_0000, "{} {body}", linker.display());
            }
        }
    }
}
