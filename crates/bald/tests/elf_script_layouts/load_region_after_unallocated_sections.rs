//! GNU ld's `AT>` inheritance across sections the image does not load.
#![cfg(target_os = "linux")]

use bald_test_support_base::elf_core::TestDir;
use bald_test_support_base::elf_tools::readelf_stdout;

/// A section without `AT>` in the same `>region` as the one before it takes
/// that one's load region, and a `(COPY)`, `(INFO)` or `(OVERLAY)` section is
/// one before it like any other (GNU ld 2.44). `.data` loaded at its run
/// address in RAM, so startup code copied nothing from flash.
#[test]
fn an_unallocated_section_passes_on_its_load_region() {
    let Some(mut t) = TestDir::x86_64_quiet() else { return };
    t.add_source(
        "a.s",
        ".globl _start\n_start: ret\n.data\n.long 3\n\
         .section .note.GNU-stack,\"\",@progbits\n",
    );
    for (kind, region, load) in [
        ("(COPY)", ">RAM AT>ROM", 0x100001),
        ("(INFO)", ">RAM AT>ROM", 0x100001),
        ("(OVERLAY)", ">RAM AT>ROM", 0x100001),
        ("(COPY)", ">ROM", 0x300000),
    ] {
        let script = t.write(
            "s.ld",
            format!(
                "MEMORY {{ ROM : ORIGIN = 0x100000, LENGTH = 1M RAM : ORIGIN = 0x300000, LENGTH = 1M }}
                 SECTIONS {{ .text : {{ *(.text) }} >ROM .c {kind} : {{ LONG(1) }} {region}
                 .data : {{ *(.data) }} >RAM }}"
            ),
        );
        let (image, output) = t.link(&["-flavor", "ld.bfd", "-T", script.to_str().unwrap()]);
        assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
        let headers = readelf_stdout(&["-lW"], &image);
        let wanted = format!("0x{:016x} 0x{load:016x}", 0x300000);
        assert!(headers.lines().any(|line| line.contains("LOAD") && line.contains(&wanted)), "{kind}: {headers}");
    }
}

/// GNU ld 2.44 makes these tables for every dynamic link, so a script can
/// read their size before anything fills them; other names stay errors.
#[test]
fn the_size_of_an_unused_linker_table_is_zero() {
    let Some(mut t) = TestDir::x86_64_quiet() else { return };
    t.add_source("a.s", ".globl _start\n_start: ret\n.section .note.GNU-stack,\"\",@progbits\n");
    for (table, links) in [(".plt", true), (".dynbss", true), (".data.rel.ro", true), (".pltt", false)] {
        let script = t.write("s.ld", format!("SECTIONS {{ .text : {{ *(.text) }} . = . + SIZEOF({table}); }}"));
        let (_, output) = t.link(&["-flavor", "ld.bfd", "-shared", "-T", script.to_str().unwrap()]);
        assert_eq!(output.status.success(), links, "{table}: {}", String::from_utf8_lossy(&output.stderr));
    }
}

/// GNU ld drops an empty section, whose `ALIGN` reads `.` in the region
/// before its own: it takes no room there, nor leaves the region below its origin.
#[test]
fn a_removed_aligned_section_leaves_its_region_alone() {
    let Some(mut t) = TestDir::x86_64_quiet() else { return };
    t.add_source(
        "a.s",
        ".globl _start\n_start: ret\n.section .e,\"aw\",@nobits\n.data\n.long 3\n\
         .section .note.GNU-stack,\"\",@progbits\n",
    );
    for (first, address) in [("", 0x300000), (".pre : { LONG(1) } >RAM AT>ROM", 0x300004)] {
        let script = t.write(
            "s.ld",
            format!(
                "MEMORY {{ ROM : ORIGIN = 0x100000, LENGTH = 1M RAM : ORIGIN = 0x300000, LENGTH = 1M }}
                 SECTIONS {{ .text : {{ *(.text) }} >ROM {first} .e ALIGN(32) : {{ *(.e) }} >RAM AT>ROM
                 .data : {{ *(.data) }} >RAM AT>ROM ASSERT(ADDR(.data) == {address}, \"data\") }}"
            ),
        );
        let (_, output) = t.link(&["-flavor", "ld.bfd", "-T", script.to_str().unwrap()]);
        assert!(output.status.success(), "{first}: {}", String::from_utf8_lossy(&output.stderr));
    }
}
