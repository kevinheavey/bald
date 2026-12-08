//! Linker-script issues.

use super::*;

const START: &str = ".globl _start\n_start: nop\n";

/// LLD #30476: `.= 0x10000;` (no space between `.` and `=`) was parsed as an
/// output section named `.=` and rejected with "`:` expected". The location
/// counter assignment should be accepted, or at least diagnosed as one.
#[test]
#[ignore = "Bald shares LLD #30476: `.=` is parsed as an output section name (\"expected `:` after the address of section .=\")"]
fn lld_30476_dot_assignment_without_space() {
    let Some(f) = Fixture::new(&["llvm-mc"]) else { return };
    let obj = f.asm("a", START);
    let script = f.write("s.ld", "SECTIONS {\n  .= 0x10000;\n  .text : { *(.text) }\n}\n");
    let out = f.link(&[obj.as_os_str(), "-T".as_ref(), script.as_os_str(), "-o".as_ref(), f.path("out").as_os_str()]);
    if out.status.success() {
        assert_eq!(section(&f.path("out"), ".text").unwrap().0, 0x10000);
        return;
    }
    let text = stderr(&out);
    assert_clean_failure(&out, "`.=` assignment");
    let lower = text.to_lowercase();
    assert!(
        lower.contains("location counter") || lower.contains("assignment") || text.contains("`. =`"),
        "the diagnostic does not say the problem is the `.=` assignment: {text}"
    );
}

/// LLD #37972: `.bss _sbss : { ... } > RAM` with an address in a different
/// MEMORY region made LLD grow the previous region (FLASH) up to that address
/// and fail with "will not fit in region 'FLASH'".
#[test]
fn lld_37972_section_address_in_other_region_does_not_grow_previous_region() {
    let Some(f) = Fixture::new(&["llvm-mc"]) else { return };
    let obj = f.asm(
        "m",
        ".text\n.globl _start\n_start: ret\n.section .rodata,\"a\"\n.long 1\n.bss\n.long 0\n.data\n.long 2\n",
    );
    let script = f.write(
        "link.x",
        "MEMORY\n{\n  FLASH : ORIGIN = 0x20400000, LENGTH = 512M\n  RAM : ORIGIN = 0x80000000, LENGTH = 16K\n}\n\
         SECTIONS\n{\n  .text : { *(.text); } > FLASH\n  .rodata : { *(.rodata); } > FLASH\n\
         PROVIDE(_sbss = ORIGIN(RAM));\n  .bss _sbss : { *(.bss); } > RAM\n\
         .data : AT(LOADADDR(.rodata) + SIZEOF(.rodata)) { *(.data); } > RAM\n\
         /DISCARD/ : { *(.eh_frame); }\n}\n",
    );
    let out = f.path("out");
    f.link_ok(&[obj.as_os_str(), "-T".as_ref(), script.as_os_str(), "-o".as_ref(), out.as_os_str()]);
    assert_eq!(section(&out, ".text").unwrap().0, 0x20400000);
    assert_eq!(section(&out, ".bss").unwrap().0, 0x80000000);
    assert_eq!(section(&out, ".data").unwrap().0, 0x80000004);
}

const PROVIDE_SCRIPT: &str = "SECTIONS {\n  .text : { *(.text) }\n  .foo : {\n    PROVIDE (__foo_start = .);\n    \
                              *(.foo.foo.*)\n    PROVIDE (__foo_end = .);\n    \
                              PROVIDE (__foo_size = __foo_end - __foo_start);\n  }\n}\n";

/// LLD #38296: a PROVIDE referenced only by another, itself unreferenced,
/// PROVIDE (`__foo_size = __foo_end - __foo_start`) was defined anyway.
/// GNU ld defines none of the three unless something references them.
#[test]
fn lld_38296_provide_referenced_only_by_unused_provide_stays_undefined() {
    let Some(f) = Fixture::new(&["llvm-mc", "llvm-nm"]) else { return };
    let script = f.write("p.ld", PROVIDE_SCRIPT);
    let plain = f.asm("plain", ".globl _start\n_start: ret\n.section .foo.foo.a,\"a\"\n.long 1\n");
    let out = f.path("plain.out");
    f.link_ok(&[plain.as_os_str(), "-T".as_ref(), script.as_os_str(), "-o".as_ref(), out.as_os_str()]);
    for name in ["__foo_start", "__foo_end", "__foo_size"] {
        assert_eq!(symbol(&out, name), None, "{name} was defined though nothing references it");
    }
    // A reference to __foo_size pulls in all three.
    let user =
        f.asm("user", ".globl _start\n_start: ret\n.data\n.quad __foo_size\n.section .foo.foo.a,\"a\"\n.long 1\n");
    let out = f.path("user.out");
    f.link_ok(&[user.as_os_str(), "-T".as_ref(), script.as_os_str(), "-o".as_ref(), out.as_os_str()]);
    assert_eq!(symbol(&out, "__foo_size"), Some(4));
    assert_eq!(symbol(&out, "__foo_end").unwrap() - symbol(&out, "__foo_start").unwrap(), 4);
}

/// LLD #39742: `foo = DEFINED(foo) ? foo : 0x1000;` always took the `foo`
/// branch, because every script-assigned symbol was pre-entered as a defined
/// absolute 0. It must default to 0x1000, and keep a `--defsym` value.
#[test]
fn lld_39742_defined_of_script_assigned_symbol() {
    let Some(f) = Fixture::new(&["llvm-mc", "llvm-nm"]) else { return };
    let obj = f.asm("a", START);
    let script = f.write(
        "d.ld",
        "SECTIONS {\n  foo = DEFINED(foo) ? foo : 0x1000;\n  ASSERT ( foo == 0x1000 , \"should not happen\" )\n}\n",
    );
    let out = f.path("d.out");
    f.link_ok(&[obj.as_os_str(), "-T".as_ref(), script.as_os_str(), "-o".as_ref(), out.as_os_str()]);
    assert_eq!(symbol(&out, "foo"), Some(0x1000));
    let script = f.write("d2.ld", "SECTIONS {\n  foo = DEFINED(foo) ? foo : 0x1000;\n}\n");
    let out = f.path("d2.out");
    f.link_ok(&[
        obj.as_os_str(),
        "-T".as_ref(),
        script.as_os_str(),
        "--defsym".as_ref(),
        "foo=0x2000".as_ref(),
        "-o".as_ref(),
        out.as_os_str(),
    ]);
    assert_eq!(symbol(&out, "foo"), Some(0x2000));
}

/// LLD #40514: inside an output section, GNU ld treats a plain number
/// assigned to `.` as relative to the section start, so `.foo 0x10000 :
/// { . = 4; foo = .; }` gives foo = 0x10004. LLD moves `.` backwards to the
/// absolute address 4 and fails.
#[test]
#[ignore = "Bald shares LLD #40514: `. = 4` inside an output section is absolute (\"`.` moved backwards\")"]
fn lld_40514_dot_assignment_in_output_section_is_section_relative() {
    let Some(f) = Fixture::new(&["llvm-mc", "llvm-nm"]) else { return };
    let obj = f.asm("a", START);
    let script = f.write("r.ld", "SECTIONS {\n  .foo 0x10000 : {\n    . = 4;\n    foo = .;\n  }\n}\n");
    let out = f.path("r.out");
    f.link_ok(&[obj.as_os_str(), "-T".as_ref(), script.as_os_str(), "-o".as_ref(), out.as_os_str()]);
    assert_eq!(symbol(&out, "foo"), Some(0x10004));
}

/// LLD #42428: in an output section placed in a MEMORY region, GNU ld
/// treats `. = 0x1000` as relative (0x42000 + 0x1000); LLD treats it as
/// absolute and fails moving the location counter backward.
#[test]
#[ignore = "Bald shares LLD #42428: `. = 0x1000` in a section in a MEMORY region is absolute (\"`.` moved backwards\")"]
fn lld_42428_dot_assignment_in_memory_region_section_is_relative() {
    let Some(f) = Fixture::new(&["llvm-mc", "llvm-nm"]) else { return };
    let obj = f.asm("a", ".section .foo,\"a\"\n.quad 1\n.section .bar,\"a\"\n.quad 1\n");
    let script = f.write(
        "m.ld",
        "MEMORY {\n  rom : ORIGIN = 0x42000, LENGTH = 0x100000\n}\nSECTIONS {\n  .baz : {\n    foo = .;\n    *(.foo)\n    \
         . = 0x1000;\n    bar = .;\n    *(.bar)\n  } > rom\n}\n",
    );
    let out = f.path("m.out");
    f.link_ok(&[obj.as_os_str(), "--script".as_ref(), script.as_os_str(), "-o".as_ref(), out.as_os_str()]);
    assert_eq!(symbol(&out, "foo"), Some(0x42000));
    assert_eq!(symbol(&out, "bar"), Some(0x43000));
}

/// LLD #44726: a linker script whose `GROUP` (or `INPUT`) names itself, or
/// a cycle of scripts, recursed until LLD overflowed its stack. The link
/// must end with a diagnostic.
#[test]
fn lld_44726_self_including_linker_script_is_diagnosed() {
    let Some(f) = Fixture::new(&[]) else { return };
    let cases: [(&str, &[(&str, &str)]); 2] =
        [("group", &[("script", "GROUP(script)\n")]), ("cycle", &[("one", "INPUT(two)\n"), ("two", "INPUT(one)\n")])];
    for (label, scripts) in cases {
        for (name, text) in scripts {
            f.write(name, text);
        }
        let first = f.path(scripts[0].0);
        let result =
            f.link_within(&[first.as_os_str(), "-o".as_ref(), f.path("out").as_os_str()], Duration::from_secs(60));
        let (ok, text) = result.unwrap_or_else(|| panic!("{label}: the link did not finish"));
        assert!(!ok && !text.contains("panicked") && !text.trim().is_empty(), "{label}: {text}");
    }
}

/// LLD #45109: GNU ld accepts `EXCLUDE_FILE(*libfoo.a:*) *(.text)`, with
/// EXCLUDE_FILE before the file pattern, and leaves libfoo.a's `.text` for
/// a later rule. LLD rejected it (newer LLD accepts it but ignores the
/// exclusion).
#[test]
#[ignore = "Bald shares LLD #45109: a leading EXCLUDE_FILE before the file pattern does not exclude the file"]
fn lld_45109_leading_exclude_file_before_file_pattern() {
    let Some(f) = Fixture::new(&["llvm-mc", "llvm-ar"]) else { return };
    let main = f.asm("main", ".globl _start\n_start: ret\n");
    let foo = f.asm("foo", ".globl foo\nfoo: nop\nnop\n");
    let archive = f.path("libfoo.a");
    output_ok(Command::new("llvm-ar").arg("rc").arg(&archive).arg(&foo), "llvm-ar");
    let script = f.write(
        "e.ld",
        "SECTIONS {\n  .text : { EXCLUDE_FILE(*libfoo.a:*) *(.text) }\n  .foo_text : { *libfoo.a:*(.text) }\n}\n",
    );
    let out = f.path("e.out");
    f.link_ok(&[
        "-T".as_ref(),
        script.as_os_str(),
        main.as_os_str(),
        archive.as_os_str(),
        "-u".as_ref(),
        "foo".as_ref(),
        "-o".as_ref(),
        out.as_os_str(),
    ]);
    assert_eq!(section(&out, ".text").map(|s| s.2), Some(1), "main.o's ret alone belongs in .text");
    assert_eq!(section(&out, ".foo_text").map(|s| s.2), Some(2), "libfoo.a's .text belongs in .foo_text");
}

/// LLD #47031: with PHDRS putting `.eh_frame_hdr` in both a PT_LOAD and the
/// PT_GNU_EH_FRAME segment, a read-only orphan section was placed after
/// `.eh_frame_hdr` and so inside PT_GNU_EH_FRAME. That segment must cover
/// `.eh_frame_hdr` alone.
#[test]
#[ignore = "Bald shares LLD #47031: a read-only orphan lands after .eh_frame_hdr inside PT_GNU_EH_FRAME"]
fn lld_47031_orphan_not_placed_in_gnu_eh_frame_segment() {
    let Some(f) = Fixture::new(&["llvm-mc"]) else { return };
    let obj = f.asm(
        "t",
        ".section .rodata,\"a\"\n.long 42\n.text\n.globl _start\n_start:\n.cfi_startproc\nret\n.cfi_endproc\n\
         .section orphan_ro,\"a\",@progbits\n.byte 1\n",
    );
    let script = f.write(
        "e.ld",
        "PHDRS\n{\n    ph_ro PT_LOAD FLAGS (0x4);\n    ph_ehframe PT_GNU_EH_FRAME FLAGS(0x4);\n    \
         ph_text PT_LOAD FLAGS (0x1 | 0x4);\n}\nSECTIONS\n{\n    .rodata : { *(.rodata .rodata.*) } : ph_ro\n    \
         .eh_frame : { *(.eh_frame) } : ph_ro\n    .eh_frame_hdr : { *(.eh_frame_hdr) } : ph_ro : ph_ehframe\n    \
         .text : { *(.text .text.*) } : ph_text\n}\n",
    );
    let out = f.path("e.out");
    f.link_ok(&[
        "-T".as_ref(),
        script.as_os_str(),
        obj.as_os_str(),
        "--eh-frame-hdr".as_ref(),
        "-o".as_ref(),
        out.as_os_str(),
    ]);
    let (hdr_addr, _, hdr_size, _) = section(&out, ".eh_frame_hdr").unwrap();
    let eh = segments(&out, "GNU_EH_FRAME");
    assert_eq!(eh.len(), 1, "{eh:?}");
    assert_eq!((eh[0].1, eh[0].4), (hdr_addr, hdr_size), "PT_GNU_EH_FRAME must cover .eh_frame_hdr alone");
}

/// LLD #47197: sections with explicit addresses inside one MEMORY region but
/// not in ascending order (`.stack 0xFFEDC`, then `.section1 0xffd00`,
/// `.section2 0xffd40`) were reported as overflowing the region, which
/// was measured from the highest address seen so far. All fit, as GNU ld
/// agrees.
#[test]
#[ignore = "Bald shares LLD #47197: non-ascending addresses in one region report a spurious region overflow"]
fn lld_47197_non_ascending_section_addresses_fit_in_region() {
    let Some(f) = Fixture::new(&["llvm-mc"]) else { return };
    let obj = f.asm(
        "sec",
        ".section .section1,\"a\"\n.fill 0xa,1,1\n.section .section2,\"a\"\n.fill 0x1e,1,2\n\
         .text\n.globl _start\n_start: ret\n",
    );
    let script = f.write(
        "sec.ld",
        "MEMORY\n{\n  RAM : ORIGIN = 0xF3F00, LENGTH = 49152\n}\nSECTIONS\n{\n  \
         .stack 0xFFEDC (NOLOAD) : AT(0xFFEDC) { _stack = .; } > RAM\n  \
         .section1 0xffd00 : AT(0xffd00) { KEEP(*(.section1)) } > RAM\n  \
         .section2 0xffd40 : AT(0xffd40) { KEEP(*(.section2)) } > RAM\n  /DISCARD/ : { *(.text) }\n}\n",
    );
    let out = f.path("sec.out");
    f.link_ok(&[
        "-T".as_ref(),
        script.as_os_str(),
        obj.as_os_str(),
        "-e".as_ref(),
        "0".as_ref(),
        "-o".as_ref(),
        out.as_os_str(),
    ]);
    assert_eq!(section(&out, ".section1").map(|s| (s.0, s.2)), Some((0xffd00, 0xa)));
    assert_eq!(section(&out, ".section2").map(|s| (s.0, s.2)), Some((0xffd40, 0x1e)));
}

/// LLD #56610: in `OVERLAY 0x1000 : AT(0x4000) { .out.empty {...}
/// .out.small {...} }` with an empty first member, the second member got an
/// LMA of 0 instead of the overlay's load address 0x4000.
#[test]
fn lld_56610_overlay_lma_after_empty_first_member() {
    let Some(f) = Fixture::new(&["llvm-mc"]) else { return };
    let obj = f.asm("ov", "nop\n.section .small, \"a\"\n.long 0\n.section .big, \"a\"\n.quad 1\n");
    let script = f.write(
        "ov.ld",
        "SECTIONS {\n  .out.big : AT(0x8000) { *(.big) }\n  OVERLAY 0x1000 : AT ( 0x4000 ) {\n    \
         .out.empty { *(.empty) }\n    .out.small { *(.small) }\n  }\n}\n",
    );
    let out = f.path("ov.out");
    f.link_ok(&[obj.as_os_str(), "--script".as_ref(), script.as_os_str(), "-o".as_ref(), out.as_os_str()]);
    let small = section(&out, ".out.small").unwrap();
    assert_eq!(small.0, 0x1000);
    let load = segments(&out, "LOAD");
    let segment = load.iter().find(|s| s.0 == small.1).unwrap_or_else(|| panic!("no LOAD for .out.small: {load:?}"));
    assert_eq!(segment.2, 0x4000, "LMA of .out.small: {load:?}");
}
