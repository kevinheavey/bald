//! What GNU ld leaves out of a program whose script pads a startup array
//! or never closes its data segment.
#![cfg(target_os = "linux")]

use bald_test_support_base::elf_core::TestDir;
use bald_test_support_base::elf_tools::readelf_stdout;
use bald_test_support_base::{bald_as, bald_bfd_executable};
use bald_test_support_drivers::{CheckedCommand, uncached};
use std::path::{Path, PathBuf};

fn image(t: &TestDir, linker: &Path, script: &str, args: &[&str]) -> PathBuf {
    t.write("script.ld", script);
    let image = t.path("image");
    let _ = std::fs::remove_file(&image);
    uncached(linker)
        .args(["--no-fork"])
        .args(args)
        .arg("-T")
        .arg(t.path("script.ld"))
        .input_output(t.path("o.o"), &image)
        .checked_output();
    image
}

/// `.preinit_array : { *(.preinit_array) . = ALIGN(32); }` with no input
/// holds only zeros. A tag for it made the loader call address zero before
/// `main`. LLD 23 writes the tag for every such output, padded or not.
#[test]
fn padding_alone_does_not_make_a_startup_array() {
    let Some(mut t) = TestDir::x86_64_quiet() else { return };
    t.object("o.s", ".globl _start\n_start: ret\n.section .init_array,\"aw\",@init_array\n.quad _start\n");
    let script = "SECTIONS { . = SIZEOF_HEADERS; .dynsym : { *(.dynsym) } .dynstr : { *(.dynstr) }
        .hash : { *(.hash) } .gnu.hash : { *(.gnu.hash) } .rela.dyn : { *(.rela.dyn) } .text : { *(.text) }
        . = ALIGN(4096) + 8; .preinit_array : { *(.preinit_array) . = ALIGN(32); end = .; }
        .init_array : { *(.init_array) } .fini_array : { QUAD(0) } .dynamic : { *(.dynamic) } }";
    let tags = |linker: &Path| readelf_stdout(&["-dW"], &image(&t, linker, script, &["-pie", "-E"]));
    let gnu = tags(bald_bfd_executable().as_ref());
    assert!(gnu.contains("(INIT_ARRAY)"), "{gnu}");
    assert!(!gnu.contains("(PREINIT_ARRAY)"), "{gnu}");
    assert!(!gnu.contains("(FINI_ARRAY)"), "{gnu}");
    let lld = tags(bald_as(t.dir.path(), "ld.lld").as_ref());
    for tag in ["(PREINIT_ARRAY)", "(INIT_ARRAY)", "(FINI_ARRAY)"] {
        assert!(lld.contains(tag), "{lld}");
    }
}

/// GNU ld 2.44 writes no PT_GNU_RELRO when the script opens its data segment
/// and marks the RELRO end but has no `DATA_SEGMENT_END`. bald wrote one that
/// was not page-aligned for it, so writable data beside it became read-only. The
/// data segment still starts on the page GNU ld picks before it packs RELRO.
#[test]
fn an_unclosed_data_segment_has_no_relro() {
    let Some(mut t) = TestDir::x86_64_quiet() else { return };
    t.object("o.s", ".globl _start\n_start: ret\n.section .ro,\"aw\"\n.quad 1\n.data\n.quad 2\n");
    for (open, close, gnu, lld) in [
        ("DATA_SEGMENT_ALIGN(4096, 4096)", ". = DATA_SEGMENT_END(.);", true, true),
        ("DATA_SEGMENT_ALIGN(4096, 4096)", "", false, true),
    ] {
        let script = format!(
            "SECTIONS {{ . = 0x10000 + SIZEOF_HEADERS; .text : {{ *(.text) }} . = {open};
             .ro : {{ *(.ro) }} . = DATA_SEGMENT_RELRO_END(0, .); .data : {{ *(.data) }} {close} }}"
        );
        for (linker, expected) in [(bald_bfd_executable(), gnu), (bald_as(t.dir.path(), "ld.lld"), lld)] {
            let headers = readelf_stdout(&["-lW"], &image(&t, linker.as_ref(), &script, &["-z", "relro"]));
            assert_eq!(headers.contains("GNU_RELRO"), expected, "`{close}': {headers}");
            if !expected {
                let sections = readelf_stdout(&["-SW"], &t.path("image"));
                let ro = sections.lines().find(|line| line.contains(" .ro ")).unwrap_or_else(|| panic!("{sections}"));
                assert!(ro.contains(" 0000000000011000 "), "{ro}");
            }
        }
    }
}
