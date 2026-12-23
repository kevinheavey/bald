//! What GNU ld leaves out of a program whose script pads a startup array.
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
