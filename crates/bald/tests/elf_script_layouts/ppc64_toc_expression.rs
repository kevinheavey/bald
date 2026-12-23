//! `.TOC.` in a PowerPC64 script's expressions, as Linux's
//! `arch/powerpc/boot/zImage.lds.S` reads it.
#![cfg(target_os = "linux")]

use crate::support::{link, nm_values};
use bald_test_support_base::elf_core::TestDir;
use bald_test_support_drivers::bald_link;
use std::process::Command;

const SOURCE: &str = ".abiversion 2\n.text\n.globl _start\n_start:\naddis 2,12,.TOC.-_start@ha\n\
    addi 2,2,.TOC.-_start@l\naddis 3,2,a@got@ha\nld 3,a@got@l(3)\nblr\n.data\n.globl a\na: .quad 1\n";

/// The value was unknown: `DEFINED` chose the fallback, eight bytes off GNU's
/// TOC when `.got` is not on a 256-byte boundary, and a plain read failed.
#[test]
fn a_script_reads_the_toc_pointer() {
    let Some(t) = TestDir::requiring(&["clang", "nm"], "clang or nm is missing") else { return };
    t.write("o.s", SOURCE);
    let assembled = Command::new("clang")
        .args(["--target=powerpc64le-linux-gnu", "-c", "-o"])
        .args([t.path("o.o"), t.path("o.s")])
        .output()
        .unwrap();
    if !assembled.status.success() {
        eprintln!("skipping: clang lacks PowerPC64");
        return;
    }
    t.write(
        "toc.ld",
        "SECTIONS { . = 0x10000; early = .TOC.; .text : { *(.text) }\n\
         . = ALIGN(256) + 8; .got : { got = .; *(.got .toc) } .data : { *(.data) QUAD(.TOC.) }\n\
         chosen = DEFINED(.TOC.) ? .TOC. : ADDR(.got) + 1; }\n",
    );
    for (flavour, offset) in [("ld.bfd", 0x7ff8), ("ld.lld", 0x8000)] {
        let ld = bald_link(&t, flavour);
        for mode in ["-no-pie", "-pie"] {
            let out = link(&t, &ld, &["-m", "elf64lppc", mode, "-T", "toc.ld", "o.o", "-o", "image"]);
            assert!(out.status.success(), "{flavour} {mode}: {}", String::from_utf8_lossy(&out.stderr));
            let symbols = nm_values(&t.path("image"));
            let value = |name: &str| symbols.iter().find(|s| s.0 == name).map(|s| s.1);
            let toc = value("got").map(|got| got + offset);
            assert_eq!(value("early"), toc, "{flavour} {mode}: {symbols:x?}");
            assert_eq!(value("chosen"), toc, "{flavour} {mode}: {symbols:x?}");
        }
    }
}
