//! COMMON symbols that a script places in a code section.
#![cfg(target_os = "linux")]

use bald_test_support_base::bald_as;
use bald_test_support_base::bald_bfd_executable;
use bald_test_support_base::elf_core::TestDir;
use bald_test_support_base::elf_tools::{readelf_stdout, sym_addr};
use bald_test_support_drivers::{CheckedCommand, uncached};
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
