//! `.bss` follows all other data even if an input has bytes for it.
#![cfg(all(target_os = "linux", target_arch = "x86_64"))]

use bald_test_support_base::bald_as;
use bald_test_support_base::elf_core::TestDir;
use bald_test_support_drivers::CheckedCommand;
use bald_test_support_host_tools::elf_image::Image;
use std::process::Command;

/// A program that clears memory from `__bss_start` to `_end` must not lose other data. GNU ld 2.42 gives this order.
#[test]
fn gnu_data_precedes_a_bss_with_bytes() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source(
        "stored.s",
        ".globl _start\n.text\n_start: ret\n.quad __bss_start\n\
         .data\n.quad 1\n\
         .section .bss.y,\"aw\",@progbits\n.quad 4\n\
         .bss\n.zero 8\n\
         .section foo,\"aw\",@progbits\n.quad 2\n\
         .section .data1,\"aw\",@progbits\n.quad 3\n\
         .section zeros,\"aw\",@nobits\n.zero 8\n\
         .section .note.GNU-stack,\"\",@progbits\n",
    );
    let output = t.path("stored");
    Command::new(bald_as(t.dir.path(), "ld.bfd"))
        .args(["-static", "-o"])
        .arg(&output)
        .args(&t.objects)
        .checked_as("link a .bss with bytes");
    let image = Image::read(&output);
    let at = |name: &str| image.sections.iter().find(|s| s.name == name).unwrap().addr;
    let bss = at(".bss");
    for name in [".data", "foo", ".data1"] {
        assert!(at(name) < bss, "{name} follows .bss");
    }
    assert!(bss < at("zeros"));
    assert_eq!(image.symbols()["__bss_start"], bss);
}
