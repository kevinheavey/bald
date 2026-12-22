//! Relocations of inputs without `SHF_ALLOC` that a script loads.
#![cfg(target_os = "linux")]

use bald_test_support_base::elf_core::TestDir;
use bald_test_support_base::elf_tools::readelf_stdout;

/// `.note : { *(.note.*) }` also takes `.note.stapsdt`, whose probe addresses
/// no loader reads. GNU ld 2.44 and LLD 23.1.5 write their link-time values
/// and no runtime relocations; this link failed ("cannot be used against
/// local symbol in read-only section"). A loaded input still gets its own.
#[test]
fn an_unloaded_note_in_a_loaded_output_needs_no_runtime_relocation() {
    let Some(mut t) = TestDir::x86_64_quiet() else { return };
    t.add_source(
        "a.s",
        ".text\n.globl _start\n_start: ret\nprobe: nop\n\
         .section .note.stapsdt,\"\",@note\n.long 8,8,3\n.asciz \"stapsdt\"\n.quad probe\n\
         .data\n.quad probe\n.section .note.GNU-stack,\"\",@progbits\n",
    );
    let script = t.write(
        "s.ld",
        "SECTIONS { . = SIZEOF_HEADERS; .note : { *(.note .note.*) } . = ALIGN(0x1000); .text : { *(.text) }
         . = ALIGN(0x1000); .data : { *(.data) } }",
    );
    for flavor in ["ld.bfd", "ld.lld"] {
        for kind in ["-pie", "-shared"] {
            let (image, output) = t.link(&["-flavor", flavor, kind, "-T", script.to_str().unwrap()]);
            assert!(output.status.success(), "{flavor} {kind}: {}", String::from_utf8_lossy(&output.stderr));
            let relocations = readelf_stdout(&["-rW"], &image);
            let count = relocations.lines().filter(|line| line.contains("R_X86_64_RELATIVE")).count();
            assert_eq!(count, 1, "{flavor} {kind}: {relocations}");
        }
    }
}
