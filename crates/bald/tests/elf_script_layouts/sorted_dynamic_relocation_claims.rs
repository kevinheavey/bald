//! GNU sorted patterns that also match the `.rela.*` sections of a dynamic
//! link: `*data` takes `.rela.data` along with `.data`.
#![cfg(target_os = "linux")]

use bald_test_support_base::bald_bfd_executable;
use bald_test_support_base::elf_core::TestDir;
use bald_test_support_base::elf_tools::readelf_stdout;
use bald_test_support_drivers::{CheckedCommand, uncached};

/// Each input's records are a group of their own in the sorted run. No
/// count of groups but one used to link.
#[test]
fn sorted_patterns_claim_the_relocations_of_every_input() {
    let Some(mut t) = TestDir::x86_64_quiet() else { return };
    let note = ".section .note.GNU-stack,\"\",@progbits\n";
    t.object("a.s", &format!(".data\n.globl a\na: .quad a\n{note}"));
    t.object("b.s", &format!(".section .rodata,\"a\"\n.quad a\n{note}"));
    t.object("c.s", &format!(".text\nret\n{note}"));
    let script = t.write("script.ld", "SECTIONS { .bb : { *(SORT_BY_NAME(*data) .data.*) } }");
    for (inputs, records) in [(["c.o"].as_slice(), 0), (&["a.o", "c.o"], 1), (&["a.o", "b.o"], 2)] {
        let image = t.path("image.so");
        uncached(bald_bfd_executable())
            .args(["--no-fork", "-shared", "-z", "notext", "-T"])
            .arg(&script)
            .args(inputs.iter().map(|name| t.path(name)))
            .arg("-o")
            .arg(&image)
            .checked_output();
        let relocations = readelf_stdout(&["-rDW"], &image);
        assert_eq!(relocations.matches("R_X86_64_64").count(), records, "{inputs:?}:\n{relocations}");
    }
}
