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
    let Some(mut t) = TestDir::x86_64() else { return };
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

/// GNU ld gives each input section's dynamic relocations an input section of
/// their own, which a script can place, and `-z nocombreloc` an output section.
#[test]
fn many_files_keep_the_relocations_of_each_section_apart() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let note = ".section .note.GNU-stack,\"\",@progbits\n";
    let section = |name: &str, value: &str| format!(".section .data.{name},\"aw\"\n1: .quad {value}\n");
    let sections = [("a", "1b"), ("b", "outside"), ("c", "1b"), ("d", "outside")].map(|(n, v)| section(n, v)).concat();
    t.object("many.s", &format!("{sections}{note}"));
    t.object("one.s", &format!("{}{note}", section("e", "1b")));
    let script = t.write(
        "script.ld",
        "SECTIONS { .rela.dyn : { *(.rela.data.a) *(.rela.data.b) } .data : { *(.data.*) } .dynamic : { *(.dynamic) } }",
    );
    let image = t.path("image.so");
    const FILES: usize = 200;
    uncached(bald_bfd_executable())
        .args(["--no-fork", "-shared", "-z", "nocombreloc", "-T"])
        .arg(&script)
        .args(std::iter::repeat_n(t.path("many.o"), FILES))
        .arg(t.path("one.o"))
        .arg("-o")
        .arg(&image)
        .checked_output();
    let relocations = readelf_stdout(&["-rDW"], &image);
    let sections = readelf_stdout(&["-rW"], &image);
    let table = |name: &str| {
        let (_, table) = sections.split_once(&format!("Relocation section '{name}'")).expect("the section");
        let table = table.split("Relocation section").next().unwrap();
        let count = |kind: &str| table.lines().filter(|line| line.contains(kind)).count();
        (count("R_X86_64_RELATIVE"), count("R_X86_64_64"))
    };
    assert_eq!(table(".rela.dyn"), (FILES, FILES), "{relocations}");
    assert_eq!(table(".rela.data.c"), (FILES, 0));
    assert_eq!(table(".rela.data.d"), (0, FILES));
    assert_eq!(table(".rela.data.e"), (1, 0));
}
