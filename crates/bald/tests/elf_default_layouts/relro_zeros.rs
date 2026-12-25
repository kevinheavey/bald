//! RELRO protects the GOT behind a `.data.rel.ro` that no input has bytes for.
#![cfg(all(target_os = "linux", target_arch = "x86_64"))]

use bald_test_support_base::bald_as;
use bald_test_support_base::elf_core::TestDir;
use bald_test_support_drivers::CheckedCommand;
use bald_test_support_host_tools::elf_image::Image;
use std::process::Command;

const LIBRARY: &str =
    ".globl f\n.type f,@function\n.text\nf: ret\n.size f,.-f\n.section .note.GNU-stack,\"\",@progbits\n";
const PROGRAM: &str = ".globl _start\n.text\n_start: call f@PLT\n.data\n.quad 1\n.section .data.rel.ro,\"aw\",@nobits\n.zero 6000\n\
                       .section .note.GNU-stack,\"\",@progbits\n";

const PT_LOAD: u32 = 1;
const PT_GNU_RELRO: u32 = 0x6474_e552;
const PF_W: u32 = 2;

/// GNU ld 2.42 stores the zeros and has one writable segment.
#[test]
fn gnu_relro_covers_the_got_behind_zeros() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let library = t.path("libf.so");
    let source = t.object("library.s", LIBRARY);
    let linker = bald_as(t.dir.path(), "ld.bfd");
    Command::new(&linker).args(["-shared", "-o"]).arg(&library).arg(source).checked_as("link the library");
    let source = t.object("program.s", PROGRAM);
    let output = t.path("program");
    Command::new(&linker)
        .args(["-z", "now", "-z", "relro", "-o"])
        .arg(&output)
        .args([&source, &library])
        .checked_as("link zeros in front of the GOT");
    let image = Image::read(&output);
    let relro = image.segments.iter().find(|s| s.kind == PT_GNU_RELRO).expect("a RELRO segment");
    for name in [".data.rel.ro", ".dynamic", ".got.plt"] {
        let section = image.expect(name);
        let covered = relro.vaddr <= section.addr && section.addr + section.size <= relro.vaddr + relro.memsz;
        assert!(covered, "{name} at {:#x} is outside RELRO", section.addr);
    }
    let writable = image.segments.iter().filter(|s| s.kind == PT_LOAD && s.flags & PF_W != 0).count();
    assert_eq!(writable, 1);
}

/// Without such sections behind it, `.data.rel.ro` takes no bytes of the file, as in GNU ld 2.42.
#[test]
fn gnu_leaves_relro_zeros_out_of_the_file_without_a_got() {
    const SHT_NOBITS: u32 = 8;
    for (name, before) in [
        ("alone", ""),
        ("array", ".section .init_array,\"aw\"\n.quad 0\n"),
        ("threads", ".section .tdata,\"awT\",@progbits\n.quad 1\n"),
        ("data", ".data\n.quad 1\n"),
        ("named", ".section named,\"aw\"\n.quad 1\n"),
    ] {
        let Some(mut t) = TestDir::x86_64() else { return };
        let zeros = ".section .data.rel.ro,\"aw\",@nobits\n.zero 64\n.section .note.GNU-stack,\"\",@progbits\n";
        let object = t.object("zeros.s", &format!(".globl _start\n.text\n_start: ret\n{before}{zeros}"));
        let output = t.path("zeros");
        Command::new(bald_as(t.dir.path(), "ld.bfd"))
            .args(["-z", "relro", "-o"])
            .arg(&output)
            .arg(object)
            .checked_as("link a .data.rel.ro of zeros");
        assert_eq!(Image::read(&output).expect(".data.rel.ro").kind, SHT_NOBITS, "{name}");
    }
}
