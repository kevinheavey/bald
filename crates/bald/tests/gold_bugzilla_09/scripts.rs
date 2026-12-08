//! Linker scripts: input specs naming files, scripts given only through
//! `-T`, `/DISCARD/` in relocatable links, memory regions, NOLOAD sections
//! and code padding.

use super::*;

/// Gold PR 18768: merging `.eh_frame_hdr` and `.eh_frame` into one output
/// section by script (also naming an undeclared `:ro` segment) hit
/// "internal error in do_sized_write". The link must end with a result or a
/// diagnostic, never a crash.
#[test]
fn pr_18768_eh_frame_hdr_and_eh_frame_in_one_output_section() {
    let Some(f) = Fixture::native(&["gcc"]) else { return };
    f.write(
        "main.ldscript",
        "OUTPUT_FORMAT(\"elf64\")\nOUTPUT_ARCH(x86_64)\n\nSECTIONS\n{\n  .my_eh_frame :\n  {\n\
         \x20   *(.eh_frame_hdr) *(.eh_frame)\n  } : ro\n}\n",
    );
    f.write("plain.ldscript", "SECTIONS\n{\n  .my_eh_frame : { *(.eh_frame_hdr) *(.eh_frame) }\n}\n");
    f.cc("gcc", "main.c", "#include <stdio.h>\nint main(void) { puts(\"hi\"); return 0; }\n", &[]);
    for script in ["main.ldscript", "plain.ldscript"] {
        let out = f.driver_link("gcc", &["-o", "main.elf", "main.o", "-T", script]);
        no_crash(&out, script);
        assert!(!stderr(&out).contains("internal error"), "{script}: {}", stderr(&out));
    }
}

/// Gold PR 18788: an output section listing a bare file name (`hw.o`, all
/// its sections) inside a MEMORY region segfaulted. The link must succeed
/// and place `foo` at the region's origin.
#[test]
fn pr_18788_bare_file_name_input_spec_in_region() {
    let Some(f) = Fixture::native(&["gcc"]) else { return };
    f.cc("gcc", "hw.c", "int foo() { return 1; }\n", &[]);
    f.write(
        "t.lnk",
        "MEMORY\n{\n\tram :\tORIGIN = 0x40300000,\tLENGTH = 0x14000\n}\n\nSECTIONS\n{\n\
         \t.text : {\n\t\t\thw.o \n\t\t\t*(.text)\n\t} > ram\n\n}\n",
    );
    f.gold_ok(&["-Tt.lnk", "hw.o", "-o", "hw"]);
    assert_eq!(f.symbol("hw", "foo"), Some(0x4030_0000));
}

const LTO_DEBUG: &str = "\t.section .gnu.lto_.debug_info,\"\",@progbits\n\t.hidden t.c.f0aceea6\n\
    \t.globl t.c.f0aceea6\nt.c.f0aceea6:\n\t.long 0x31\n\t.value 0x4\n\t.long .Ldebug_abbrev1\n\
    \t.section .gnu.lto_.debug_abbrev,\"\",@progbits\n.Ldebug_abbrev1:\n\t.uleb128 0x1\n\
    \t.section .gnu.lto_.debug_str,\"MS\",@progbits,1\n\t.string \"/abuild/rguenther/trunk-g/gcc\"\n";

/// Gold PR 18834: a `-T` script naming its input with `INPUT(t.o)` and no
/// file on the command line failed with "no input files". GNU ld links
/// `t.o`; so must the gold personality.
#[test]
fn pr_18834_script_input_command_is_the_only_input() {
    let Some(f) = Fixture::native(&["as"]) else { return };
    f.asm("t", LTO_DEBUG);
    f.write(
        "script",
        "INPUT(t.o)\nSECTIONS {\n  .debug_info 0 : { *(.gnu.lto_.debug_info*) }\n\
         \x20 .debug_abbrev 0 : { *(.gnu.lto_.debug_abbrev*) }\n  .debug_str 0 : { *(.gnu.lto_.debug_str*) }\n}\n",
    );
    f.gold_ok(&["-r", "-o", "x.o", "-Tscript"]);
    let sections = f.readelf(&["-S"], "x.o");
    for name in [".debug_info", ".debug_abbrev", ".debug_str", ".rela.debug_info"] {
        assert!(sections.contains(&format!(" {name} ")), "{name} missing:\n{sections}");
    }
}

/// Gold PR 18837: in a relocatable link, `/DISCARD/ : { *(*) }` also
/// swallowed the relocation sections of the renamed debug sections and gold
/// segfaulted. `.rela.debug_info` must survive, still pointing at
/// `.debug_abbrev`.
#[test]
fn pr_18837_discard_all_keeps_relocations_of_kept_sections() {
    let Some(f) = Fixture::native(&["as"]) else { return };
    f.asm("t", LTO_DEBUG);
    f.write(
        "d.t",
        "SECTIONS {\n  .debug_info 0 : { *(.gnu.lto_.debug_info*) }\n\
         \x20 .debug_abbrev 0 : { *(.gnu.lto_.debug_abbrev*) }\n  .debug_str 0 : { *(.gnu.lto_.debug_str*) }\n\
         \x20 /DISCARD/ : { *(*) }\n}\n",
    );
    f.gold_ok(&["-r", "-o", "x.o", "-T", "d.t", "t.o"]);
    let relocs = f.readelf(&["-r"], "x.o");
    assert!(relocs.contains(".rela.debug_info"), "{relocs}");
    assert!(relocs.contains("R_X86_64_32") && relocs.contains(".debug_abbrev + 0"), "{relocs}");
}

/// Gold PR 18837: a script input spec naming a file (`t.o(.sec)`) that is
/// not on the command line was only a filter, so nothing was linked. The
/// GNU ld manual says such a file is opened as if named on the command
/// line; Bald's GNU ld personality must do that.
#[test]
fn pr_18837_file_named_in_input_spec_is_loaded() {
    let Some(f) = Fixture::native(&["as"]) else { return };
    f.asm("t", LTO_DEBUG);
    f.asm("dummy", "\t.text\n\tnop\n");
    f.write(
        "f.t",
        "SECTIONS {\n  .debug_info : { t.o(.gnu.lto_.debug_info) }\n\
         \x20 .debug_abbrev : { t.o(.gnu.lto_.debug_abbrev) }\n  .debug_str : { t.o(.gnu.lto_.debug_str) }\n}\n",
    );
    f.ld_ok(&["-r", "-o", "x.o", "-T", "f.t", "dummy.o"]);
    let sections = f.readelf(&["-S"], "x.o");
    for name in [".debug_info", ".debug_abbrev", ".debug_str"] {
        assert!(sections.contains(&format!(" {name} ")), "{name} missing:\n{sections}");
    }
}

/// Gold PR 18847: an output section with both a start address
/// (`ALIGN(0x10000)`) and a memory region ignored the region, and the next
/// section in the region "moved backward". `.data` must start at the
/// aligned address and `.bss` follow it.
#[test]
fn pr_18847_section_address_and_region_together() {
    let Some(f) = Fixture::native(&["gcc"]) else { return };
    f.cc("gcc", "test.c", "int d = 5;\nint b;\nint main(void) { return d + b; }\n", &[]);
    f.write(
        "script.lcf",
        "MEMORY\n{\n mem : ORIGIN = 0x01000000, LENGTH = 0x01000000\n}\nPHDRS\n{\n ph_rom PT_LOAD ;\n ph_ram PT_LOAD ;\n}\n\
         SECTIONS\n{\n .text :\n {\n  *(.text)\n  *(.text.*)\n } > mem :ph_rom = 0\n\n\
         \x20.data ALIGN(0x10000) :\n {\n  *(.data)\n  *(.data.*)\n } > mem :ph_ram\n\n\
         \x20.bss :\n {\n  *(.bss)\n  *(.bss.*)\n  *(COMMON)\n } > mem :ph_ram\n}\n",
    );
    f.gold_ok(&["-T", "script.lcf", "test.o", "-o", "t"]);
    let (data, _, data_size) = f.section("t", ".data").expect(".data");
    let (bss, _, _) = f.section("t", ".bss").expect(".bss");
    assert_eq!(data, 0x0101_0000);
    assert!(bss >= data + data_size && bss < 0x0102_0000, ".bss at {bss:#x}");
}

/// Gold PR 18935: a NOLOAD output section holding only `. = . + 0x200`,
/// assigned to a PT_LOAD segment, hit "internal error in set_address". As
/// in GNU ld it must become an allocated NOBITS section of 0x200 bytes.
#[test]
fn pr_18935_noload_section_with_only_dot_assignment() {
    let Some(f) = Fixture::native(&["gcc"]) else { return };
    f.cc("gcc", "test.c", "int main() { return 0; }\n", &[]);
    f.write(
        "script.lcf",
        "PHDRS\n{\n ph_load PT_LOAD ;\n}\nSECTIONS\n{\n .text :\n {\n  *(.text)\n } :ph_load = 0\n\
         \x20.data ALIGN(0x2000) :\n {\n  *(.data)\n } :ph_load\n .bss :\n {\n  *(.bss)\n } :ph_load\n\
         \x20.init_stack (NOLOAD) :\n {\n   . = . + 0x200;\n } :ph_load\n}\n",
    );
    f.gold_ok(&["-T", "script.lcf", "test.o", "-o", "t"]);
    let sections = f.readelf(&["-S"], "t");
    let line = sections.lines().find(|line| line.contains(" .init_stack ")).expect(".init_stack");
    assert!(line.contains("NOBITS") && line.contains(" WA "), "{line}");
    assert_eq!(f.section("t", ".init_stack").map(|s| s.2), Some(0x200));
}

/// Gold PR 18975: with a linker script, padding between input sections of
/// a code section was zero bytes instead of no-ops; `.init` fragments, which
/// execution falls through, then crash. Here `.init` falls from one object
/// into the next across 11 bytes of padding and must exit with status 5.
#[test]
#[ignore = "Bald shares gold PR 18975: its gold personality pads x86 code with int3, so .init fragments cannot be fallen through"]
fn pr_18975_init_padding_is_executable_with_script() {
    let Some(f) = Fixture::native(&["as"]) else { return };
    f.asm(
        "a",
        "\t.text\n\t.globl _start\n_start:\n\tjmp init_start\n\
         \t.section .init,\"ax\",@progbits\n\t.globl init_start\ninit_start:\n\tmov $5, %edi\n",
    );
    f.asm("b", "\t.section .init,\"ax\",@progbits\n\t.balign 16\n\tmov $60, %eax\n\tsyscall\n");
    f.write(
        "a.lds",
        "SECTIONS {\n  . = 0x400000 + SIZEOF_HEADERS;\n  .text : { *(.text) }\n  .init : { *(.init) }\n}\n",
    );
    for script in [&[][..], &["-T", "a.lds"][..]] {
        f.gold_ok(&[&["a.o", "b.o", "-o", "t"], script].concat());
        assert_eq!(f.exec("t").status.code(), Some(5), "{script:?}");
    }
}
