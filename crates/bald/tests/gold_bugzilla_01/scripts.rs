//! Linker scripts: `-r` with SECTIONS, INPUT and TARGET commands, AT with
//! `-N`/`-n`, and script control of note sections.

use super::*;

/// Gold PR 6992: in a `-r` link with a SECTIONS script gold gave section
/// symbols and local symbols the output section's address, so string
/// constants were mis-relocated in the final program. The relocatable
/// output must keep section addresses at zero and the program must print
/// the right strings.
#[test]
fn pr_6992_relocatable_script_keeps_strings() {
    let Some(f) = Fixture::native(&["gcc"]) else { return };
    f.write(
        "script.lnk",
        "SECTIONS {\n  .text : { *(.text .stub .text.* .gnu.linkonce.t.*) }\n\
         .rodata : { *(.rodata .rodata.* .gnu.linkonce.r.*) }\n\
         .data : { *(.data .data.* .got* .gnu.linkonce.d.*) }\n\
         .bss : { *(.bss .bss.* .gnu.linkonce.b.*) }\n}\n",
    );
    f.cc(
        "gcc",
        "greet.c",
        "const char *greet(void) { static const char *s = \"second string\"; return s; }\n",
        &["-O0", "-g"],
    );
    f.cc(
        "gcc",
        "main.c",
        "#include <stdio.h>\nconst char *greet(void);\n\
         int main(void) { printf(\"hello world\\n\"); puts(greet()); return 0; }\n",
        &["-O0", "-g"],
    );
    f.gold_ok(&["-r", "-o", "relocatable.o", "--script", "script.lnk", "greet.o", "main.o"]);
    for line in f.readelf(&["-S"], "relocatable.o").lines().filter(|line| line.contains("] .")) {
        let rest = line.split_once(']').unwrap().1;
        let addr = rest.split_whitespace().nth(2).unwrap();
        assert!(u64::from_str_radix(addr, 16).unwrap() == 0, "-r output section has an address: {line}");
    }
    for line in f.readelf(&["-s"], "relocatable.o").lines().filter(|line| line.contains(" SECTION ")) {
        let value = line.split_whitespace().nth(1).unwrap();
        assert!(u64::from_str_radix(value, 16).unwrap() == 0, "section symbol with a value: {line}");
    }
    f.run_ok("gcc", &["-o", "main", "relocatable.o"]);
    assert_eq!(stdout(&f.exec("main")), "hello world\nsecond string\n");
}

/// Gold PR 7088: gold failed to parse an input file that is a linker script
/// whose only command is `INPUT(` with the file name and `)` on separate
/// lines. Such a script (named like an archive) must add its file to the
/// link.
#[test]
fn pr_7088_input_command_script_as_input_file() {
    let Some(f) = Fixture::native(&["gcc"]) else { return };
    f.cc("gcc", "hello.c", "#include <stdio.h>\nint main(void) { printf(\"Hello, world!\\n\"); return 0; }\n", &[]);
    f.gold_ok(&["-r", "-o", "hello.a", "hello.o"]);
    f.write("final.a", "INPUT(\nhello.a\n)\n");
    f.driver_link_ok("gcc", &["-o", "final", "final.a"]);
    assert_eq!(stdout(&f.exec("final")), "Hello, world!\n");
}

/// Gold PR 10029: with `-N` or `-n`, a script placing `.text` at a high
/// address with `AT(ADDR(.text) - 0xC0000000)` hit an internal error in
/// `set_section_list_addresses`. The link must succeed with the VMA from
/// the script and the LMA from AT().
#[test]
fn pr_10029_omagic_nmagic_with_at_lma() {
    let Some(f) = Fixture::new(&["as"]) else { return };
    f.gas("as", "k", ".text\n.globl _start\n_start:\n  xor %eax, %eax\n  ret\n", &["--32"]);
    f.write(
        "ldscript2",
        "ENTRY(_start)\nSECTIONS\n{\n  . = 0xC0000000 + 0x100000;\n  _text = .;\n\
         .text :\n      AT( ADDR(.text) - 0xC0000000 )\n      { *(.text) } = 0x9090\n}\n",
    );
    for flag in ["-N", "-n"] {
        let exe = format!("k{flag}");
        f.gold_ok(&["-m", "elf_i386", flag, "-T", "ldscript2", "-o", &exe, "k.o"]);
        let (addr, _, _) = f.section(&exe, ".text").expect(".text");
        assert_eq!(addr, 0xc010_0000, "{flag}: .text VMA");
        let phdrs = f.readelf(&["-l"], &exe);
        let load = phdrs
            .lines()
            .find(|line| line.trim_start().starts_with("LOAD") && line.contains("0xc0100000"))
            .unwrap_or_else(|| panic!("{flag}: no LOAD for .text\n{phdrs}"));
        let paddr = load.split_whitespace().nth(3).unwrap();
        assert_eq!(paddr, "0x00100000", "{flag}: .text LMA\n{phdrs}");
    }
}

/// Gold PR 10030: gold did not support the TARGET command in linker
/// scripts. `TARGET(elf64-x86-64)` must be accepted, and `TARGET(binary)`
/// must make the following inputs raw binary files.
#[test]
fn pr_10030_target_command() {
    let Some(f) = Fixture::native(&["as"]) else { return };
    f.asm("start", ".text\n.globl _start\n_start: ret\n.section .note.GNU-stack,\"\",@progbits\n");
    f.write("elf.t", "TARGET(elf64-x86-64)\n");
    f.gold_ok(&["-o", "a", "start.o", "elf.t"]);
    f.gold_ok(&["-T", "elf.t", "-o", "b", "start.o"]);
    f.write("blob.bin", "ABC");
    f.write("bin.t", "TARGET(binary)\nINPUT(blob.bin)\n");
    f.gold_ok(&["-o", "c", "start.o", "bin.t"]);
    let syms = f.nm(&[], "c");
    let size =
        syms.lines().find(|line| line.ends_with("blob_bin_size")).unwrap_or_else(|| panic!("no blob symbols:\n{syms}"));
    assert!(size.starts_with("0000000000000003 "), "{size}");
}

/// Gold PR 10156: gold crashed linking the x86-64 kernel, whose scripts
/// gather `.note.*` into their own output section (and discard notes);
/// gold created its own note sections behind the script's back. With
/// `--build-id` the build ID must land in the script's `.notes` section
/// next to the input notes, and discarding notes must not crash.
#[test]
fn pr_10156_script_controls_build_id_note() {
    let Some(f) = Fixture::native(&["as"]) else { return };
    f.asm("start", ".text\n.globl _start\n_start: ret\n.section .note.GNU-stack,\"\",@progbits\n");
    f.asm("note", ".section .note.foo,\"a\",@note\n.balign 4\n.long 4, 4, 1\n.ascii \"ABC\\0\"\n.long 0x12345678\n");
    f.write(
        "notes.t",
        "SECTIONS\n{\n  . = 0x400000 + SIZEOF_HEADERS;\n  .text : { *(.text) }\n\
         .notes : { *(.note.*) }\n  .data : { *(.data) }\n}\n",
    );
    f.write(
        "discard.t",
        "SECTIONS\n{\n  . = 0x400000 + SIZEOF_HEADERS;\n  .text : { *(.text) }\n\
         .data : { *(.data) }\n  /DISCARD/ : { *(.note.*) }\n}\n",
    );
    f.gold_ok(&["--build-id", "-T", "notes.t", "-o", "kept", "start.o", "note.o"]);
    let sections = f.readelf(&["-S"], "kept");
    assert!(!sections.contains(".note.gnu.build-id"), "build ID escaped the script's .notes:\n{sections}");
    let notes = f.readelf(&["-n"], "kept");
    assert!(notes.contains("'.notes'") || notes.contains(".notes"), "{notes}");
    let id = notes.lines().find_map(|line| line.split_once("Build ID: ")).map(|(_, id)| id.trim().to_string());
    let id = id.unwrap_or_else(|| panic!("no build ID note:\n{notes}"));
    assert!(id.len() >= 16 && id.chars().any(|c| c != '0'), "build ID not filled in: {id}");
    assert!(notes.contains("ABC"), "input note lost:\n{notes}");
    f.gold_ok(&["--build-id", "-T", "discard.t", "-o", "discarded", "start.o", "note.o"]);
    assert!(!f.readelf(&["-S"], "discarded").contains(".note"), "discarded notes kept");
}
