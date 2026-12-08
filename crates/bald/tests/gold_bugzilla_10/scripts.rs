//! Linker scripts: MEMORY regions, LMAs, INSERT, `-r --script` and
//! `--emit-relocs` with `.rela` statements.

use super::*;

/// (VMA, LMA) of section `name` from `objdump -h`.
fn vma_lma(f: &Fixture, file: &str, name: &str) -> (u64, u64) {
    let headers = f.objdump(&["-h"], file);
    headers
        .lines()
        .find_map(|line| {
            let fields: Vec<&str> = line.split_whitespace().collect();
            (fields.len() >= 5 && fields[1] == name)
                .then(|| (u64::from_str_radix(fields[3], 16).unwrap(), u64::from_str_radix(fields[4], 16).unwrap()))
        })
        .unwrap_or_else(|| panic!("no {name} in {file}:\n{headers}"))
}

/// Gold PR 19278: with a script that puts everything in a MEMORY region
/// starting at 0x800000, gold prepended the file and program headers to the
/// first segment, below the region ("creating a segment to contain the file
/// and program headers outside of any MEMORY region"). Every PT_LOAD must
/// stay inside the region, with no such warning.
#[test]
fn pr_19278_no_load_segment_outside_memory_region() {
    let Some(f) = Fixture::native(&["as"]) else { return };
    f.asm("main", ".global _start\n_start:\n\tret\n");
    f.write(
        "main.lnk",
        "ENTRY(_start)\nMEMORY\n{\n\tocram : ORIGIN = 0x800000, LENGTH = 0x200000\n}\n\
         SECTIONS\n{\n\t.text : { *(.text) *(.note.gnu.build-id) *(.rodata*) } > ocram\n\
         \t.data : { *(.data) *(.sdata) } > ocram\n\t.bss : { *(.bss) *(.sbss) } > ocram\n}\n",
    );
    let out = f.gold_ok(&["--build-id", "-T", "main.lnk", "main.o", "-o", "main"]);
    let text = stderr(&out);
    assert!(!text.contains("MEMORY"), "{text}");
    let segments = f.readelf(&["-l"], "main");
    for line in segments.lines().filter(|line| line.trim_start().starts_with("LOAD")) {
        let fields: Vec<&str> = line.split_whitespace().collect();
        let vaddr = u64::from_str_radix(fields[2].trim_start_matches("0x"), 16).unwrap();
        let memsz = u64::from_str_radix(fields[5].trim_start_matches("0x"), 16).unwrap();
        assert!(vaddr >= 0x800000 && vaddr + memsz <= 0xa00000, "PT_LOAD outside ocram: {line}\n{segments}");
    }
}

/// Gold PR 19291: in `-r --script` links where the script gave `.rodata` a
/// non-zero address, local symbols such as `.LC0` were written with that
/// address added, so the final link read past the end of the merged string
/// section ("access beyond end of merged section") or printed garbage. The
/// final program must print "ello world" (the string literal + 1).
#[test]
fn pr_19291_relocatable_script_local_symbols_section_relative() {
    let Some(f) = Fixture::native(&["g++"]) else { return };
    f.cc(
        "g++",
        "main.cpp",
        "#include <stdio.h>\n\nint\nmain() {\n    fprintf(stderr, \"hello world\\n\" + 1);\n}\n",
        &["-O2", "-g"],
    );
    f.write(
        "script.lnk",
        "SECTIONS {\n    .text : { *(.text .stub .text.* .gnu.linkonce.t.*) }\n\
         .rodata : { *(.rodata .rodata.* .gnu.linkonce.r.*) }\n\
         .data : { *(.data .data.* .got* .gnu.linkonce.d.*) }\n\
         .bss : { *(.bss .bss.* .gnu.linkonce.b.*) }\n}\n",
    );
    f.gold_ok(&["-r", "-o", "relocatable.o", "--script", "script.lnk", "main.o"]);
    let symbols = f.readelf(&["-s"], "relocatable.o");
    let (_, _, rodata_size) = f.section("relocatable.o", ".rodata").expect("no .rodata in relocatable.o");
    for line in symbols.lines().filter(|line| line.contains(".LC")) {
        let value = u64::from_str_radix(line.split_whitespace().nth(1).unwrap(), 16).unwrap();
        assert!(value < rodata_size, "local symbol not section-relative: {line}");
    }
    f.driver_link_ok("g++", &["-g", "-o", "main", "relocatable.o"]);
    let run = f.exec("main");
    assert!(run.status.success(), "{}", stderr(&run));
    assert_eq!(stderr(&run), "ello world\n");
}

/// Gold PR 19326 (a duplicate of PR 15373): Swift's linker script, which
/// defines `.swift2_protocol_conformances_start` (a symbol starting with a
/// dot), stores `SIZEOF(...) - 8` and ends with `INSERT AFTER .dtors`,
/// could not be used. GNU ld links it, inserting the section, with the
/// QUAD holding 16 (24 bytes in all: the QUAD and 16 bytes of input).
#[test]
fn pr_19326_swift_insert_after_dtors_script() {
    let Some(f) = Fixture::native(&["as"]) else { return };
    f.write(
        "swift.ld",
        "SECTIONS\n{\n  .swift2_protocol_conformances :\n  {\n    .swift2_protocol_conformances_start = . ;\n\
         \x20   QUAD(SIZEOF(.swift2_protocol_conformances) - 8) ;\n    *(.swift2_protocol_conformances) ;\n  }\n}\n\
         INSERT AFTER .dtors\n",
    );
    f.asm(
        "swift",
        "\t.section .swift2_protocol_conformances,\"a\"\n\t.quad 1, 2\n\t.text\n\t.globl _start\n_start:\n\
         \tmovq .swift2_protocol_conformances_start(%rip), %rax\n\tret\n",
    );
    f.ld_ok(&["-T", "swift.ld", "swift.o", "-o", "swift"]);
    let (addr, _, size) = f.section("swift", ".swift2_protocol_conformances").expect("section not placed");
    assert_eq!(size, 24);
    assert_eq!(f.symbol("swift", ".swift2_protocol_conformances_start"), Some(addr));
    let bytes = f.section_bytes("swift", ".swift2_protocol_conformances");
    assert_eq!(u64::from_le_bytes(bytes[..8].try_into().unwrap()), 16, "QUAD(SIZEOF - 8)");
}

/// Gold PR 20062: linking a UEFI module (`-q --gc-sections` with EDK2's
/// GccBase.lds, which has a `.rela (INFO) : { *(.rela .rela.*) }`
/// statement) hit an internal error in `do_layout`. GNU ld links it,
/// keeping the emitted relocations as `.rela.*` sections and still
/// collecting unused sections.
#[test]
fn pr_20062_emit_relocs_gc_sections_with_rela_script_statement() {
    let Some(f) = Fixture::native(&["gcc"]) else { return };
    f.cc(
        "gcc",
        "hello.c",
        "int data_var = 5;\nint *ptr = &data_var;\nint unused_fn(void) { return 1; }\n\
         int _ModuleEntryPoint(void) { return *ptr; }\n",
        &["-O2", "-ffunction-sections", "-fdata-sections", "-fno-pic"],
    );
    f.write(
        "GccBase.lds",
        "SECTIONS {\n  . = PECOFF_HEADER_SIZE;\n\
         .text : ALIGN(0x40) {\n    *(.text .text.* .stub .gnu.linkonce.t.*)\n    *(.rodata .rodata.* .gnu.linkonce.r.*)\n\
         \x20   *(.got .got.*)\n    . = ALIGN(0x20);\n  }\n\
         .data ALIGN(0x40) : {\n    *(.data .data.* .gnu.linkonce.d.*)\n    *(.bss .bss.*)\n  }\n\
         .rela (INFO) : {\n    *(.rela .rela.*)\n  }\n\
         /DISCARD/ : {\n    *(.note.GNU-stack) *(.gnu_debuglink) *(.interp) *(.dynsym) *(.dynstr) *(.dynamic) \
         *(.hash .gnu.hash) *(.comment)\n  }\n}\n",
    );
    f.gold_ok(&[
        "-o",
        "Hello.dll",
        "-nostdlib",
        "-n",
        "-q",
        "--gc-sections",
        "-z",
        "common-page-size=0x40",
        "--entry",
        "_ModuleEntryPoint",
        "-u",
        "_ModuleEntryPoint",
        "-melf_x86_64",
        "--oformat=elf64-x86-64",
        "hello.o",
        "--defsym=PECOFF_HEADER_SIZE=0x228",
        "--script=GccBase.lds",
    ]);
    let relocs = f.readelf(&["-r"], "Hello.dll");
    assert!(relocs.contains("R_X86_64_PC32") && relocs.contains(" ptr "), "{relocs}");
    assert!(relocs.contains("R_X86_64_64") && relocs.contains(" data_var "), "{relocs}");
    assert!(f.symbol("Hello.dll", "unused_fn").is_none(), "--gc-sections kept unused_fn");
    assert!(f.symbol("Hello.dll", "_ModuleEntryPoint").is_some());
}

/// Gold PR 20280: with `.text : AT(0x1000000)` followed by a `.data` with
/// no AT, gold gave `.data` LMA == VMA. As GNU ld documents (and does),
/// the next section in the same (default) region keeps the previous
/// section's VMA-LMA difference, so `.data` loads at 0x1000000 + its VMA.
#[test]
fn pr_20280_lma_follows_previous_section() {
    let Some(f) = Fixture::native(&["as"]) else { return };
    f.asm("test", ".section .text\n  nop\n.section .data\n  .long 123\n");
    f.write("test.ld", "SECTIONS\n{\n  .text : AT(0x1000000) { *(.text) }\n  .data : { *(.data) }\n}\n");
    f.gold_ok(&["test.o", "-T", "test.ld", "-o", "test"]);
    let (text_vma, text_lma) = vma_lma(&f, "test", ".text");
    assert_eq!(text_lma - text_vma, 0x1000000);
    let (data_vma, data_lma) = vma_lma(&f, "test", ".data");
    assert_eq!(data_lma.wrapping_sub(data_vma), 0x1000000, ".data VMA {data_vma:#x} LMA {data_lma:#x}");
}
