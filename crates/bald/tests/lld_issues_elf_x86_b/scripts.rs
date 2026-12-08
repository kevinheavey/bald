//! Linker-script reproducers.

use super::{TestDir, asm, assert_sane_loads_covering, lld, lld_ok, ready, section, stderr, symbol, tool_ok, write};

/// LLD #61726: an output section at 0x10000040 listed before one at
/// 0x10000000 put both in one PT_LOAD whose FileSiz/MemSiz underflowed to
/// 0xffffffffffffffc1.
#[test]
fn lld_61726_misordered_script_sections_have_sane_load_sizes() {
    if !ready(&["llvm-mc"]) {
        return;
    }
    let t = TestDir::new();
    let obj = asm(
        &t,
        "a",
        ".section log_buffer_result,\"wa\",@nobits\n  .zero 1\n.section .foo.startup_code,\"ax\",@progbits\n  .zero 1\n\
         .section .foo.startup_code_entry,\"ax\",@progbits\n  .zero 1\n.globl _start\n_start:\n",
    );
    write(
        &t,
        "a.ld",
        "SECTIONS {\n  startup_code (0x10000000 +64) : { KEEP (*(.*.startup_code)); }\n\
         \x20 startup_code_entry 0x10000000 : { KEEP (*(.*.startup_code_entry)); }\n\
         \x20 .traphandler : { *(.text.traphandler); __HEAP_END = .;} > int_dram\n}\n\
         MEMORY { int_main (r): org = 0x10000000, len = 0x00100000 }\n\
         MEMORY { int_dram (w): org = 0x20000000, len = 0x00100000 }\n",
    );
    lld_ok(&t, &["--script", "a.ld", obj.to_str().unwrap(), "-o", "a.out"]);
    assert_sane_loads_covering(&t.path("a.out"), 0x10000000, 0x10000041);
}

/// LLD #73794: the same underflow from two sections of one MEMORY region
/// given in descending address order; GNU ld writes one PT_LOAD of 0x41
/// bytes from 0x10000000.
#[test]
fn lld_73794_descending_sections_in_one_region_have_sane_load_sizes() {
    if !ready(&["llvm-mc"]) {
        return;
    }
    let t = TestDir::new();
    let obj = asm(
        &t,
        "a",
        ".section data,\"wa\",@nobits\n.zero 1\n.section .second_in_section,\"ax\",@progbits\n.zero 1\n\
         .section .first_in_section,\"ax\",@progbits\n.zero 1\n.globl _start\n_start:\n",
    );
    write(
        &t,
        "a.ld",
        "MEMORY { mem (r): org = 0x10000000, len = 0x00100000 }\nSECTIONS {\n\
         \x20 second_section (0x10000000 +64) : { KEEP (*(.second_in_section)); } > mem\n\
         \x20 first_section 0x10000000 : { KEEP (*(.first_in_section)); } > mem\n\
         \x20 /DISCARD/ : { KEEP (*(.text, data .comment, .symtab, .strtab)); }\n}\n",
    );
    lld_ok(&t, &["-T", "a.ld", obj.to_str().unwrap(), "-o", "a.out"]);
    assert_sane_loads_covering(&t.path("a.out"), 0x10000000, 0x10000041);
}

/// LLD #65159: `. += LMA_START` then `. = . - LMA_START` moved `.sbss`
/// below the start of the PT_LOAD it shared, and LLD computed its file
/// offset as `Off1 + (VA2 - VA1)`, which wrapped ("output file too large",
/// or a MemSiz near 2^64). The output must stay small and its PT_LOADs sane.
#[test]
fn lld_65159_backwards_dot_keeps_file_offsets_and_sizes_sane() {
    if !ready(&["llvm-mc"]) {
        return;
    }
    let t = TestDir::new();
    asm(
        &t,
        "test",
        ".text\n.globl _start\n_start: nop\n movl $1, %eax\n ret\n.section .text_cpu,\"ax\",@progbits\n nop\n\
         .section .sbss,\"aw\",@nobits\n .zero 4\n.data\n.long 1\n",
    );
    write(
        &t,
        "test.ld",
        "ENTRY(_start)\nSECTIONS\n{\n  .text (VMA_START) : AT(VMA_START + LMA_START) { *(.text) }\n\
         \x20 . += LMA_START;\n  _TEXTCORE_LOAD_ADDR = .;\n  .text.cpu : AT(_TEXTCORE_LOAD_ADDR) { *(.text_cpu) }\n\
         \x20 . = . -LMA_START;\n  .sbss : { *(.sbss) }\n  PROVIDE (wrs_kernel_bss_start = ADDR(.sbss)) ;\n}\n",
    );
    lld_ok(
        &t,
        &[
            "-m",
            "elf_x86_64",
            "--no-relax",
            "-X",
            "-N",
            "--eh-frame-hdr",
            "-e",
            "_start",
            "--defsym",
            "ENTRY_SYMBOL=_start",
            "--defsym",
            "VMA_START=0xffffffff90008000",
            "--defsym",
            "LMA_START=0x0",
            "--defsym",
            "LMA_START=0x70000000",
            "-Ttext",
            "00008000",
            "-defsym",
            "DATA_ALIGN=1",
            "test.o",
            "-T",
            "./test.ld",
            "-o",
            "a.out",
        ],
    );
    let image = t.path("a.out");
    assert!(std::fs::metadata(&image).unwrap().len() < 1 << 20);
    let text = section(&image, ".text").expect(".text");
    assert_sane_loads_covering(&image, text.addr, text.addr + text.size);
}

/// LLD #62728: with `--oformat=binary`, `AT(0x7DFE)` on `.sig` was ignored:
/// the boot sector came out 9 bytes long with 55 aa right after the code,
/// not 512 bytes ending in 55 aa as with GNU ld (and LLD's own ELF output).
#[test]
#[ignore = "Bald shares LLD #62728: --oformat=binary lays sections out by VMA, ignoring AT() load addresses"]
fn lld_62728_oformat_binary_honours_at_load_addresses() {
    if !ready(&["llvm-mc"]) {
        return;
    }
    let t = TestDir::new();
    asm(&t, "boot", ".text\n.globl main\nmain: jmp main\n int3\n int3\n");
    write(
        &t,
        "linker.ld",
        "ENTRY(main);\nSECTIONS\n{\n    . = 0x7C00;\n    .text : AT(0x7C00)\n    {\n        *(__start);\n\
         \x20       _text = .;\n        *(.text);\n        _text_end = .;\n    }\n\
         \x20   .sig : AT(0x7DFE)\n    {\n        SHORT(0xaa55);\n    }\n}\n",
    );
    lld_ok(&t, &["-T", "linker.ld", "boot.o", "--oformat=binary", "-o", "boot.bin"]);
    let image = std::fs::read(t.path("boot.bin")).unwrap();
    assert_eq!(image.len(), 512, "{image:02x?}");
    assert_eq!(&image[..7], &[0xe9, 0xfb, 0xff, 0xff, 0xff, 0xcc, 0xcc]);
    assert_eq!(&image[510..], &[0x55, 0xaa]);
}

/// LLD #114141: `.data : { ... } > ram AT > flash` with `--oformat binary`
/// placed `.data` by its RAM address instead of its flash load address
/// (LLD reported flash overflow). GNU ld writes `.text` then `.data`.
#[test]
#[ignore = "Bald shares LLD #114141: --oformat binary places `> ram AT > flash` data at its VMA, padding up to RAM"]
fn lld_114141_region_load_address_used_by_oformat_binary() {
    if !ready(&["llvm-mc"]) {
        return;
    }
    let t = TestDir::new();
    asm(&t, "fl", ".text\n.globl _start\n_start: .byte 0x11,0x22,0x33,0x44\n.data\n.byte 0xaa,0xbb\n");
    write(
        &t,
        "fl.ld",
        "MEMORY {\n  flash (rx) : ORIGIN = 0x0, LENGTH = 0x1000\n  ram (rwx) : ORIGIN = 0x100000, LENGTH = 0x1000\n}\n\
         SECTIONS {\n  .text : { *(.text) } > flash\n  .data : { *(.data) } > ram AT > flash\n}\n",
    );
    let out = lld(&t).args(["-T", "fl.ld", "fl.o", "--oformat", "binary", "-o", "fl.bin"]).output().unwrap();
    assert!(out.status.success(), "{}", stderr(&out));
    let image = std::fs::read(t.path("fl.bin")).unwrap();
    assert_eq!(image, [0x11, 0x22, 0x33, 0x44, 0xaa, 0xbb], "{} bytes", image.len());
}

/// LLD #77286: MEMORY region names containing `-` (`A-XXXX`) were parsed
/// as expressions (": expected, but got -"); GNU ld accepts them.
#[test]
fn lld_77286_memory_region_names_may_contain_dashes() {
    if !ready(&["llvm-mc"]) {
        return;
    }
    let t = TestDir::new();
    asm(&t, "m", ".globl _start\n_start: ret\n.data\n.long 1\n");
    write(
        &t,
        "m.ld",
        "MEMORY\n{\n\tA-XXXX : ORIGIN = 0x200000, LENGTH = 0x20000\n\tB-YYYY : ORIGIN = 0x400000 , LENGTH = 0x40000\n}\n\
         SECTIONS { .text : { *(.text) } > A-XXXX  .data : { *(.data) } > B-YYYY }\n",
    );
    lld_ok(&t, &["-T", "m.ld", "m.o", "-o", "a.out"]);
    let image = t.path("a.out");
    assert_eq!(section(&image, ".text").expect(".text").addr, 0x200000);
    assert_eq!(section(&image, ".data").expect(".data").addr, 0x400000);
}

/// LLD #100109: `FOO : { EXCLUDE_FILE(2.o) *(*.text*) }` (EXCLUDE_FILE
/// before the file pattern) excluded nothing, so `2.o`'s `.text` went to
/// FOO instead of the following BAR as with GNU ld.
#[test]
#[ignore = "Bald shares LLD #100109: a leading EXCLUDE_FILE(...) before the file pattern excludes nothing"]
fn lld_100109_leading_exclude_file_excludes_from_following_pattern() {
    if !ready(&["llvm-mc"]) {
        return;
    }
    let t = TestDir::new();
    asm(&t, "1", ".text\n.globl foo\nfoo: mov $1,%eax\n ret\n");
    asm(&t, "2", ".text\n.globl bar\nbar: mov $3,%eax\n ret\n");
    write(&t, "script.t", "SECTIONS {\n  FOO : { EXCLUDE_FILE(2.o) *(*.text*) }\n  BAR : { *(*.text*) }\n}\n");
    lld_ok(&t, &["-o", "a.out", "1.o", "2.o", "-T", "script.t"]);
    let image = t.path("a.out");
    let foo = section(&image, "FOO").expect("FOO");
    let bar = section(&image, "BAR").expect("BAR receives 2.o's .text");
    let in_section = |name: &str, s: &super::Section| {
        let value = symbol(&image, name, false).expect(name).value;
        (s.addr..s.addr + s.size).contains(&value)
    };
    assert!(in_section("foo", &foo) && in_section("bar", &bar), "FOO={foo:?} BAR={bar:?}");
}

/// LLD #107064: `PROVIDE(sym = SIZEOF(.osec))` at the start of `.osec`
/// evaluated to 0 (the size so far); GNU ld defers it and gives the final
/// size, as for the same assignment at the end or outside the section.
#[test]
#[ignore = "Bald shares LLD #107064: SIZEOF(.osec) inside .osec before its inputs evaluates to 0, not the final size"]
fn lld_107064_sizeof_inside_its_section_is_the_final_size() {
    if !ready(&["llvm-mc"]) {
        return;
    }
    let t = TestDir::new();
    asm(
        &t,
        "input",
        ".section \".isec\", \"ax\", @progbits\n.global _start\n.align 2\n.type _start, @function\n_start:\n\
         .quad osec_size_outside_front\n.quad osec_size_inside_front\n.quad osec_size_inside_back\n\
         .quad osec_size_outside_back\n.size _start, .-_start\n",
    );
    write(
        &t,
        "linker.ld",
        "SECTIONS {\n  PROVIDE(osec_size_outside_front = SIZEOF(.osec));\n  .osec 0 : {\n\
         \x20   PROVIDE(osec_size_inside_front = SIZEOF(.osec));\n    *(.isec*)\n\
         \x20   PROVIDE(osec_size_inside_back = SIZEOF(.osec));\n  }\n\
         \x20 PROVIDE(osec_size_outside_back = SIZEOF(.osec));\n}\n",
    );
    lld_ok(&t, &["-T", "linker.ld", "input.o", "-o", "a.out"]);
    let image = t.path("a.out");
    for name in ["osec_size_outside_front", "osec_size_inside_front", "osec_size_inside_back", "osec_size_outside_back"]
    {
        assert_eq!(symbol(&image, name, false).expect(name).value, 0x20, "{name}");
    }
}

/// LLD #108482: an output section holding nothing but `. = . + 100;` was
/// written as 100 bytes of PROGBITS; GNU ld makes it NOBITS.
#[test]
#[ignore = "Bald shares LLD #108482: a section with only a dot move is PROGBITS with file data, not NOBITS"]
fn lld_108482_dot_only_output_section_is_nobits() {
    if !ready(&["llvm-mc"]) {
        return;
    }
    let t = TestDir::new();
    asm(&t, "1", ".text\n.globl foo\nfoo: xor %eax,%eax\n ret\n");
    write(&t, "script.t", "SECTIONS {\n  .empty : {\n    . = . + 100;\n  }\n}\n");
    lld_ok(&t, &["1.o", "-T", "script.t", "-o", "a.out"]);
    let empty = section(&t.path("a.out"), ".empty").expect(".empty");
    assert_eq!((empty.kind.as_str(), empty.size), ("NOBITS", 100), "{empty:?}");
}

/// LLD #115953: `.orphans : { INPUT_SECTION_FLAGS(SHF_ALLOC) *(*) }` failed
/// with "section type mismatch for .rela.plt" for synthetic sections that
/// end up empty and are never written; GNU ld links it.
#[test]
fn lld_115953_empty_synthetic_sections_do_not_clash_with_a_wildcard() {
    if !ready(&["llvm-mc"]) {
        return;
    }
    let t = TestDir::new();
    asm(&t, "foo", ".text\nnop\n");
    write(
        &t,
        "foo.ld",
        "SECTIONS {\n  .text : { *(.text) }\n  .orphans : { INPUT_SECTION_FLAGS(SHF_ALLOC) *(*) }\n\
         \x20 ASSERT(SIZEOF(.orphans) == 0, \"no orphans allowed\")\n}\n",
    );
    lld_ok(&t, &["-o", "a.out", "-T", "foo.ld", "foo.o"]);
    assert_eq!(section(&t.path("a.out"), ".text").expect(".text").size, 1);
}

/// LLD #119584: input specs `lib.a:(*.text)` (any member of lib.a) and
/// `:app.o(*.text)` (app.o not in an archive) matched nothing, so all
/// `.text` fell to the catch-all `all` section.
#[test]
fn lld_119584_archive_and_non_archive_file_selectors_match() {
    if !ready(&["llvm-mc", "llvm-ar"]) {
        return;
    }
    let t = TestDir::new();
    asm(&t, "app", ".text\n.global _start\n.type _start, %function\n.global foo\n_start: call foo\n");
    asm(&t, "lib", ".text\n.global foo\n.type foo, %function\nfoo: nop\n");
    tool_ok(&t, "llvm-ar", &["rcs", "lib.a", "lib.o"]);
    write(
        &t,
        "app.ld",
        "SECTIONS {\n  lib : { lib.a:(*.text) }\n  app : { :app.o(*.text) }\n  all : { *(.text) }\n}\n",
    );
    lld_ok(&t, &["app.o", "lib.a", "--script=app.ld", "-o", "a.out"]);
    let image = t.path("a.out");
    assert_eq!(section(&image, "lib").map(|s| s.size), Some(1), "lib.a's .text");
    assert_eq!(section(&image, "app").map(|s| s.size), Some(5), "app.o's .text");
    assert!(section(&image, "all").is_none_or(|s| s.size == 0), "all should match nothing");
}
