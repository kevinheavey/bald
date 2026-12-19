//! Linker scripts: INPUT/GROUP lookup, PROVIDE, PHDRS, /DISCARD/ and
//! scripts used with `-r`.

use super::*;

/// Gold PR 11172: `ld -r -T module-common.lds` (a SECTIONS clause holding
/// only `/DISCARD/`) gave the output sections addresses, and kernel modules
/// then read the wrong string from `.rodata.str1.1` in `.init.text`. A
/// relocatable link must keep every section at address 0 and keep the
/// references into the merged strings pointing at the right strings.
#[test]
fn pr_11172_relocatable_link_with_discard_script_keeps_merged_string_refs() {
    let Some(f) = Fixture::native(&["gcc", "as"]) else { return };
    bald_test_support_host_tools::skip_unless!(f.have_m32());
    // i386 REL, as in the report: the addends live in the section contents.
    f.asm32(
        "mod",
        r#"
	.section .rodata.str1.1,"aMS",@progbits,1
.LCa:	.string "text-string"
.LCb:	.string "init-string"
	.section .init.text,"ax",@progbits
	.globl init_str
init_str:
	movl $.LCb, %eax
	ret
	.text
	.globl text_str
text_str:
	movl $.LCa+5, %eax
	ret
	.section .discard,"a"
	.byte 1
"#,
    );
    f.write("module-common.lds", "SECTIONS {\n\t/DISCARD/ : { *(.discard) }\n}\n");
    f.gold_ok(&["-m", "elf_i386", "-r", "-T", "module-common.lds", "mod.o", "-o", "mod.ko"]);
    for name in [".text", ".rodata.str1.1", ".init.text"] {
        let (addr, _, _) = f.section("mod.ko", name).unwrap_or_else(|| panic!("{name} missing"));
        assert_eq!(addr, 0, "{name} got an address in a relocatable link");
    }
    assert!(f.section("mod.ko", ".discard").is_none(), "/DISCARD/ kept .discard");
    f.write(
        "main.c",
        "#include <stdio.h>\nconst char *init_str(void);\nconst char *text_str(void);\n\
         int main(void) { printf(\"%s|%s\\n\", text_str(), init_str()); return 0; }\n",
    );
    f.run_ok("gcc", &["-m32", "-no-pie", "main.c", "mod.ko", "-o", "main"]);
    let out = f.exec("main");
    assert_eq!(stdout(&out), "string|init-string\n");
}

/// Gold PR 11182: a script `dist/ld.script` containing
/// `INPUT(dist/source1.o dist/source2.o)` failed with "cannot find", because
/// gold only looked next to the script. GNU ld finds relative INPUT names
/// in the current directory.
#[test]
fn pr_11182_script_input_paths_resolve_from_current_directory() {
    let Some(f) = Fixture::native(&["as"]) else { return };
    f.gas("as", "dist/source1", ".globl _start\n_start: call f\n", &[]);
    f.gas("as", "dist/source2", ".globl f\nf: ret\n", &[]);
    f.write("dist/ld.script", "INPUT(dist/source1.o dist/source2.o)\n");
    f.gold_ok(&["dist/ld.script", "-o", "out"]);
    assert!(f.symbol("out", "f").is_some_and(|value| value != 0), "f not linked from dist/source2.o");
}

/// Gold PR 11315: `INPUT(-lfile)` in a script was a syntax error. It must
/// search for `libfile.a` like `-lfile` on the command line.
#[test]
fn pr_11315_script_input_accepts_dash_l() {
    let Some(f) = Fixture::native(&["as", "ar"]) else { return };
    f.asm("a", ".globl _start\n_start: call f\n");
    let b = f.asm("b", ".globl f\nf: ret\n");
    f.archive("libfile.a", &[&b]);
    f.write("s.ld", "INPUT(a.o -lfile)\n");
    f.gold_ok(&["-L.", "s.ld", "-o", "out"]);
    assert!(f.symbol("out", "f").is_some(), "f not pulled from -lfile");
}

/// Gold PR 11855: `PROVIDE (foo = ...)` was not defined when `foo` was only
/// referenced from the script itself (`LONG (foo)`), giving "undefined
/// symbol 'foo' referenced in expression". GNU ld defines it.
#[test]
fn pr_11855_provide_symbol_referenced_only_by_script() {
    let Some(f) = Fixture::native(&["as"]) else { return };
    f.asm("empty", "");
    f.write("provide.ld", "SECTIONS\n{\n\tPROVIDE (foo = 0x1234);\n\n\t.bar :\n\t{\n\tLONG (foo);\n\t}\n}\n");
    f.gold_ok(&["-T", "provide.ld", "empty.o", "-o", "out"]);
    assert_eq!(f.section_bytes("out", ".bar"), [0x34, 0x12, 0, 0]);
    assert_eq!(f.symbol("out", "foo"), Some(0x1234));
}

/// Gold PR 11899: with PHDRS whose `AT` load addresses are in the opposite
/// order to the sections, gold hit an internal error in
/// set_segment_offsets. The link must succeed and each PT_LOAD must carry
/// its `AT` address.
#[test]
fn pr_11899_phdrs_with_descending_load_addresses() {
    let Some(f) = Fixture::native(&["as"]) else { return };
    f.asm("phdr", "\t.text\n\t.word 1\n\n\t.data\n\t.word 2\n");
    f.write(
        "phdrs.ld",
        "PHDRS\n{\n  headers PT_PHDR FILEHDR PHDRS;\n  data    PT_LOAD AT (0xfff50000);\n  \
         text    PT_LOAD AT (0xfff40000);\n}\n\nSECTIONS\n{\n  .data 0 :\n  {\n    *(.data)\n  } : data\n\n  \
         .text :\n  {\n    *(.text)\n  } : text\n}\n",
    );
    // Only gold links this: the headers cannot fit below `.data 0`. ld.lld,
    // whose rules Bald follows under the gold name, cannot allocate them, and
    // GNU ld 2.44 finds the PT_PHDR outside every LOAD.
    let out = f.gold(&["-T", "phdrs.ld", "phdr.o", "-o", "out"]);
    assert!(!out.status.success() && stderr(&out).contains("could not allocate headers"), "{}", stderr(&out));
    let out = f.bfd(&["-T", "phdrs.ld", "phdr.o", "-o", "out"]);
    assert!(!out.status.success() && stderr(&out).contains("PHDR segment not covered by LOAD"), "{}", stderr(&out));
    // Without the headers, the LOADs carry their AT addresses in order.
    f.write(
        "phdrs.ld",
        &std::fs::read_to_string(f.path("phdrs.ld")).unwrap().replace("PT_PHDR FILEHDR PHDRS", "PT_NULL"),
    );
    let out = f.gold(&["-T", "phdrs.ld", "phdr.o", "-o", "out"]);
    assert!(out.status.success(), "link failed:\n{}", stderr(&out));
    let loads = f.segments_of_type("out", "LOAD");
    let (data, _, _) = f.section("out", ".data").unwrap();
    let (text, _, _) = f.section("out", ".text").unwrap();
    let holding =
        |addr: u64| loads.iter().find(|p| p.vaddr <= addr && addr < p.vaddr + p.memsz.max(1)).copied().unwrap();
    assert_eq!(holding(data).paddr, 0xfff5_0000, "{loads:?}");
    assert_eq!(holding(text).paddr, 0xfff4_0000, "{loads:?}");
    assert!(loads.windows(2).all(|w| w[0].vaddr <= w[1].vaddr), "PT_LOADs not sorted by p_vaddr: {loads:?}");
}

/// Gold PR 11985: `SECTIONS { /DISCARD/ : { *(*) } }` on a dynamically
/// linked program made gold dereference the missing `.dynamic`/`.dynstr`
/// output sections and segfault. The linker must not crash (an error or a
/// best-effort output are both acceptable).
#[test]
fn pr_11985_discarding_every_section_does_not_crash() {
    let Some(f) = Fixture::native(&["gcc"]) else { return };
    f.gcc("hello.c", "#include <stdio.h>\nint main(void) { puts(\"hi\"); return 0; }\n", &[]);
    f.write("discard.t", "SECTIONS { /DISCARD/ : { *(*) } }\n");
    let libc = f.stdout("gcc", &["-print-file-name=libc.so.6"]);
    let out = f.gold(&["-T", "discard.t", "hello.o", libc.trim(), "-o", "out"]);
    no_crash(&out, "link discarding every section");
}

/// Gold PR 12220 (first part): with a SECTIONS clause gold neither renamed
/// `.zdebug_*` input sections to `.debug_*` nor sized the output from the
/// uncompressed contents, and hit an internal error in write_sections. The
/// output must hold the same uncompressed `.debug_*` sections as when the
/// inputs are not compressed.
#[test]
fn pr_12220_zdebug_inputs_with_sections_script() {
    let Some(f) = Fixture::native(&["gcc"]) else { return };
    let source = "int value = 3;\nint f(int x)\n{\n  return x + value;\n}\n";
    // One source file, so the two objects differ only in compression.
    f.write("a.c", source);
    f.run_ok("gcc", &["-g", "-O0", "-Wa,--compress-debug-sections=zlib-gnu", "-c", "a.c", "-o", "z.o"]);
    f.run_ok("gcc", &["-g", "-O0", "-c", "a.c", "-o", "p.o"]);
    assert!(f.readelf(&["-S"], "z.o").contains(".zdebug_info"), "gas did not produce .zdebug sections");
    f.write(
        "s.t",
        "SECTIONS\n{\n  . = 0x400000 + SIZEOF_HEADERS;\n  .text : { *(.text) }\n  .data : { *(.data) }\n}\n",
    );
    f.gold_ok(&["-T", "s.t", "-e", "f", "z.o", "-o", "z"]);
    f.gold_ok(&["-T", "s.t", "-e", "f", "p.o", "-o", "p"]);
    assert!(!f.readelf(&["-S"], "z").contains(".zdebug"), "compressed section names leaked into the output");
    for name in [".debug_info", ".debug_abbrev", ".debug_line", ".debug_str"] {
        let compressed = f.section_bytes("z", name);
        assert_eq!(compressed, f.section_bytes("p", name), "{name} differs between zlib-gnu and plain inputs");
    }
}

/// Gold refuses `.data` and `.bss` given one start address with nothing to
/// load them apart ("address of section '.bss' moves backward"): linked,
/// the `.bss` zero fill would wipe `.data` at run time. Only sections
/// loaded from different addresses (overlays) may share a start.
#[test]
fn same_start_data_and_bss_are_refused() {
    let Some(f) = Fixture::native(&["as"]) else { return };
    f.asm("same", ".globl _start\n.text\n_start: ret\n.data\n.long 41\n.bss\n.long 0\n");
    f.write(
        "same.ld",
        "SECTIONS { . = 0x400000 + SIZEOF_HEADERS; .text : { *(.text) }\n\
         .data 0x500000 : { *(.data) } .bss 0x500000 : { *(.bss) } }\n",
    );
    let out = f.gold(&["-T", "same.ld", "same.o", "-o", "out"]);
    assert!(!out.status.success(), "gold accepted overlapping .data and .bss");
    f.write(
        "overlay.ld",
        "SECTIONS { . = 0x400000 + SIZEOF_HEADERS; .text : { *(.text) }\n\
         .data 0x500000 : AT(0x600000) { *(.data) } .bss 0x500000 : AT(0x700000) { *(.bss) } }\n",
    );
    let out = f.gold(&["-T", "overlay.ld", "same.o", "-o", "out"]);
    assert!(out.status.success(), "overlay link failed:\n{}", stderr(&out));
}
