//! Linker scripts: INCLUDE inside SECTIONS, SORT_NONE,
//! SORT_BY_INIT_PRIORITY and compressed debug input under a script.

use super::*;

/// Gold PR 18048: an `INCLUDE` inside a SECTIONS block (or an output
/// section) was parsed as a top-level script, giving a syntax error and
/// an internal error in place_orphan. Included text must be parsed in the
/// context where the INCLUDE appears.
#[test]
fn pr_18048_include_inside_sections_block() {
    let Some(f) = Fixture::native(&["as"]) else { return };
    f.asm("a", ".text\n.globl _start\n_start: ret\n.data\n.globl d\nd: .quad 1\n.bss\n.globl buf\nbuf: .zero 16\n");
    f.write("test.ld", "SECTIONS\n{\n .text : { *(.text) }\n INCLUDE \"test-inc.ld\"\n}\n");
    f.write("test-inc.ld", ".data : {\n INCLUDE \"data-cmds.ld\"\n}\n.bss . : {\n . = ALIGN(8);\n *(.bss)\n}\n");
    f.write("data-cmds.ld", "data_start = .;\n*(.data)\n");
    f.gold_ok(&["-T", "test.ld", "-o", "out", "a.o"]);
    let (bss, _, _) = f.section("out", ".bss").expect(".bss");
    assert_eq!(f.symbol("out", "buf"), Some(bss.next_multiple_of(8)));
    let (data, _, _) = f.section("out", ".data").expect(".data");
    assert_eq!(f.symbol("out", "data_start"), Some(data));
    assert_eq!(f.symbol("out", "d"), Some(data));
}

/// Gold PR 18097: gold's script parser rejected `SORT_NONE(...)` with a
/// syntax error. It must parse and keep the input order.
#[test]
fn pr_18097_sort_none_is_parsed() {
    let Some(f) = Fixture::native(&["as"]) else { return };
    f.asm("foo0", "\t.section .foo.b,\"ax\",@progbits\n.globl foo\n\t.type foo,%function\nfoo:\n\t.byte 0\n");
    f.asm("foo1", "\t.section .foo.a,\"ax\",@progbits\n.globl foo1\n\t.type foo1,%function\nfoo1:\n\t.byte 1\n");
    // The report also has `/DISCARD/ : { *(.*) }`, which Bald rejects for
    // `.shstrtab` (gold PR 10887's test); discard the named sections only.
    f.write("pr14156.t", "SECTIONS {\n  .foo : { *(SORT_NONE(.foo.*)) }\n  /DISCARD/ : { *(.text .data .bss) }\n}\n");
    f.gold_ok(&["-T", "pr14156.t", "-o", "foo.so", "foo0.o", "foo1.o"]);
    assert_eq!(f.section_bytes("foo.so", ".foo"), [0, 1]);
}

/// Gold PR 18098: gold did not support `SORT_BY_INIT_PRIORITY`. It must
/// parse and order `.init_array.N` by N and `.ctors.N` by 65535 - N.
#[test]
fn pr_18098_sort_by_init_priority() {
    let Some(f) = Fixture::native(&["as"]) else { return };
    f.asm(
        "sp",
        "\t.section .init_array.00200,\"aw\",@init_array\n\t.byte 2\n\
         \t.section .init_array.00100,\"aw\",@init_array\n\t.byte 1\n\
         \t.section .ctors.65000,\"aw\",@progbits\n\t.byte 4\n\
         \t.section .init_array,\"aw\",@init_array\n\t.byte 5\n\
         \t.section .init_array.300,\"aw\",@init_array\n\t.byte 3\n\
         \t.text\n\t.globl _start\n_start: ret\n",
    );
    f.write(
        "ip.t",
        "SECTIONS {\n .text : { *(.text) }\n .myinit : {\n  *(SORT_BY_INIT_PRIORITY(.init_array.*) \
         SORT_BY_INIT_PRIORITY(.ctors.*))\n  *(.init_array)\n }\n}\n",
    );
    f.gold_ok(&["-T", "ip.t", "-o", "ip", "sp.o"]);
    assert_eq!(f.section_bytes("ip", ".myinit"), [1, 2, 3, 4, 5]);
}

/// Gold PR 17731: a kernel-style script line `.debug_frame 0 : {
/// *(.debug_frame) }` with `.zdebug_frame` (zlib-gnu compressed) inputs
/// hit an internal error in set_section_addresses: the script did not
/// match compressed sections by their uncompressed name. The frames must
/// land in `.debug_frame`, decompressed and relocated.
#[test]
fn pr_17731_script_matches_zdebug_frame() {
    let Some(f) = Fixture::native(&["as"]) else { return };
    f.gas(
        "as",
        "df",
        "\t.cfi_sections .debug_frame\n\t.text\n\t.globl _start\n_start:\n\t.cfi_startproc\n\
         \tpushq %rbp\n\t.cfi_def_cfa_offset 16\n\tpopq %rbp\n\t.cfi_def_cfa_offset 8\n\tret\n\
         \t.cfi_endproc\n\t.globl g\ng:\n\t.cfi_startproc\n\tret\n\t.cfi_endproc\n",
        &["--64", "--compress-debug-sections=zlib-gnu"],
    );
    assert!(f.readelf(&["-S"], "df.o").contains(".zdebug_frame"));
    f.write("vmlinux.lds", "SECTIONS {\n  .text : { *(.text) }\n  .debug_frame 0 : { *(.debug_frame) }\n}\n");
    let out = f.gold(&["-T", "vmlinux.lds", "-o", "out", "df.o"]);
    no_crash(&out, ".debug_frame script with .zdebug_frame input");
    assert!(out.status.success(), "{}", stderr(&out));
    let frames = f.stdout("readelf", &["--debug-dump=frames", "out"]);
    for name in ["_start", "g"] {
        let addr = f.symbol("out", name).unwrap();
        assert!(frames.contains(&format!("pc={addr:016x}")), "no FDE for {name} at {addr:#x}:\n{frames}");
    }
}
