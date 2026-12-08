//! Direct `ld.gold` links of small hand-written objects: symbol
//! resolution, export lists, garbage collection and output sections.

use super::*;

/// Gold PR 25925: `--export-dynamic-symbol` also acted as `-u`, pulling
/// archive members in. It must only export: `foo` stays in the archive
/// when nothing references it, and is exported when it is defined.
#[test]
fn pr_25925_export_dynamic_symbol_does_not_imply_undefined() {
    let Some(f) = Fixture::native(&["as", "ar"]) else { return };
    f.asm("a", ".globl _start\n_start: ret\n");
    let b = f.asm("b", ".globl foo\n.type foo,@function\nfoo: ret\n");
    f.archive("b.a", &[&b]);
    f.gold_ok(&["-pie", "a.o", "b.a", "--export-dynamic-symbol", "foo", "-o", "out"]);
    assert!(f.symbol("out", "foo").is_none(), "b.a(b.o) was fetched:\n{}", f.readelf(&["-s"], "out"));

    f.gold_ok(&["-pie", "a.o", "b.o", "--export-dynamic-symbol", "foo", "-o", "out2"]);
    let dynsym = f.readelf(&["--dyn-syms"], "out2");
    assert!(dynsym.contains(" foo"), "{dynsym}");
}

/// Gold PR 25948: inside `--start-group`, an undefined symbol of a shared
/// object did not fetch the member of an earlier archive in the group.
/// It must, like GNU ld: `foo` comes from b.a(b.o).
#[test]
fn pr_25948_group_fetches_archive_member_for_shared_object_reference() {
    let Some(f) = Fixture::native(&["as", "ar", "gcc"]) else { return };
    f.asm("a", "");
    let b = f.asm("b", ".globl foo; .type foo,@function; foo: ret\n");
    f.archive("b.a", &[&b]);
    f.asm("c", ".globl bar\nbar: call foo@PLT\n.section .note.GNU-stack,\"\",@progbits\n");
    f.run_ok("gcc", &["-shared", "-nostdlib", "c.o", "-o", "c.so"]);
    let out = f.gold(&["a.o", "--start-group", "b.a", "c.so", "--end-group", "-o", "out"]);
    assert!(out.status.success(), "{}", stderr(&out));
    assert!(f.symbol("out", "foo").is_some(), "{}", f.readelf(&["-s"], "out"));
}

/// Gold PR 25968: `--emit-relocs --gc-sections` hit an internal error in
/// do_layout. The link must succeed, keep the relocations of live
/// sections and drop the collected function.
#[test]
fn pr_25968_emit_relocs_with_gc_sections() {
    let Some(f) = Fixture::native(&["gcc"]) else { return };
    f.cc(
        "gcc",
        "a.c",
        "void foo(void) {}\nvoid unused(void) { foo(); }\nvoid _start(void) { foo(); }\n",
        &["-O0", "-ffunction-sections"],
    );
    f.gold_ok(&["--emit-relocs", "--gc-sections", "a.o", "-o", "out"]);
    let relocs = f.readelf(&["-r"], "out");
    assert!(relocs.contains(".rela.text") && relocs.contains("foo"), "{relocs}");
    assert!(f.symbol("out", "unused").is_none(), "unused function kept");
}

/// Gold PR 27741 (a duplicate of 25968): `--emit-relocs` with `-flto` hit an
/// internal error in emit_relocs_scan. The program must link and run.
#[test]
fn pr_27741_emit_relocs_with_lto() {
    let Some(f) = Fixture::native(&["gcc"]) else { return };
    f.write("test.c", "int main(void) { return 0; }\n");
    f.driver_link_ok("gcc", &["-flto", "-Wl,--emit-relocs", "test.c", "-o", "test"]);
    assert_eq!(f.exec("test").status.code(), Some(0));
}

/// Gold PR 25975: a `--dynamic-list` wildcard (`__asan_*;`) that matched a
/// hidden symbol made gold warn "Cannot export local symbol". A pattern
/// match must quietly leave the hidden symbol local and export the rest.
#[test]
fn pr_25975_dynamic_list_wildcard_skips_hidden_symbol_quietly() {
    let Some(f) = Fixture::native(&["as"]) else { return };
    f.asm(
        "a",
        ".globl _start\n_start: call __asan_extra; call __asan_pub; ret\n\
         .globl __asan_extra\n.hidden __asan_extra\n__asan_extra: ret\n\
         .globl __asan_pub\n__asan_pub: ret\n",
    );
    f.write("dyn.list", "{\n  __asan_*;\n};\n");
    let out = f.gold_ok(&["-pie", "--dynamic-list", "dyn.list", "a.o", "-o", "out"]);
    let text = stderr(&out);
    assert!(!text.contains("__asan_extra"), "{text}");
    let dynsym = f.readelf(&["--dyn-syms"], "out");
    assert!(dynsym.contains("__asan_pub") && !dynsym.contains("__asan_extra"), "{dynsym}");
}

/// Gold PR 27490: `__llvm_prf_names` sections from an ELFOSABI_NONE object,
/// one with SHF_GNU_RETAIN, gave two output sections of that name. GNU ld
/// produces one, holding both inputs.
#[test]
fn pr_27490_retain_flag_does_not_split_output_section() {
    let Some(f) = Fixture::native(&["as"]) else { return };
    f.asm("a", ".section __llvm_prf_names,\"a\",@progbits\n.quad 0\n");
    let b = f.asm("b", ".section __llvm_prf_names,\"aR\",@progbits\n.quad 1\n");
    // As LLVM's assembler did: keep the flag, but leave EI_OSABI at NONE.
    let mut bytes = std::fs::read(&b).unwrap();
    bytes[7] = 0;
    std::fs::write(&b, bytes).unwrap();
    f.gold_ok(&["a.o", "b.o", "-o", "out"]);
    let sections = f.readelf(&["-S"], "out");
    assert_eq!(sections.matches("__llvm_prf_names").count(), 1, "{sections}");
    assert_eq!(f.section("out", "__llvm_prf_names").unwrap().2, 16, "{sections}");
}

/// Gold PR 27615: `-t` printed the input file names on stderr; GNU ld
/// prints them on stdout.
#[test]
fn pr_27615_trace_goes_to_stdout() {
    let Some(f) = Fixture::native(&["as"]) else { return };
    f.asm("trace", ".globl _start\n_start: ret\n");
    let out = f.gold_ok(&["-t", "trace.o", "-o", "out"]);
    assert!(stdout(&out).contains("trace.o"), "stdout: {:?}\nstderr: {}", stdout(&out), stderr(&out));
    assert!(!stderr(&out).contains("trace.o"), "{}", stderr(&out));
}

/// Gold PR 27775: with `--gc-sections`, a (non-alloc) `.note.stapsdt`
/// referencing the comdat `.stapsdt.base` made gold error out about a
/// discarded section. As in GNU ld (ld PR 12851), note sections keep what
/// they reference: `.stapsdt.base` survives and the note holds its address.
#[test]
#[ignore = "Bald follows LLD here (gold PR 27775): --gc-sections drops .stapsdt.base and the note's reference resolves to 0"]
fn pr_27775_gc_sections_keeps_section_referenced_by_note() {
    let Some(f) = Fixture::native(&["as"]) else { return };
    f.asm(
        "foo",
        "\t.section .note.stapsdt,\"?\",\"note\"\n\t.dc.a _.stapsdt.base\n\
         \t.section .stapsdt.base,\"aG\",\"progbits\",.stapsdt.base,comdat\n\
         _.stapsdt.base: .space 1\n\t.size _.stapsdt.base,1\n",
    );
    f.asm("start", "\t.text\n\t.global _start\n_start:\n\t.dc.a 0\n");
    f.gold_ok(&["--gc-sections", "-o", "x", "foo.o", "start.o"]);
    let (base, _, _) = f.section("x", ".stapsdt.base").unwrap_or_else(|| panic!("{}", f.readelf(&["-S"], "x")));
    let note = f.section_bytes("x", ".note.stapsdt");
    assert_eq!(u64::from_le_bytes(note[..8].try_into().unwrap()), base);
}
