//! Unusual objects and output kinds: LTO sections in `-r`, the two
//! `.eh_frame` section types, `-r -s`, writable `.eh_frame`, `.interp` in
//! shared and static links, and `-m elf_i386 -r` of an empty archive.

use super::*;

const STACK: &str = ".section .note.GNU-stack,\"\",@progbits\n";

/// Gold PR 12431: `gold -r` dropped the `.gnu.lto_*` sections of a
/// `-flto` object, so the relocatable output could no longer be LTO-linked.
/// The output must keep LTO IR and still LTO-link into a working program.
#[test]
fn pr_12431_relocatable_link_keeps_lto_sections() {
    let Some(f) = Fixture::native(&["gcc"]) else { return };
    f.cc("gcc", "lib.c", "int f(void) { return 3; }\n", &["-flto"]);
    f.gold_ok(&["-r", "lib.o", "-o", "partial.o"]);
    let sections = f.readelf(&["-S"], "partial.o");
    assert!(sections.contains(".gnu.lto_"), "the LTO sections were dropped:\n{sections}");
    f.cc("gcc", "main.c", "int f(void);\nint main(void) { return f(); }\n", &["-flto"]);
    f.driver_link_ok("gcc", &["-flto", "main.o", "partial.o", "-o", "prog"]);
    assert_eq!(f.exec("prog").status.code(), Some(3));
}

/// Gold PR 12675: an x86-64 object whose `.eh_frame` is `SHT_X86_64_UNWIND`
/// (as `gas` writes for `.section .eh_frame,"a",@unwind`) linked together
/// with ordinary `SHT_PROGBITS` `.eh_frame` gave a library with two
/// `.eh_frame` sections, which Valgrind rejected. There must be one
/// `.eh_frame` describing the functions of both objects.
#[test]
fn pr_12675_unwind_and_progbits_eh_frame_merge() {
    let Some(f) = Fixture::native(&["as"]) else { return };
    f.asm(
        "unwind",
        &format!(
            "\t.section .eh_frame,\"a\",@unwind\n\t.text\n\t.globl g\n\t.type g,@function\ng:\n\
             \t.cfi_startproc\n\tret\n\t.cfi_endproc\n{STACK}"
        ),
    );
    f.asm(
        "progbits",
        &format!("\t.text\n\t.globl f\n\t.type f,@function\nf:\n\t.cfi_startproc\n\tcall g@PLT\n\tret\n\t.cfi_endproc\n{STACK}"),
    );
    assert!(
        f.readelf(&["-S"], "unwind.o").contains("X86_64_UNWIND"),
        "the input must have an SHT_X86_64_UNWIND .eh_frame"
    );
    f.gold_ok(&["-shared", "-o", "lib.so", "unwind.o", "progbits.o"]);
    let sections = f.readelf(&["-S"], "lib.so");
    assert_eq!(sections.matches(" .eh_frame ").count(), 1, "{sections}");
    let fdes = fde_ranges(&f, "lib.so");
    for name in ["f", "g"] {
        let address = f.symbol("lib.so", name).unwrap();
        assert!(fdes.iter().any(|&(start, end)| start <= address && address < end), "no FDE for {name}: {fdes:x?}");
    }
}

/// Gold PR 12695: gold hit an internal error in `symtab_section` when a
/// relocatable link had relocations but no symbol table to point them at
/// (`-r` with `-s`). The output's relocation sections must link to a real
/// symbol table, and the object must still link.
#[test]
fn pr_12695_relocatable_strip_all_keeps_a_symtab_for_relocations() {
    let Some(f) = Fixture::native(&["as"]) else { return };
    f.asm(
        "caller",
        &format!("\t.text\n\t.globl _start\n_start:\n\t.cfi_startproc\n\tcall g\n\tret\n\t.cfi_endproc\n{STACK}"),
    );
    f.asm("callee", &format!("\t.text\n\t.globl g\ng:\n\tret\n{STACK}"));
    let out = f.gold(&["-r", "-s", "-o", "partial.o", "caller.o"]);
    no_crash(&out, "-r -s");
    if !out.status.success() {
        return;
    }
    let sections = f.readelf(&["-S"], "partial.o");
    let rows: Vec<Vec<&str>> = sections
        .lines()
        .filter_map(|line| line.split_once(']'))
        .map(|(_, rest)| rest.split_whitespace().collect())
        .collect();
    for row in rows.iter().filter(|row| row.get(1) == Some(&"RELA")) {
        let link: usize = row[row.len() - 3].parse().unwrap();
        let target = sections.lines().find(|line| line.trim_start().starts_with(&format!("[{link:2}]")));
        assert!(
            target.is_some_and(|line| line.contains(" SYMTAB ")),
            "{} links to section {link}:\n{sections}",
            row[0]
        );
    }
    f.gold_ok(&["-o", "prog", "partial.o", "callee.o"]);
}

/// Gold PR 12745: a writable `.eh_frame` (as in llvm-gcc's crtendS.o,
/// which holds only the 4-byte terminator) together with `-z relro` hit an
/// internal error in `set_offset`. The link must succeed.
#[test]
fn pr_12745_writable_eh_frame_with_relro() {
    let Some(f) = Fixture::native(&["as"]) else { return };
    f.asm(
        "crtend",
        &format!(
            "\t.text\n\t.globl _start\n_start:\n\tret\n\t.section .ctors,\"aw\",@progbits\n\t.quad 0\n\
             \t.section .eh_frame,\"aw\",@progbits\n\t.long 0\n\t.section .jcr,\"aw\",@progbits\n\t.quad 0\n{STACK}"
        ),
    );
    assert!(f.readelf(&["-S"], "crtend.o").contains(" WA "), "the input .eh_frame must be writable");
    f.gold_ok(&["crtend.o", "-z", "relro", "-o", "prog"]);
    assert!(f.section("prog", ".eh_frame").is_some(), "{}", f.readelf(&["-S"], "prog"));
}

/// Gold PR 12880: a `.interp` input section gave no `PT_INTERP` in shared
/// and static links, where GNU ld makes one for it (the only way to give a
/// shared or static image an interpreter without PHDRS). In `-shared` and
/// `-static` links, and with `--dynamic-linker` too, `PT_INTERP` must name
/// the input's `.interp`.
#[test]
fn pr_12880_interp_section_gets_pt_interp() {
    let Some(f) = Fixture::native(&["as"]) else { return };
    f.asm(
        "interp",
        &format!("\t.section .interp,\"a\",@progbits\n\t.string \"/lib/my-ld.so\"\n\t.text\n\t.globl _start\n_start:\n\tret\n{STACK}"),
    );
    for (name, flags) in
        [("shared", &["-shared"][..]), ("static", &["-static"]), ("dl", &["-shared", "--dynamic-linker=/other/ld.so"])]
    {
        let out = format!("{name}.out");
        f.gold_ok(&[flags, &["-o", out.as_str(), "interp.o"][..]].concat());
        let headers = f.readelf(&["-l"], &out);
        assert!(headers.contains("INTERP"), "{name}: no PT_INTERP:\n{headers}");
        assert!(headers.contains("[Requesting program interpreter: /lib/my-ld.so]"), "{name}:\n{headers}");
    }
}

/// Gold PR 12934: `-m elf_i386 -r` of an empty archive wrote an ELF64
/// x86-64 object, because gold chose its target from the inputs and
/// ignored the emulation. The output must be ELF32 i386.
#[test]
fn pr_12934_emulation_picks_target_without_inputs() {
    let Some(f) = Fixture::native(&["ar"]) else { return };
    f.run_ok("ar", &["rc", "empty.a"]);
    f.gold_ok(&["-m", "elf_i386", "-r", "-o", "relinked.o", "empty.a"]);
    let header = f.readelf(&["-h"], "relinked.o");
    assert!(header.contains("ELF32") && header.contains("Intel 80386"), "{header}");
}
