//! x86-64 and i386 links: TLS, version scripts, odd relocations, ICF,
//! `--emit-relocs` with a script, linker-defined symbols and incremental
//! relinks.

use super::*;

/// Gold PR 20324: gold rejected `R_X86_64_TPOFF64` ("unexpected reloc 18")
/// although GCC emits it for the large code model and GNU ld accepts it.
/// A `movabs $sym@tpoff` must link and address the right TLS variable.
#[test]
fn pr_20324_tpoff64_links_and_runs() {
    let Some(f) = Fixture::native(&["gcc"]) else { return };
    f.asm(
        "addr",
        ".text\n.globl addr\n.type addr,@function\naddr:\n\
         movabs $cmp@tpoff, %rax\n  addq %fs:0, %rax\n  ret\n",
    );
    f.cc(
        "gcc",
        "main.c",
        "#include <stdio.h>\n__thread int cmp = 5;\nint *addr(void);\n\
         int main(void) { *addr() = 42; printf(\"%d %d\\n\", cmp, addr() == &cmp); return 0; }\n",
        &[],
    );
    assert!(f.readelf(&["-r"], "addr.o").contains("R_X86_64_TPOFF64"));
    for (exe, mode) in [("exe", "-no-pie"), ("pie", "-pie")] {
        f.driver_link_ok("gcc", &[mode, "-o", exe, "main.o", "addr.o"]);
        assert_eq!(stdout(&f.exec(exe)), "42 1\n", "{mode}");
    }
}

/// Gold PR 20507: a version script `{ local: *; };` hid every symbol except
/// `malloc` and `calloc`, which gold still exported. Neither may appear in
/// the executable's dynamic symbol table.
#[test]
fn pr_20507_version_script_hides_malloc() {
    let Some(f) = Fixture::native(&["g++"]) else { return };
    f.cc(
        "g++",
        "test.cc",
        "#include <stddef.h>\n\
         static char buf[1 << 16];\nstatic size_t used;\n\
         extern \"C\" void* malloc(size_t size) { void *p = buf + used; used += (size + 15) & ~15; return p; }\n\
         extern \"C\" void* calloc(size_t n, size_t size) { return malloc(n * size); }\n\
         extern \"C\" void* foobar(size_t) { return 0; }\n\
         int main() { return 0; }\n",
        &[],
    );
    f.write("test.lst", "{ local: *; };\n");
    f.driver_link_ok("g++", &["-o", "out", "test.o", "-Wl,--version-script=test.lst"]);
    let defined: Vec<String> =
        dynsyms(&f, "out").into_iter().filter(|(_, _, ndx)| ndx != "UND").map(|(name, _, _)| name).collect();
    assert!(defined.is_empty(), "version script left exports: {defined:?}");
    assert!(f.exec("out").status.success());
}

/// Gold PR 20512: objcopy can turn a relocation against an absolute zero
/// symbol into one against symbol #0, which is well defined (S = 0); gold
/// then hit `local_sym_index_ != 0` writing the GOT entry. A shared library
/// with `R_X86_64_GOTPCREL` against symbol 0 must link and the instruction
/// must address a GOT slot.
#[test]
fn pr_20512_gotpcrel_against_symbol_zero() {
    let Some(f) = Fixture::new(&["as"]) else { return };
    f.asm(
        "bug",
        ".text\n.globl A\n.type A,@function\nA:\n  xorl %eax, %eax\n\
         .reloc .+3, R_X86_64_GOTPCREL, -5\n  cmpq $1, 0(%rip)\n  seta %al\n  ret\n",
    );
    let relocs = f.readelf(&["-r"], "bug.o");
    assert!(relocs.contains("0000000000000009 R_X86_64_GOTPCREL"), "{relocs}");
    f.gold_ok(&["-shared", "-o", "libbug.so", "bug.o"]);
    let (text, _, _) = f.section("libbug.so", ".text").expect(".text");
    let code = f.section_bytes("libbug.so", ".text");
    let at = code.windows(3).position(|w| w == [0x48, 0x83, 0x3d]).expect("cmpq in .text");
    let end = text + at as u64 + 8;
    let slot = end.wrapping_add_signed(i64::from(le32(&code, at + 3) as i32));
    let (got, _, size) = f.section("libbug.so", ".got").expect(".got");
    assert!((got..got + size).contains(&slot), "GOTPCREL addresses {slot:#x}, outside .got at {got:#x}+{size:#x}");
}

/// Gold PR 20522: with `-pie --emit-relocs` and a script placing
/// `*(.rela*)` in `.rela.dyn` (as the Linux kernel's does), gold merged the
/// copied input relocations into the dynamic relocation section and hit an
/// internal error. The emitted `.rela.text`/`.rela.data` must stay separate
/// non-alloc sections and `.rela.dyn` must hold only dynamic relocations.
#[test]
fn pr_20522_emit_relocs_with_rela_glob_in_script() {
    let Some(f) = Fixture::new(&["as"]) else { return };
    f.asm(
        "er",
        ".text\n.globl _start\n_start:\n  leaq msg(%rip), %rax\n  ret\n\
         .data\n.globl ptr\nptr: .quad msg\nmsg: .asciz \"hi\"\n",
    );
    f.write(
        "er.t",
        "SECTIONS\n{\n  . = SIZEOF_HEADERS;\n  .text : { *(.text) }\n  .dynsym : { *(.dynsym) }\n\
         .dynstr : { *(.dynstr) }\n  .hash : { *(.hash) }\n  .gnu.hash : { *(.gnu.hash) }\n\
         .rela.dyn : { __rela_dyn_start = .; *(.rela*) }\n  . = ALIGN(0x1000);\n\
         .dynamic : { *(.dynamic) }\n  .data : { *(.data) }\n}\n",
    );
    f.gold_ok(&["-pie", "--emit-relocs", "-T", "er.t", "-o", "er", "er.o"]);
    let sections = f.readelf(&["-S"], "er");
    for name in [".rela.text", ".rela.data"] {
        let line = sections.lines().find(|line| line.contains(&format!("] {name} "))).unwrap_or_else(|| {
            panic!("--emit-relocs lost {name}:\n{sections}");
        });
        let flags = line.split_once(']').unwrap().1.split_whitespace().nth(6).unwrap();
        assert!(!flags.contains('A'), "{name} became allocated: {line}");
    }
    let relocs = f.readelf(&["-r"], "er");
    let dynamic = relocs.split("Relocation section").find(|part| part.contains("'.rela.dyn'")).expect(".rela.dyn");
    let entries: Vec<&str> = dynamic.lines().filter(|line| line.contains("R_X86_64_")).collect();
    assert_eq!(entries.len(), 1, "{dynamic}");
    assert!(entries[0].contains("R_X86_64_RELATIVE"), "{dynamic}");
}

/// Gold PR 20642: with `--icf`, gold took the addend of a GOTOFF reference
/// to a local symbol in a merge section (`.L.str@GOTOFF-0x142`, an index
/// bias) as an offset into the section and hit an internal error. The link
/// must succeed, keep the two functions (they use different strings) apart
/// and apply the bias to the right string.
#[test]
fn pr_20642_icf_gotoff_bias_into_merge_section() {
    let Some(f) = Fixture::new(&["as"]) else { return };
    let mut src = String::new();
    for i in 1..=2 {
        src += &format!(
            ".section .text.decode{i},\"ax\",@progbits\n.globl decode{i}\n.type decode{i},@function\n\
             decode{i}:\n  call 1f\n1: popl %ebx\n  addl $_GLOBAL_OFFSET_TABLE_+(.-1b), %ebx\n\
             movzwl .Lstr{i}@GOTOFF-0x142(%ebx,%eax,2), %eax\n  ret\n.size decode{i}, .-decode{i}\n"
        );
    }
    src += ".section .rodata.str2.2,\"aMS\",@progbits,2\n\
            .type .Lstr1,@object\n.Lstr1: .short 0x104, 0x2d8, 0x141, 0\n.size .Lstr1, 8\n\
            .type .Lstr2,@object\n.Lstr2: .short 0x105, 0x2db, 0x142, 0\n.size .Lstr2, 8\n\
            .text\n.globl _start\n_start:\n  call decode1\n  call decode2\n  ret\n";
    f.gas("as", "icf", &src, &["--32"]);
    for mode in ["--icf=safe", "--icf=all"] {
        f.gold_ok(&["-m", "elf_i386", mode, "-o", "icf", "icf.o"]);
        let one = f.symbol("icf", "decode1").expect("decode1");
        let two = f.symbol("icf", "decode2").expect("decode2");
        assert_ne!(one, two, "{mode} folded functions that read different strings");
        let got = f.symbol("icf", "_GLOBAL_OFFSET_TABLE_").expect("_GLOBAL_OFFSET_TABLE_");
        let (rodata, _, _) = f.section("icf", ".rodata").expect(".rodata");
        let strings = f.section_bytes("icf", ".rodata");
        let find = |pattern: &[u8]| rodata + strings.windows(8).position(|w| w == pattern).expect("string") as u64;
        let str1 = find(&[0x04, 0x01, 0xd8, 0x02, 0x41, 0x01, 0, 0]);
        let str2 = find(&[0x05, 0x01, 0xdb, 0x02, 0x42, 0x01, 0, 0]);
        let (text, _, _) = f.section("icf", ".text").expect(".text");
        let code = f.section_bytes("icf", ".text");
        for (func, string) in [(one, str1), (two, str2)] {
            let start = (func - text) as usize;
            let at = start + code[start..].windows(4).position(|w| w == [0x0f, 0xb7, 0x84, 0x43]).expect("movzwl");
            let disp = i64::from(le32(&code, at + 4) as i32);
            assert_eq!(
                disp,
                string as i64 - 0x142 - got as i64,
                "{mode}: GOTOFF displacement in function at {func:#x}"
            );
        }
    }
}

/// Gold PR 20963: a shared library referencing a linker-defined symbol
/// (`__executable_start`, `__etext`) that the executable should provide got
/// an absolute or missing definition from gold. Linking the executable must
/// define and export `__etext` relative to a section, and the library must
/// see the executable's text end.
#[test]
#[ignore = "Bald follows LLD here (gold PR 20963): does not define __etext for a shared library's reference when linking the executable"]
fn pr_20963_linker_symbol_needed_by_shared_library() {
    let Some(f) = Fixture::native(&["gcc"]) else { return };
    f.cc("gcc", "foo.c", "extern char __etext[];\nchar *get_etext(void) { return __etext; }\n", &["-fPIC"]);
    f.cc(
        "gcc",
        "main.c",
        "#include <stdio.h>\nchar *get_etext(void);\n\
         int main(void) { printf(\"%d\\n\", (char *)&main < get_etext()); return 0; }\n",
        &[],
    );
    f.driver_link_ok("gcc", &["-shared", "-o", "libfoo.so", "foo.o"]);
    f.driver_link_ok("gcc", &["-o", "main", "main.o", "-L.", "-lfoo"]);
    let etext = dynsyms(&f, "main").into_iter().find(|(name, _, _)| name == "__etext").expect("__etext exported");
    assert!(etext.2 != "ABS" && etext.2 != "UND", "__etext: {etext:?}");
    assert_eq!(stdout(&f.exec("main")), "1\n");
}

/// Gold PR 21074: with a Qt-style version script (`Qt_5 { *; };` plus
/// inheriting empty versions), gold emitted `__bss_start@Qt_5`, `_edata`
/// and `_end` twice in `.dynsym`, which GNU ld then reported as multiple
/// definitions. No dynamic symbol may be duplicated, and GNU ld must link
/// against the library.
#[test]
fn pr_21074_no_duplicate_versioned_linker_symbols() {
    let Some(f) = Fixture::native(&["gcc"]) else { return };
    f.cc(
        "gcc",
        "q.c",
        "int qt_version_tag = 1;\nint qt_private_api_tag_x = 2;\nint core(void) { return 3; }\n\
         int buffer[16];\nextern char __bss_start[], _edata[], _end[];\n\
         char *marks[] = { __bss_start, _edata, _end };\n",
        &["-fPIC"],
    );
    f.write(
        "q.ver",
        "Qt_5_PRIVATE_API { qt_private_api_tag*; };\nQt_5 { *; };\nQt_5.0 {} Qt_5;\n\
         Qt_5.1 {} Qt_5.0;\nQt_5.7 { qt_version_tag; } Qt_5.1;\n",
    );
    f.driver_link_ok("gcc", &["-shared", "-Wl,--version-script=q.ver", "-o", "libq.so", "q.o"]);
    let names: Vec<String> = dynsyms(&f, "libq.so").into_iter().map(|(name, _, _)| name).collect();
    for name in &names {
        assert_eq!(names.iter().filter(|other| *other == name).count(), 1, "{name} duplicated in .dynsym: {names:?}");
    }
    f.cc("gcc", "m.c", "extern int core(void);\nint main(void) { return core() - 3; }\n", &[]);
    f.run_ok("gcc", &["-fuse-ld=bfd", "-o", "m", "m.o", "-L.", "-lq"]);
    assert!(f.exec("m").status.success());
}

/// Gold PR 21090: an incremental relink of a PIE whose GOT loads had been
/// relaxed to `lea` hit an internal error in `relocate`. With Bald's own
/// `--incremental`, relinking a PIE built from `-fPIC` objects after one
/// object changes must succeed and run the new code.
#[test]
fn pr_21090_incremental_pie_relink_after_change() {
    let Some(f) = Fixture::native(&["g++"]) else { return };
    let one = |body: &str| format!("extern bool (*f12())();\nbool t12() {{ return {body}; }}\n");
    f.cc("g++", "2.cc", "extern bool t12();\nbool (*f12())() { return &t12; }\n", &["-fPIC", "-O0"]);
    f.cc("g++", "main.cc", "extern bool t12();\nint main() { return t12() ? 0 : 7; }\n", &["-fPIC", "-O0"]);
    let link = ["-pie", "-Wl,--incremental", "-Wl,-z,norelro", "-o", "prog", "2.o", "main.o", "1.o"];
    f.cc("g++", "1.cc", &one("&t12 == f12()"), &["-fPIC", "-O0"]);
    f.driver_link_ok("g++", &link);
    assert_eq!(f.exec("prog").status.code(), Some(0));
    f.cc("g++", "1.cc", &one("&t12 != f12() && f12() != nullptr"), &["-fPIC", "-O0"]);
    f.driver_link_ok("g++", &link);
    assert_eq!(f.exec("prog").status.code(), Some(7), "relinked program still runs the old t12");
}

/// Gold PR 21215: an unversioned definition given a version by the version
/// script, plus `name@V1` and `name@@V2` definitions of the same name in
/// another object, crashed gold in `Symbol::override_version` in some input
/// orders. Every order must end cleanly, and a successful link must bind
/// the explicit `disjunct@GLIBCXX_3.4` to its own definition.
#[test]
fn pr_21215_conflicting_versions_do_not_crash() {
    let Some(f) = Fixture::native(&["gcc"]) else { return };
    f.cc("gcc", "a.c", "int disjunct(void) { return 1; }\n", &["-fPIC"]);
    f.asm(
        "c",
        ".text\n.globl disjunct_old\n.type disjunct_old,@function\ndisjunct_old: movl $2, %eax; ret\n\
         .globl disjunct_new\n.type disjunct_new,@function\ndisjunct_new: movl $3, %eax; ret\n\
         .symver disjunct_old, disjunct@GLIBCXX_3.4\n.symver disjunct_new, disjunct@@GLIBCXX_3.4.5\n\
         .section .note.GNU-stack,\"\",@progbits\n",
    );
    f.archive("liba.a", &[&f.path("a.o")]);
    f.write("v.ver", "GLIBCXX_3.4 { global: disjunct; };\nGLIBCXX_3.4.5 { global: disjunct_new; } GLIBCXX_3.4;\n");
    for inputs in [["a.o", "c.o"], ["c.o", "a.o"], ["c.o", "liba.a"]] {
        let out = f.gold(&["-shared", "--version-script=v.ver", "-o", "l.so", inputs[0], inputs[1]]);
        no_crash(&out, &format!("{inputs:?}"));
        if !out.status.success() {
            continue;
        }
        let syms = dynsyms(&f, "l.so");
        let value = |name: &str| syms.iter().find(|(n, _, _)| n == name).map(|(_, v, _)| *v);
        let old = f.symbol("l.so", "disjunct_old").expect("disjunct_old");
        assert_eq!(value("disjunct@GLIBCXX_3.4"), Some(old), "{inputs:?}: {syms:?}");
    }
}
