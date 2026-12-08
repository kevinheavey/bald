//! Symbol resolution and symbol tables: version scripts, archives and
//! groups, as-needed libraries, IFUNCs from shared libraries and SPARC
//! register symbols.

use super::*;

/// Gold PR 18548: `__start_SECTION` / `__stop_SECTION` symbols defined by
/// the linker stayed GLOBAL (and exported) although the version script made
/// every symbol local. They must not be exported, and the `.symtab` copies
/// must be LOCAL, as GNU ld makes them.
#[test]
#[ignore = "Bald follows LLD here (gold PR 18548): __start_/__stop_ symbols stay GLOBAL and exported despite `local: *;`"]
fn pr_18548_start_stop_symbols_honour_version_script_local() {
    let Some(f) = Fixture::native(&["gcc"]) else { return };
    f.write(
        "test.c",
        "__attribute__((__section__(\"MY_SECTION\"))) const int my_symbol;\n\
         extern const int __start_MY_SECTION[];\nextern const int __stop_MY_SECTION[];\n\
         int main(int argc, char **argv) { return __stop_MY_SECTION - __start_MY_SECTION; }\n",
    );
    f.write("test.sym", "MY_SYMBOLS { local: *; };\n");
    f.driver_link_ok(
        "gcc",
        &["-fvisibility=hidden", "-Wl,--version-script=test.sym", "-shared", "-fPIC", "-o", "test.so", "test.c"],
    );
    let names = ["__start_MY_SECTION", "__stop_MY_SECTION"];
    let dynsym = f.readelf(&["--dyn-syms"], "test.so");
    assert!(!names.iter().any(|name| dynsym.contains(name)), "exported:\n{dynsym}");
    let symtab = f.readelf(&["-s"], "test.so");
    for line in symtab.lines().filter(|line| names.iter().any(|name| line.ends_with(name))) {
        assert_eq!(line.split_whitespace().nth(4), Some("LOCAL"), "{line}");
    }
}

/// Gold PR 18614: a common symbol with STB_LOCAL binding was never
/// allocated; references resolved to its alignment (or zero). The link must
/// either reject the local common cleanly or give it real space in `.bss`.
#[test]
#[ignore = "Bald follows LLD here (gold PR 18614): a local common symbol gets no storage and resolves to address 0"]
fn pr_18614_local_common_symbol_is_allocated_or_rejected() {
    let Some(f) = Fixture::native(&["as"]) else { return };
    let obj = f.asm(
        "lc",
        "\t.comm local_x,4,4\n\t.text\n\t.globl _start\n_start:\n\tlea local_x(%rip), %rax\n\tret\n\
         \t.data\n\t.quad local_x\n",
    );
    // gas puts `local_x` first among the globals: make it the last local.
    let mut bytes = std::fs::read(&obj).unwrap();
    let symtab = elf64_sections(&bytes).into_iter().find(|s| s.kind == 2).expect("symtab");
    let info = symtab.at + 44;
    let first_global = u32::from_le_bytes(bytes[info..info + 4].try_into().unwrap()) as usize;
    let sym = symtab.offset + first_global * 24;
    assert_eq!(bytes[sym + 4], 0x11, "expected GLOBAL OBJECT local_x");
    bytes[sym + 4] = 0x01;
    bytes[info..info + 4].copy_from_slice(&(first_global as u32 + 1).to_le_bytes());
    std::fs::write(f.path("lcl.o"), bytes).unwrap();
    assert!(f.readelf(&["-s"], "lcl.o").contains("LOCAL  DEFAULT  COM local_x"));

    let out = f.gold(&["lcl.o", "-o", "lc"]);
    if !out.status.success() {
        rejected(&out, "local common");
        return;
    }
    let data = f.section_bytes("lc", ".data");
    let addr = u64::from_le_bytes(data[..8].try_into().unwrap());
    let (bss, _, bss_size) = f.section("lc", ".bss").expect("no .bss for the local common");
    assert!(addr >= bss && addr + 4 <= bss + bss_size, "local_x at {addr:#x}, .bss {bss:#x}+{bss_size:#x}");
}

/// Gold PR 18698: an archive given before any object file (`ld.gold t.a
/// -r`) hit "internal error in target" while deciding which members to
/// load. Such links must not crash, and a member pulled in by `-u` must be
/// linked.
#[test]
fn pr_18698_archive_before_any_object_links() {
    let Some(f) = Fixture::native(&["gcc"]) else { return };
    let obj = f.cc("gcc", "t.c", "int proc(int a) { return a; }\n", &[]);
    f.archive("t.a", &[&obj]);
    no_crash(&f.gold(&["t.a", "-r", "-o", "r.o"]), "archive-only -r link");
    f.gold_ok(&["-u", "proc", "t.a", "-r", "-o", "u.o"]);
    assert!(f.nm(&[], "u.o").contains(" T proc"), "{}", f.nm(&[], "u.o"));
}

/// Gold PR 18745 (resolved invalid): objects between `--start-lib` and
/// `--end-lib` behave as archive members, so `bar.o`'s strong `foo` is not
/// loaded once `foo.o`, pulled in for `main`, already defines a weak `foo`.
#[test]
fn pr_18745_start_lib_members_follow_archive_rules() {
    let Some(f) = Fixture::native(&["gcc"]) else { return };
    f.cc(
        "gcc",
        "foo.c",
        "#include <stdio.h>\n__attribute__((weak)) int foo(void) { puts(\"weak\"); return 0; }\n\
         int main(void) { return foo(); }\n",
        &[],
    );
    f.cc("gcc", "bar.c", "#include <stdio.h>\nint foo(void) { puts(\"strong\"); return 0; }\n", &[]);
    f.driver_link_ok("gcc", &["-Wl,--start-lib", "foo.o", "bar.o", "-Wl,--end-lib", "-o", "t"]);
    let run = f.exec("t");
    assert!(run.status.success(), "{:?}", run.status);
    assert_eq!(stdout(&run), "weak\n");
}

/// Gold PR 18859: a shared library named first under `--as-needed` and
/// again after `--no-as-needed` got no DT_NEEDED entry. The later
/// `--no-as-needed` mention must win, as in GNU ld.
#[test]
fn pr_18859_no_as_needed_mention_adds_needed() {
    let Some(f) = Fixture::native(&["gcc"]) else { return };
    f.cc("gcc", "u.c", "int util_fn(void) { return 1; }\n", &["-fPIC"]);
    f.run_ok("gcc", &["-shared", "u.o", "-o", "libu.so", "-Wl,-soname,libu.so"]);
    f.cc("gcc", "main.c", "int main(void) { return 0; }\n", &[]);
    f.driver_link_ok("gcc", &["main.o", "-L.", "-Wl,--as-needed", "-lu", "-Wl,--no-as-needed", "-lu", "-o", "t"]);
    let dynamic = f.readelf(&["-d"], "t");
    assert!(dynamic.contains("Shared library: [libu.so]"), "{dynamic}");
}

/// Gold PR 18865: `--keep-unique=f` stopped `f` from being folded into
/// another function but not another function from being folded into `f`,
/// so `f` and `g` still shared an address. A kept-unique function must have
/// an address of its own.
#[test]
fn pr_18865_keep_unique_function_is_not_folded_into() {
    let Some(f) = Fixture::native(&["gcc"]) else { return };
    f.cc("gcc", "foo.c", "void f() {}\nvoid g() {}\nint main() { return 0; }\n", &["-O1", "-ffunction-sections"]);
    for keep in ["f", "g"] {
        f.driver_link_ok("gcc", &["-Wl,--icf=all", &format!("-Wl,--keep-unique={keep}"), "foo.o", "-o", "foo"]);
        let (sf, sg) = (f.symbol("foo", "f"), f.symbol("foo", "g"));
        assert!(sf.is_some() && sg.is_some() && sf != sg, "--keep-unique={keep}: f={sf:x?} g={sg:x?}");
    }
}

/// Gold PR 18866: a definition from a whole archive overriding a symbol
/// that a shared library defines in two versions (like `pthread_create` in
/// libpthread) hit "internal error in is_default". The link must succeed
/// and use the regular object's definition.
#[test]
fn pr_18866_object_definition_overrides_versioned_dso_definition() {
    let Some(f) = Fixture::native(&["gcc"]) else { return };
    f.cc(
        "gcc",
        "vs.c",
        "int vf_old(void) { return 1; }\nint vf_new(void) { return 2; }\n\
         __asm__(\".symver vf_old,vf@V1\");\n__asm__(\".symver vf_new,vf@@V2\");\n",
        &["-fPIC"],
    );
    f.write("vs.map", "V1 { global: vf; local: *; };\nV2 { global: vf; } V1;\n");
    f.run_ok("gcc", &["-shared", "vs.o", "-Wl,--version-script=vs.map", "-o", "libvs.so"]);
    let dynsym = f.readelf(&["--dyn-syms"], "libvs.so");
    assert!(dynsym.contains("vf@V1") && dynsym.contains("vf@@V2"), "{dynsym}");
    let def = f.cc("gcc", "def.c", "int vf(void) { return 7; }\n", &[]);
    f.archive("libdef.a", &[&def]);
    f.cc("gcc", "main.c", "int vf(void);\nint main(void) { return vf(); }\n", &[]);
    f.driver_link_ok(
        "gcc",
        &["-Wl,--whole-archive", "libdef.a", "-Wl,--no-whole-archive", "main.o", "-L.", "-lvs", "-o", "t"],
    );
    assert_eq!(f.exec("t").status.code(), Some(7));
}

/// Shared library `libifl.so` whose `ifn` is an IFUNC returning 42.
fn ifunc_library(f: &Fixture) {
    f.cc(
        "gcc",
        "ifl.c",
        "static int impl(void) { return 42; }\nstatic int (*resolve(void))(void) { return impl; }\n\
         int ifn(void) __attribute__((ifunc(\"resolve\")));\n",
        &["-fPIC"],
    );
    f.run_ok("gcc", &["-shared", "ifl.o", "-o", "libifl.so"]);
}

/// Gold PR 18886: a shared library loading the address of an IFUNC defined
/// in another shared library (`jmp *strcmp@GOTPCREL(%rip)`) got a needless
/// PLT entry and JUMP_SLOT relocation. One GLOB_DAT must be the only
/// relocation against it, and it must be an ordinary FUNC in `.dynsym`.
#[test]
fn pr_18886_dso_ifunc_via_got_needs_no_plt() {
    let Some(f) = Fixture::native(&["gcc", "as"]) else { return };
    ifunc_library(&f);
    f.asm("foo", "\t.text\n\t.globl foo\n\t.type foo, @function\nfoo:\n\tjmp *ifn@GOTPCREL(%rip)\n");
    f.gold_ok(&["-shared", "-o", "libfoo.so", "foo.o", "-L.", "-lifl"]);
    let relocs = f.readelf(&["-r"], "libfoo.so");
    let against: Vec<&str> = relocs.lines().filter(|line| line.contains(" ifn")).collect();
    assert_eq!(against.len(), 1, "{relocs}");
    assert!(against[0].contains("R_X86_64_GLOB_DAT"), "{relocs}");
    let dynsym = f.readelf(&["--dyn-syms"], "libfoo.so");
    let line = dynsym.lines().find(|line| line.ends_with(" ifn")).expect("ifn in .dynsym");
    assert!(line.contains(" FUNC ") && line.contains(" UND "), "{line}");
}

/// Gold PR 18930: after the PR 18886 change, a symbol that is an IFUNC in
/// one shared library and a plain function in a later one hit "internal
/// error in sized_write_symbol". The executable must link, keep the symbol
/// a FUNC, bind it to the first library and preserve pointer equality.
#[test]
fn pr_18930_ifunc_in_one_dso_function_in_another() {
    let Some(f) = Fixture::native(&["gcc"]) else { return };
    ifunc_library(&f);
    f.cc("gcc", "ifb.c", "int ifn(void) { return 7; }\n", &["-fPIC"]);
    f.run_ok("gcc", &["-shared", "ifb.o", "-o", "libifb.so"]);
    f.cc(
        "gcc",
        "main.c",
        "int ifn(void);\nint (*p)(void) = ifn;\n\
         int main(void) { return (p == ifn && p() == 42 && ifn() == 42) ? 0 : 1; }\n",
        &["-fno-pie"],
    );
    f.driver_link_ok("gcc", &["-no-pie", "main.o", "-L.", "-lifl", "-lifb", "-o", "t"]);
    for table in [&["-s"][..], &["--dyn-syms"][..]] {
        let syms = f.readelf(table, "t");
        assert!(!syms.contains("IFUNC"), "{syms}");
    }
    let run = f.exec("t");
    assert!(run.status.success(), "{:?} {}", run.status, stderr(&run));
}

/// Gold PR 18989: `--push-state` / `--pop-state` were missing. They must
/// save and restore position-dependent options such as `--as-needed`.
#[test]
fn pr_18989_push_state_pop_state_restore_as_needed() {
    let Some(f) = Fixture::native(&["gcc"]) else { return };
    for lib in ["u", "v"] {
        f.cc("gcc", &format!("{lib}.c"), &format!("int {lib}_fn(void) {{ return 1; }}\n"), &["-fPIC"]);
        f.run_ok("gcc", &["-shared", &format!("{lib}.o"), "-o", &format!("lib{lib}.so")]);
    }
    f.cc("gcc", "main.c", "int main(void) { return 0; }\n", &[]);
    f.driver_link_ok(
        "gcc",
        &["main.o", "-L.", "-Wl,--as-needed,--push-state,--no-as-needed", "-lu", "-Wl,--pop-state", "-lv", "-o", "t"],
    );
    let dynamic = f.readelf(&["-d"], "t");
    assert!(dynamic.contains("[libu.so]"), "{dynamic}");
    assert!(!dynamic.contains("[libv.so]"), "{dynamic}");
}

/// Gold PR 19019: SPARC `STT_REGISTER` symbols (one per application global
/// register, the register number in `st_value`) were merged into a single
/// symbol with value 0, which GNU ld then rejected. A shared library must
/// keep one register symbol per register, values intact, each listed by a
/// DT_SPARC_REGISTER entry.
#[test]
fn pr_19019_sparc_register_symbols_survive_shared_link() {
    let Some(f) = Fixture::new(&["yaml2obj", "readelf"]) else { return };
    for (name, func) in [("a", "f"), ("b", "g")] {
        f.write(
            &format!("{name}.yaml"),
            &format!(
                "--- !ELF\nFileHeader:\n  Class: ELFCLASS64\n  Data: ELFDATA2MSB\n  Type: ET_REL\n  Machine: EM_SPARCV9\n\
                 Sections:\n  - Name: .text\n    Type: SHT_PROGBITS\n    Flags: [ SHF_ALLOC, SHF_EXECINSTR ]\n\
                 \x20   AddressAlign: 4\n    Content: \"8410200181c3e00886102002\"\n\
                 Symbols:\n  - Name: ''\n    Type: 0xd\n    Binding: STB_GLOBAL\n    Value: 2\n\
                 \x20 - Name: ''\n    Type: 0xd\n    Binding: STB_GLOBAL\n    Value: 3\n\
                 \x20 - Name: {func}\n    Type: STT_FUNC\n    Section: .text\n    Binding: STB_GLOBAL\n    Size: 12\n"
            ),
        );
        f.run_ok("yaml2obj", &[format!("{name}.yaml"), "-o".into(), format!("{name}.o")]);
    }
    f.gold_ok(&["-shared", "a.o", "b.o", "-o", "r.so"]);
    let dynsym = f.readelf(&["--dyn-syms"], "r.so");
    let mut values: Vec<&str> = dynsym
        .lines()
        .filter(|line| line.contains("REGISTER"))
        .filter_map(|line| line.split_whitespace().nth(1))
        .collect();
    values.sort_unstable();
    assert_eq!(values, ["0000000000000002", "0000000000000003"], "{dynsym}");
    let dynamic = f.readelf(&["-d"], "r.so");
    assert_eq!(dynamic.matches("SPARC_REGISTER").count(), 2, "{dynamic}");
}

/// Gold PR 19031: `.long f - .` in a data section of a non-PIC executable
/// was treated as a call, so with `f` from a shared library it resolved to
/// the function body while `f@GOTPCREL` gave the canonical PLT address.
/// Both must agree (the program exits with 1 when they do).
#[test]
fn pr_19031_pc32_in_data_preserves_pointer_equality() {
    let Some(f) = Fixture::native(&["as"]) else { return };
    f.asm(
        "test",
        "g:\n\tmovq f@GOTPCREL(%rip), %rax\n\tretq\nh:\n\tleaq zed, %rax\n\tmovslq zed, %rbx\n\taddq %rbx, %rax\n\tretq\n\
         \t.global _start\n_start:\n\tcall g\n\tmovq %rax, %rcx\n\tcall h\n\tcmpq %rax, %rcx\n\tsete %al\n\
         \tmovzbl %al, %edi\n\tmov $60, %rax\n\tsyscall\n.data\nzed:\n\t.long f - .\n",
    );
    f.asm("test2", "\t.type f, @function\n\t.global f\nf:\n\tretq\n");
    f.gold_ok(&["test2.o", "-shared", "-soname", "libtest2.so", "-o", "libtest2.so"]);
    f.gold_ok(&["-dynamic-linker", "/lib64/ld-linux-x86-64.so.2", "test.o", "libtest2.so", "-o", "t"]);
    assert_eq!(f.exec("t").status.code(), Some(1), "f@GOTPCREL and `f - .` disagree");
}

/// Gold PR 19075: inside a group, an archive member was not fetched for a
/// strong undefined `foo` that came after a weak undefined `foo`. GNU ld
/// fetches it on the group rescan.
#[test]
fn pr_19075_group_fetches_member_for_later_strong_undefined() {
    let Some(f) = Fixture::native(&["as"]) else { return };
    f.asm("test1", "\t.weak foo\n\t.quad foo\n\t.global _start\n_start:\n");
    f.asm("test2", "\t.quad foo\n");
    let def = f.asm("test3", "\t.global foo\nfoo:\n");
    f.archive("test3.a", &[&def]);
    f.gold_ok(&["test1.o", "--start-group", "test3.a", "test2.o", "--end-group", "-o", "t"]);
    let symtab = f.readelf(&["-s"], "t");
    let line = symtab.lines().find(|line| line.ends_with(" foo")).expect("foo");
    assert!(!line.contains(" UND "), "{line}");
}
