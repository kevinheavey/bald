//! Batch b13: GNU ld PRs 12761-13201.

use super::*;

const B13_BAD_MANGLED: &str = "_ZSt10_ConstructI10CellBorderIS0_EEvPT_DpOT0_";

/// Can `gcc -m32` link a C program through Bald?
fn b13_i386_ok(t: &TestDir) -> bool {
    let probe = t.path("probe32.c");
    std::fs::write(&probe, "int main (void) { return 0; }\n").unwrap();
    let ok = link_with(driver(t, "gcc"), &["-m32"], &[&probe], &t.path("probe32")).status.success();
    if !ok {
        eprintln!("skipping: no i386 C library");
    }
    ok
}

/// Link `inputs` with `compiler` (through Bald) and `args`, asserting success.
fn b13_driver_link(t: &TestDir, compiler: &str, args: &[&str], inputs: &[&Path], name: &str) -> PathBuf {
    let out = t.path(name);
    assert_success(&link_with(driver(t, compiler), args, inputs, &out));
    out
}

/// The raw 8-byte `Name` fields of a PE image's section headers.
fn b13_pe_section_names(image: &Path) -> Vec<Vec<u8>> {
    let data = std::fs::read(image).unwrap();
    let u16_at = |at: usize| u16::from_le_bytes([data[at], data[at + 1]]) as usize;
    let pe = u32::from_le_bytes(data[0x3c..0x40].try_into().unwrap()) as usize;
    assert_eq!(&data[pe..pe + 4], b"PE\0\0");
    let count = u16_at(pe + 6);
    let first = pe + 24 + u16_at(pe + 20);
    (0..count).map(|i| data[first + 40 * i..first + 40 * i + 8].to_vec()).collect()
}

/// PR ld/12761: `.gnu.warning.SYMBOL` sections produced the warning when
/// linking an executable but were silently ignored when building a shared
/// library.
/// Checks the warning text is reported for both `-shared` and an executable.
#[test]
fn pr_12761_gnu_warning_section_reported_for_shared_library() {
    if !elf_x86_64_host() || !have(&["gcc"]) {
        return;
    }
    let t = TestDir::new();
    let foo = cc(&t, "gcc", &["-O2", "-fPIC"], "foo.c", "extern void bar (void);\nvoid foo (void) { bar (); }\n");
    let bar = cc(
        &t,
        "gcc",
        &["-O2", "-fPIC"],
        "bar.c",
        "void bar (void) {}\nstatic const char __warn_bar[]\n\
         __attribute__((used, section(\".gnu.warning.bar\"))) = \"Bad bar\";\n",
    );
    for (name, args) in [("x2.so", &["-shared"][..]), ("x1", &["-e", "foo"][..])] {
        let out = ld(args, &[&foo, &bar], &t.path(name));
        let stderr = assert_success(&out);
        assert!(stderr.contains("Bad bar"), "{name}: {stderr}");
    }
}

/// PR ld/12772: with `--gc-sections`, the dynamic relocation and symbol for
/// `getcwd`, referenced only from a discarded hidden function, stayed in the
/// shared library.
/// Checks a garbage-collected reference leaves no `getcwd` dynamic symbol or
/// relocation.
#[test]
fn pr_12772_gc_sections_drops_dynamic_reloc_of_discarded_code() {
    if !elf_x86_64_host() || !have(&["gcc"]) {
        return;
    }
    let t = TestDir::new();
    let object = cc(
        &t,
        "gcc",
        &["-O2", "-fpic", "-fvisibility=hidden", "-fdata-sections", "-ffunction-sections"],
        "test.c",
        "#include <string.h>\n#include <unistd.h>\n\
         __attribute__((visibility(\"default\"))) int func(char *ptr) {\n\
           static const char g_const[] = { 1, 1, 0 };\n  memcpy(ptr, g_const, 3);\n  return 0;\n}\n\
         char *func2(char *ptr) {\n  static char buf[4096];\n\
           if (!getcwd(buf, sizeof(buf))) buf[0] = 0;\n  memcpy(ptr, \"test_string\", 12);\n  return buf;\n}\n",
    );
    assert!(nm(&[], &object).contains("getcwd"), "the input must reference getcwd");
    let lib = b13_driver_link(&t, "gcc", &["-shared", "-Wl,--gc-sections"], &[&object], "test.so");
    let dynamic = readelf_stdout(&["-rW", "--dyn-syms"], &lib);
    assert!(!dynamic.contains("getcwd"), "{dynamic}");
    assert!(!dynamic.contains("R_X86_64_NONE"), "{dynamic}");
    assert!(dynamic.contains(" func"), "{dynamic}");
}

/// PR ld/12778: ARM `--gc-sections -pie -z relro` crashed in the GC sweep
/// hook while removing dynamic relocations of discarded sections.
/// Checks such a PIE links and runs under qemu.
#[test]
fn pr_12778_arm_gc_sections_pie_relro() {
    if !have(&["arm-linux-gnueabihf-gcc", "qemu-arm-static"]) {
        return;
    }
    let t = TestDir::new();
    let object = cc(
        &t,
        "arm-linux-gnueabihf-gcc",
        &["-O2", "-fPIE", "-ffunction-sections", "-fdata-sections"],
        "a.c",
        "#include <stdio.h>\nint g1 = 1, g2 = 2;\nint *unused_ptr = &g2;\nint *used_ptr = &g1;\n\
         int unused_fn(void) { return *unused_ptr + puts(\"x\"); }\n\
         int main(void) { printf(\"%d\\n\", *used_ptr); return 0; }\n",
    );
    let exe =
        b13_driver_link(&t, "arm-linux-gnueabihf-gcc", &["-pie", "-Wl,--gc-sections,-z,relro"], &[&object], "a.out");
    let ran = qemu_run("qemu-arm-static", "/usr/arm-linux-gnueabihf", &exe);
    assert!(ran.status.success(), "{ran:?}");
    assert_eq!(String::from_utf8_lossy(&ran.stdout), "1\n");
}

/// PR ld/12809: `R_X86_64_TPOFF64` (local-exec TLS with the large code
/// model) was not resolved in executables, so the program crashed.
/// Checks `movabs $v@tpoff` reaches the right TLS variables in a non-PIE, a
/// PIE and a static executable.
#[test]
fn pr_12809_tpoff64_in_executable() {
    if !elf_x86_64_host() || !have(&["gcc"]) {
        return;
    }
    let t = TestDir::new();
    let object = cc(
        &t,
        "gcc",
        &[],
        "tp.s",
        "\t.text\n\t.globl main\n\t.type main,@function\nmain:\n\
         \tmovabsq $v2@tpoff, %rax\n\tmovl %fs:(%rax), %eax\n\
         \tmovabsq $v1@tpoff, %rdx\n\taddl %fs:(%rdx), %eax\n\tret\n\
         \t.section .tdata,\"awT\",@progbits\n\t.align 4\nv1:\t.long 40\nv2:\t.long 2\n\
         \t.section .note.GNU-stack,\"\",@progbits\n",
    );
    assert!(objdump(&["-r"], &object).contains("R_X86_64_TPOFF64"));
    let mut flags = vec!["-no-pie", "-pie"];
    if glibc_static_available() {
        flags.push("-static");
    }
    for flag in flags {
        let exe = b13_driver_link(&t, "gcc", &[flag], &[&object], "tp");
        assert_eq!(run(&exe).status.code(), Some(42), "{flag}");
    }
}

/// PR ld/12842: a BFD format-matching regression broke the checks that
/// refuse mixing i386 and x86-64 objects in one link.
/// Checks both mixes are rejected with an ordinary diagnostic.
#[test]
fn pr_12842_mixed_i386_and_x86_64_inputs_rejected() {
    if !elf_x86_64_host() || !have(&["as"]) {
        return;
    }
    let t = TestDir::new();
    let o64 = gas(&t, "as", &["--64"], "s64.s", ".globl _start\n_start: ret\n");
    let o32 = gas(&t, "as", &["--32"], "s32.s", ".globl foo\nfoo: ret\n");
    for (emulation, first, second) in [("elf_x86_64", &o64, &o32), ("elf_i386", &o32, &o64)] {
        let out = ld(&["-m", emulation], &[first.as_path(), second.as_path()], &t.path("mixed"));
        rejected(&out);
    }
}

/// PR ld/12882: i386 local-dynamic TLS (`@tlsldm`/`@dtpoff`) in a PIE was
/// relaxed with the wrong offsets, so the program read the wrong values.
/// Checks a local-dynamic program runs correctly as a PIE and non-PIE.
#[test]
fn pr_12882_i386_local_dynamic_tls_in_pie() {
    if !elf_x86_64_host() || !have(&["gcc"]) {
        return;
    }
    let t = TestDir::new();
    if !b13_i386_ok(&t) {
        return;
    }
    let object = cc(
        &t,
        "gcc",
        &["-m32", "-O2", "-fpic"],
        "ld.c",
        "extern void abort (void);\n\
         __thread int tls_ld __attribute__((tls_model(\"local-dynamic\"))) = 1;\n\
         __thread int tls_ld2 __attribute__((tls_model(\"local-dynamic\"))) = 2;\n\
         int __attribute__((noinline)) get_ld (void) { return tls_ld + tls_ld2; }\n\
         int main (void) { if (get_ld () != 3) abort (); return 0; }\n",
    );
    assert!(objdump(&["-r"], &object).contains("R_386_TLS_LDO_32"));
    for flag in ["-pie", "-no-pie"] {
        let exe = b13_driver_link(&t, "gcc", &["-m32", flag], &[&object], "ld32");
        assert_eq!(run(&exe).status.code(), Some(0), "{flag}");
    }
}

/// PR ld/12887: an `.eh_frame` input wrongly flagged `SHF_MERGE|SHF_STRINGS`
/// (as in a broken crtendS.o) made ld free an invalid pointer.
/// Checks such an object links into an executable and a shared library.
#[test]
fn pr_12887_eh_frame_with_merge_flags() {
    if !elf_x86_64_host() || !have(&["as"]) {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "as",
        &[],
        "eh.s",
        ".text\n.globl _start\n_start: ret\n.section .eh_frame,\"aMS\",@progbits,4\n.long 0\n",
    );
    assert!(readelf_stdout(&["-SW"], &object).contains("AMS"));
    assert_success(&ld(&[], &[&object], &t.path("eh")));
    assert_success(&ld(&["-shared", "--eh-frame-hdr"], &[&object], &t.path("eh.so")));
}

/// PR ld/12920: with LTO, an initial-exec TLS variable's IR symbol was taken
/// as a non-TLS definition, and the LTO output's `.tdata` definition was then
/// refused ("TLS definition ... mismatches non-TLS definition").
/// Checks an LTO program defining and using such a variable links and runs.
#[test]
fn pr_12920_lto_tls_definition_matches_ir_symbol() {
    if !elf_x86_64_host() || !have(&["gcc"]) {
        return;
    }
    let t = TestDir::new();
    let def = cc(
        &t,
        "gcc",
        &["-O2", "-flto"],
        "def.c",
        "__thread int tls_ie __attribute__((tls_model(\"initial-exec\"))) = 4;\n\
         int get_ie (void) { return tls_ie; }\nint *get_iep (void) { return &tls_ie; }\n",
    );
    let main = cc(
        &t,
        "gcc",
        &["-O2", "-flto"],
        "main.c",
        "extern __thread int tls_ie __attribute__((tls_model(\"initial-exec\")));\n\
         int get_ie (void);\nint *get_iep (void);\n\
         int main (void) { return get_ie () == 4 && *get_iep () == 4 && tls_ie == 4 ? 0 : 1; }\n",
    );
    let exe = b13_driver_link(&t, "gcc", &["-O2", "-flto"], &[&main, &def], "ie");
    assert_eq!(run(&exe).status.code(), Some(0));
}

const B13_PR12942_H: &str = "extern void link_error ();\n\
    inline int test (void)\n{\n  int exp = -1;\n\
    if ((exp < 2 ? 2U : (unsigned int) exp) != 2)\n    link_error ();\n  return 0;\n}\n\
    typedef int (*test_t) (void);\n";

/// PR ld/12942: the LTO plugin resolved a COMDAT (inline function) defined
/// by both an IR object and a non-IR object inconsistently, so its address
/// differed between them (or `link_error` was left undefined).
/// Checks GNU ld's pr12942 tests: one address for `test` when the second
/// definition is a plain `-O0` object or an LTO object.
#[test]
fn pr_12942_lto_comdat_resolution() {
    if !elf_x86_64_host() || !have(&["g++"]) {
        return;
    }
    let t = TestDir::new();
    write(&t, "pr12942a.h", B13_PR12942_H);
    let a = cc(
        &t,
        "g++",
        &["-flto", "-O2"],
        "pr12942a.cc",
        "#include <stdio.h>\n#include \"pr12942a.h\"\ntest_t b(void);\n\
         int main(void)\n{\n  if (test != b ())\n    __builtin_abort ();\n  printf (\"OK\\n\");\n  return 0;\n}\n",
    );
    let b_source = "#include \"pr12942a.h\"\ntest_t b(void)\n{\n  return test;\n}\n";
    let b = cc(&t, "g++", &["-O0"], "pr12942b.cc", b_source);
    let c = cc(&t, "g++", &["-flto", "-O2"], "pr12942c.cc", b_source);
    for (name, other) in [("pr12942a", &b), ("pr12942c", &c)] {
        let exe = b13_driver_link(&t, "g++", &["-O2", "-flto"], &[&a, other], name);
        let ran = run(&exe);
        assert!(ran.status.success(), "{name}: {ran:?}");
        assert_eq!(String::from_utf8_lossy(&ran.stdout), "OK\n", "{name}");
    }
}

/// PR ld/12965: a Thumb-2 `b.w` (`R_ARM_THM_JUMP24`) to a PLT entry out of
/// branch range went through a long-branch stub but was then reported as an
/// "unresolvable R_ARM_THM_JUMP24 relocation against symbol `memcpy@@GLIBC_2.4'".
/// Checks a Thumb tail call to `memcpy` placed more than 16 MiB from the PLT
/// links and runs, as a non-PIE and a PIE.
#[test]
fn pr_12965_arm_thumb_jump24_to_far_plt() {
    if !have(&["arm-linux-gnueabihf-gcc", "arm-linux-gnueabihf-as", "qemu-arm-static"]) {
        return;
    }
    let t = TestDir::new();
    let pad = gas(
        &t,
        "arm-linux-gnueabihf-as",
        &[],
        "pad.s",
        ".text\n.space 0x1100000\n.section .note.GNU-stack,\"\",%progbits\n",
    );
    let object = cc(
        &t,
        "arm-linux-gnueabihf-gcc",
        &["-O2", "-mthumb", "-fno-builtin-memcpy"],
        "th.c",
        "#include <string.h>\n#include <stdio.h>\n\
         __attribute__((noinline)) void *copy(void *d, const void *s, size_t n) { return memcpy(d, s, n); }\n\
         int main(void) { char b[16]; copy(b, \"hello thumb\", 12); puts(b); return 0; }\n",
    );
    assert!(readelf_stdout(&["-rW"], &object).contains("R_ARM_THM_JUMP24"));
    for flag in ["-no-pie", "-pie"] {
        let exe = b13_driver_link(&t, "arm-linux-gnueabihf-gcc", &[flag], &[&pad, &object], "th");
        let ran = qemu_run("qemu-arm-static", "/usr/arm-linux-gnueabihf", &exe);
        assert!(ran.status.success(), "{flag}: {ran:?}");
        assert_eq!(String::from_utf8_lossy(&ran.stdout), "hello thumb\n", "{flag}");
    }
}

/// Assembly defining `count` exported functions (`f0`, `f1`, ...).
fn b13_many_functions(count: usize) -> String {
    let mut source = String::from(".text\n.globl DllMainCRTStartup\nDllMainCRTStartup: ret\n");
    for i in 0..count {
        source.push_str(&format!(".globl f{i}\nf{i}: ret\n"));
    }
    source
}

/// PR ld/12969: a DLL exporting more than 65535 symbols was written with
/// bogus export entries, since PE ordinals are 16-bit.
/// Checks 65536 exports are refused with a diagnostic while 65535 link.
#[test]
fn pr_12969_pe_dll_more_than_65535_exports_rejected() {
    if !have(&["x86_64-w64-mingw32-as"]) {
        return;
    }
    let t = TestDir::new();
    let args = ["-m", "i386pep", "--shared", "--export-all-symbols"];
    let too_many = gas(&t, "x86_64-w64-mingw32-as", &[], "many.s", &b13_many_functions(65536));
    rejected(&ld(&args, &[&too_many], &t.path("many.dll")));
    let most = gas(&t, "x86_64-w64-mingw32-as", &[], "most.s", &b13_many_functions(65535));
    assert_success(&ld(&args, &[&most], &t.path("most.dll")));
}

/// PR ld/12982: linking through the LTO plugin marked `PT_GNU_STACK`
/// executable, as the plugin's IR inputs carry no `.note.GNU-stack`.
/// Checks an `-flto` program gets a non-executable stack.
#[test]
fn pr_12982_lto_stack_not_executable() {
    if !elf_x86_64_host() || !have(&["gcc"]) {
        return;
    }
    let t = TestDir::new();
    let object = cc(&t, "gcc", &["-O2", "-flto"], "pr12982.c", "int\nmain (void)\n{\n  return 0;\n}\n");
    let exe = b13_driver_link(&t, "gcc", &["-O2", "-flto"], &[&object], "pr12982");
    let headers = readelf_stdout(&["-lW"], &exe);
    let stack = headers.lines().find(|l| l.contains("GNU_STACK")).unwrap_or_else(|| panic!("{headers}"));
    assert!(!stack.contains("RWE"), "{stack}");
}

/// PR ld/13049: ARM and PowerPC ld took input sections whose names end in
/// `.stub` (`-fdata-sections` output for a variable `stub`, ...) for their own
/// stub sections, leaving `R_*_NONE` dynamic relocations and unrelocated
/// pointers.
/// Checks PIEs with such variables print the right strings under qemu and
/// carry no `NONE` relocations.
#[test]
fn pr_13049_stub_named_data_sections_relocated() {
    let source = "#include <stdio.h>\n\
        const char *stub_foo[] = { \"a\" };\nconst char *stub[] = { \"b\" };\nconst char *x_stub[] = { \"c\" };\n\
        int main(void) { printf(\"%s%s%s\\n\", stub_foo[0], stub[0], x_stub[0]); return 0; }\n";
    for (triple, qemu) in [("arm-linux-gnueabihf", "qemu-arm-static"), ("powerpc-linux-gnu", "qemu-ppc-static")] {
        let compiler = format!("{triple}-gcc");
        if !have(&[compiler.as_str(), qemu]) {
            continue;
        }
        let t = TestDir::new();
        let object = cc(&t, &compiler, &["-fPIE", "-fdata-sections"], "sfm.c", source);
        assert!(readelf_stdout(&["-SW"], &object).contains(".stub "), "{triple}");
        let exe = b13_driver_link(&t, &compiler, &["-pie"], &[&object], "sfm");
        let ran = qemu_run(qemu, &format!("/usr/{triple}"), &exe);
        assert!(ran.status.success(), "{triple}: {ran:?}");
        assert_eq!(String::from_utf8_lossy(&ran.stdout), "abc\n", "{triple}");
        let relocs = readelf_stdout(&["-rW"], &exe);
        assert!(!relocs.contains("_NONE"), "{triple}: {relocs}");
    }
}

/// PR ld/13066: GCC's C++ LTO tests (g++.dg/torture/pr40389.C) failed with
/// the BFD linker's plugin support.
/// Checks GNU ld's pr13066 program links with `-flto` and prints OK.
#[test]
fn pr_13066_lto_cxx_program_runs() {
    if !elf_x86_64_host() || !have(&["g++"]) {
        return;
    }
    let t = TestDir::new();
    let source = t.path("pr13066.cc");
    std::fs::write(
        &source,
        "#include <stdio.h>\n\
         template <typename V> struct S\n{\n  V *f, *l;\n\
           __attribute__ ((noinline)) S (void) { f = 0, l = 0; }\n\
           void foo (V *x)\n  {\n    if (x->p != 0)\n      x->p->n = x->n;\n    else\n      f = x->n;\n\
             if (x->n != 0)\n      x->n->p = x->p;\n    else\n      l = x->p;\n  }\n\
           __attribute__ ((noinline)) void bar (V *x)\n  {\n    x->n = 0;\n    x->p = l;\n\
             if (l != 0)\n      l->n = x;\n    else\n      f = x;\n    l = x;\n  }\n};\n\
         struct H;\nstruct A\n{\n  S <H> k;\n};\n\
         struct H\n{\n  A *a;\n  H *p, *n;\n\
           __attribute__ ((noinline)) H (void) { p = 0, n = 0, a = 0; }\n\
           __attribute__ ((noinline)) H (A *b) : a (b)\n  {\n    p = 0;\n    n = 0;\n\
             if (a != 0)\n      a->k.bar (this);\n  }\n\
           __attribute__ ((noinline)) H (const H &h) : a (h.a)\n  {\n    p = 0;\n    n = 0;\n\
             if (a != 0)\n      a->k.bar (this);\n  }\n\
           ~H (void) { if (a != 0) a->k.foo (this); }\n\
           H &operator= (const H &o)\n  {\n    if (a != 0 || &o == this)\n      __builtin_abort ();\n\
             a = o.a;\n    if (a != 0)\n      a->k.bar (this);\n    return *this;\n  }\n};\n\
         __attribute__ ((noinline))\nH baz (void)\n{\n  return H (new A);\n}\n\
         H g;\nint\nmain (void)\n{\n  g = baz ();\n  if (g.a->k.f != &g)\n    __builtin_abort ();\n\
           printf (\"OK\\n\");\n  return 0;\n}\n",
    )
    .unwrap();
    let exe = b13_driver_link(&t, "g++", &["-O2", "-flto"], &[&source], "pr13066");
    let ran = run(&exe);
    assert!(ran.status.success(), "{ran:?}");
    assert_eq!(String::from_utf8_lossy(&ran.stdout), "OK\n");
}

/// PR ld/13130: ld wrote PE images whose section table used long
/// (string-table) section names, which the PE specification forbids for
/// executables.
/// Checks a long non-debug section name is truncated to 8 bytes in an EXE
/// and a DLL, with no `/offset` names.
#[test]
fn pr_13130_pe_image_section_names_truncated() {
    if !have(&["x86_64-w64-mingw32-as"]) {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "x86_64-w64-mingw32-as",
        &[],
        "pel.s",
        ".text\n.globl mainCRTStartup\nmainCRTStartup: ret\n.globl DllMainCRTStartup\nDllMainCRTStartup: ret\n\
         .section .longname_data,\"dw\"\n.long 1\n",
    );
    for (name, args) in [("pel.exe", &["-m", "i386pep"][..]), ("pel.dll", &["-m", "i386pep", "--shared"][..])] {
        let image = t.path(name);
        assert_success(&ld(args, &[&object], &image));
        let names = b13_pe_section_names(&image);
        assert!(names.iter().any(|n| n == b".longnam"), "{name}: {names:?}");
        assert!(!names.iter().any(|n| n.starts_with(b"/")), "{name}: {names:?}");
    }
}

/// PR ld/13141: with `--no-copy-dt-needed-entries`, a symbol found only in a
/// library's DT_NEEDED dependency (libm's `sin`) gave a confusing error
/// ending in "libm.so.6: could not read symbols: Invalid operation".
/// Checks the link fails with a diagnostic naming the referencing object
/// and `sin`, and no "Invalid operation".
#[test]
fn pr_13141_symbol_only_in_indirect_library_clear_error() {
    if !elf_x86_64_host() || !have(&["gcc"]) {
        return;
    }
    let t = TestDir::new();
    let b = cc(&t, "gcc", &["-fPIC"], "b.c", "int bfun (void) { return 1; }\n");
    b13_driver_link(&t, "gcc", &["-shared", "-Wl,--no-as-needed", "-lm"], &[&b], "libb.so");
    let main = cc(
        &t,
        "gcc",
        &["-O0", "-fno-builtin"],
        "mm.c",
        "double sin (double);\ndouble x = 1;\nint bfun (void);\n\
         int main (void) { return (int) sin (x) + bfun (); }\n",
    );
    let args = ["-L.", "-lb", "-Wl,--no-copy-dt-needed-entries"];
    let out = link_with(driver(&t, "gcc"), &args, &[&main], &t.path("mm"));
    let stderr = String::from_utf8_lossy(&out.stderr).into_owned();
    assert!(!out.status.success(), "{stderr}");
    assert!(!stderr.contains("panicked"), "{stderr}");
    assert!(stderr.contains("mm.o") && stderr.contains("sin"), "{stderr}");
    assert!(!stderr.contains("Invalid operation"), "{stderr}");
}

/// PR ld/13178: a shared library calling its own IFUNC `f` only through the
/// PLT got both a `JUMP_SLOT` and a needless `GLOB_DAT` relocation for it.
/// Checks the only dynamic relocation against `f` is its `JUMP_SLOT`, and a
/// program calling through the library gets the right result.
#[test]
fn pr_13178_ifunc_called_only_via_plt_has_no_got_reloc() {
    if !elf_x86_64_host() || !have(&["gcc"]) {
        return;
    }
    let t = TestDir::new();
    let object = cc(
        &t,
        "gcc",
        &["-O0", "-fpic"],
        "u.c",
        "extern int f (int);\nstatic int r (int a) { return a; }\n\
         void *fi (void) __asm__ (\"f\");\nvoid *fi (void) { return r; }\n\
         asm (\".type f, %gnu_indirect_function\");\n\
         int g (int a) { return f(a) + 42; }\nint h (int a) { return g (a) + 1; }\n",
    );
    let lib = t.path("libu.so");
    assert_success(&ld(&["-shared", "-soname", "libu.so"], &[&object], &lib));
    let relocs = readelf_stdout(&["-rW"], &lib);
    let against_f: Vec<&str> = relocs.lines().filter(|l| l.trim_end().ends_with(" f + 0")).collect();
    assert_eq!(against_f.len(), 1, "{relocs}");
    assert!(against_f[0].contains("R_X86_64_JUMP_SLOT"), "{relocs}");
    let main = cc(&t, "gcc", &[], "m.c", "int h (int);\nint main (void) { return h (1) == 44 ? 0 : 1; }\n");
    let exe = b13_driver_link(&t, "gcc", &[], &[&main, &lib], "m");
    assert_eq!(run_with_library_path(&exe, t.dir.path()).status.code(), Some(0));
}

/// PR ld/13183: an LTO IR member of a thin archive was not handed to the
/// plugin correctly, so `foo` from the archive stayed a separate,
/// non-inlined definition.
/// Checks GNU ld's pr13183 test: with a thin archive the program links,
/// runs, and `foo` is inlined away.
#[test]
fn pr_13183_lto_member_of_thin_archive() {
    if !elf_x86_64_host() || !have(&["gcc", "ar"]) {
        return;
    }
    let t = TestDir::new();
    let a = cc(&t, "gcc", &["-flto", "-O2", "-ffat-lto-objects"], "pr13183a.c", "int foo(void)\n{\n  return 0;\n}\n");
    let b = cc(
        &t,
        "gcc",
        &["-flto", "-O2", "-finline"],
        "pr13183b.c",
        "extern int foo(void);\nint main(void)\n{\n  return foo();\n}\n",
    );
    let archive = t.path("libpr13183.a");
    checked(Command::new("ar").arg("rcT").arg(&archive).arg(&a));
    let exe = b13_driver_link(&t, "gcc", &["-O2", "-flto"], &[&b, &archive], "pr13183");
    assert_eq!(run(&exe).status.code(), Some(0));
    let symbols = nm(&[], &exe);
    assert!(!symbols.lines().any(|l| l.ends_with(" foo")), "{symbols}");
}

/// PR ld/13201: with `--as-needed`, libm was dropped before the LTO output
/// was added, so `-flto` programs using libm failed with an undefined
/// reference (gold worked).
/// Checks GNU ld's pr13201 test: an LTO program calling `sin` links with
/// `--as-needed -lm`, keeps libm as DT_NEEDED and prints OK.
#[test]
fn pr_13201_lto_as_needed_keeps_libm() {
    if !elf_x86_64_host() || !have(&["gcc"]) {
        return;
    }
    let t = TestDir::new();
    let object = cc(
        &t,
        "gcc",
        &["-flto", "-O2"],
        "pr13201.c",
        "#include <math.h>\n#include <stdio.h>\n#include <stdlib.h>\n\
         int\nmain(int argc, char **argv)\n{\n  double x;\n  if (argc > 1)\n    x = atof (argv[1]);\n\
           else\n    x = 3;\n  x = sin (x);\n  if (x > 0)\n    printf(\"OK\\n\");\n  return 0;\n}\n",
    );
    let exe = t.path("pr13201");
    let out = driver(&t, "gcc")
        .args(["-O2", "-flto", "-Wl,--as-needed"])
        .arg(&object)
        .arg("-lm")
        .arg("-o")
        .arg(&exe)
        .output()
        .unwrap();
    assert_success(&out);
    assert!(readelf_stdout(&["-d"], &exe).contains("libm.so"));
    let ran = run(&exe);
    assert!(ran.status.success(), "{ran:?}");
    assert_eq!(String::from_utf8_lossy(&ran.stdout), "OK\n");
}

/// PR ld/13059: the PE linker could not write its output to `/dev/null`
/// ("final close failed: File truncated") as it re-read the image to
/// compute the checksum.
/// Checks an EXE and a DLL link to `/dev/null`, which stays a device.
#[test]
fn pr_13059_pe_output_to_dev_null() {
    if !have(&["x86_64-w64-mingw32-as"]) {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "x86_64-w64-mingw32-as",
        &[],
        "pe.s",
        ".text\n.globl mainCRTStartup\nmainCRTStartup: ret\n.globl DllMainCRTStartup\nDllMainCRTStartup: ret\n",
    );
    // Write through a symlink to /dev/null, so a regression replaces the
    // link rather than the machine's /dev/null.
    let null = t.path("null");
    std::os::unix::fs::symlink("/dev/null", &null).unwrap();
    for args in [&["-m", "i386pep"][..], &["-m", "i386pep", "--shared"][..]] {
        assert_success(&ld(args, &[&object], &null));
        assert!(std::fs::symlink_metadata(&null).unwrap().file_type().is_symlink(), "{args:?}");
        let kind = std::fs::metadata(&null).unwrap().file_type();
        assert!(std::os::unix::fs::FileTypeExt::is_char_device(&kind), "{args:?}");
    }
}

/// PR ld/13030: an invalid mangled name (`..._DpOT0_`, naming a missing
/// template argument) crashed the demangler, killing the libreoffice link,
/// which used `extern "C++"` version script patterns.
/// Checks an undefined reference to that name is an ordinary error, and that
/// an `extern "C++"` version script still exports the valid C++ symbol.
#[test]
fn pr_13030_invalid_mangled_name_does_not_crash() {
    if !elf_x86_64_host() || !have(&["as"]) {
        return;
    }
    let t = TestDir::new();
    let caller = gas(&t, "as", &[], "caller.s", &format!(".text\n.globl _start\n_start: call {B13_BAD_MANGLED}\n"));
    let stderr = rejected(&ld(&["--demangle"], &[&caller], &t.path("caller")));
    assert!(stderr.contains("undefined reference") && stderr.contains("CellBorder"), "{stderr}");
    let defs = gas(
        &t,
        "as",
        &[],
        "defs.s",
        &format!(
            ".text\n.globl {B13_BAD_MANGLED}\n{B13_BAD_MANGLED}: ret\n\
             .globl _ZN10CellBorder1fEv\n_ZN10CellBorder1fEv: ret\n"
        ),
    );
    write(&t, "v.ver", "V1 { global: extern \"C++\" { CellBorder::*; std::*; }; local: *; };\n");
    let lib = t.path("lib.so");
    let out = ld(&["-shared", "--version-script", t.path("v.ver").to_str().unwrap()], &[&defs], &lib);
    assert_success(&out);
    let dynsyms = readelf_stdout(&["--dyn-syms", "-W"], &lib);
    assert!(dynsyms.contains("_ZN10CellBorder1fEv@@V1"), "{dynsyms}");
}
