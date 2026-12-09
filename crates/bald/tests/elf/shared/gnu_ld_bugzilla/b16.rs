//! Batch b16: GNU ld PRs 14915-15762.

use super::*;

/// `<driver> <args...> -o <out>` run inside the test directory.
fn b16_drive(t: &TestDir, compiler: &str, args: &[&str], out: &Path) -> Output {
    driver(t, compiler).args(args).arg("-o").arg(out).output().unwrap()
}

/// PR ld/14915: `--copy-dt-needed-entries` was ignored when building a shared
/// library, so symbols from a needed library's own dependencies did not
/// resolve and were not recorded.
/// Checks `-shared --copy-dt-needed-entries -lt1` resolves `bar` from
/// `libt1.so`'s dependency `libbar.so` and adds it to DT_NEEDED, and that the
/// same link without the option still fails on `bar`.
#[test]
fn pr_14915_copy_dt_needed_entries_applies_to_shared_links() {
    if !elf_x86_64_host() || !have(&["gcc"]) {
        return;
    }
    let t = TestDir::new();
    let bar = cc(&t, "gcc", &["-fPIC"], "bar.c", "void bar (void) {}\n");
    let bla = cc(&t, "gcc", &["-fPIC"], "bla.c", "extern void bar (void);\nvoid f (void) { bar (); }\n");
    let bla2 = cc(
        &t,
        "gcc",
        &["-fPIC"],
        "bla2.c",
        "extern void f (void);\nextern void bar (void);\nvoid g (void) { f (); bar (); }\n",
    );
    let bar = bar.to_str().unwrap();
    let bla = bla.to_str().unwrap();
    let bla2 = bla2.to_str().unwrap();
    assert_success(&b16_drive(&t, "gcc", &["-shared", "-Wl,-z,defs", bar], &t.path("libbar.so")));
    let args = ["-shared", "-Wl,-z,defs", bla, "-L.", "-lbar"];
    assert_success(&b16_drive(&t, "gcc", &args, &t.path("libt1.so")));
    let lib = t.path("libt2.so");
    let args = ["-shared", "-Wl,-z,defs", "-Wl,--copy-dt-needed-entries", "-Wl,-rpath-link,.", bla2, "-L.", "-lt1"];
    assert_success(&b16_drive(&t, "gcc", &args, &lib));
    let dynamic = readelf_ok(&["-dW"], &lib);
    assert!(dynamic.contains("[libt1.so]") && dynamic.contains("[libbar.so]"), "{dynamic}");
    let args = ["-shared", "-Wl,-z,defs", "-Wl,-rpath-link,.", bla2, "-L.", "-lt1"];
    let stderr = rejected(&b16_drive(&t, "gcc", &args, &t.path("libt3.so")));
    assert!(stderr.contains("bar"), "{stderr}");
}

/// PR ld/14940: on s390x a PIE using every TLS model failed to link or got
/// needless text relocations; TLS offsets inside a PIE are link-time
/// constants.
/// Checks a `-fPIC` object with GD/LD/IE/LE accesses links `-pie` without
/// DT_TEXTREL or dynamic TLS relocations and returns the right sum (qemu).
#[test]
fn pr_14940_s390x_pie_resolves_every_tls_model_at_link_time() {
    if !have(&["s390x-linux-gnu-gcc", "qemu-s390x-static"]) {
        return;
    }
    let t = TestDir::new();
    let object = cc(
        &t,
        "s390x-linux-gnu-gcc",
        &["-O2", "-fPIC"],
        "t.c",
        "__thread int a = 1;\n\
         __thread int b __attribute__ ((tls_model (\"local-exec\"))) = 2;\n\
         __thread int c __attribute__ ((tls_model (\"initial-exec\"))) = 4;\n\
         __thread int d __attribute__ ((tls_model (\"local-dynamic\"))) = 8;\n\
         __thread int e __attribute__ ((tls_model (\"global-dynamic\"))) = 16;\n\
         int main (void) { return a + b + c + d + e; }\n",
    );
    let exe = t.path("t");
    assert_success(&link_with(driver(&t, "s390x-linux-gnu-gcc"), &["-pie"], &[&object], &exe));
    let dynamic = readelf_ok(&["-dW"], &exe);
    assert!(!dynamic.contains("TEXTREL") && dynamic.contains("PIE"), "{dynamic}");
    let relocs = readelf_ok(&["-rW"], &exe);
    assert!(!relocs.contains("R_390_TLS_"), "{relocs}");
    let result = qemu_run("qemu-s390x-static", "/usr/s390x-linux-gnu", &exe);
    assert_eq!(result.status.code(), Some(31), "{result:?}");
}

/// PR ld/14968: a shared library's data pointer to a hidden IFUNC alias got
/// no R_X86_64_IRELATIVE, so calling through it crashed.
/// Checks the pointer and a direct call both reach the selected
/// implementation at run time.
#[test]
fn pr_14968_pointer_to_hidden_ifunc_alias_in_dso_is_relocated() {
    if !elf_x86_64_host() || !have(&["gcc"]) {
        return;
    }
    let t = TestDir::new();
    let foo = cc(
        &t,
        "gcc",
        &["-fPIC"],
        "foo.c",
        "static int two (void) { return 2; }\n\
         void * foo_ifunc (void) __asm__ (\"foo1\") __attribute__ ((visibility (\"hidden\")));\n\
         __asm__ (\".type foo, %gnu_indirect_function\");\n\
         __asm__ (\"foo = foo1\");\n\
         __asm__ (\".hidden foo\");\n\
         __asm__ (\".global foo\");\n\
         void * foo_ifunc (void) { return two; }\n\
         extern int foo (void);\n\
         int bar (void) { return foo (); }\n",
    );
    let bar = cc(&t, "gcc", &["-fPIC"], "bar.c", "extern int foo (void);\nint (*foo1_ptr) (void) = foo;\n");
    let lib = t.path("libfoo.so");
    assert_success(&ld(&["-shared", "-z", "nocombreloc"], &[&bar, &foo], &lib));
    let relocs = readelf_ok(&["-rW"], &lib);
    assert!(relocs.contains("R_X86_64_IRELATIVE"), "{relocs}");
    let main = cc(
        &t,
        "gcc",
        &[],
        "main.c",
        "#include <stdio.h>\nextern int (*foo1_ptr) (void);\nextern int bar (void);\n\
         int main (void) { printf (\"%d %d\\n\", foo1_ptr (), bar ()); return 0; }\n",
    );
    let exe = t.path("main");
    assert_success(&link_with(driver(&t, "gcc"), &[], &[&main, &lib], &exe));
    let result = run_with_library_path(&exe, t.dir.path());
    assert_eq!(String::from_utf8_lossy(&result.stdout), "2 2\n", "{result:?}");
}

/// PR ld/15013: an import library for a DLL appearing twice on the command
/// line (two versions of `libpixman-1.dll.a`) crashed the PE linker.
/// Checks an x86-64 PE link given two import libraries for the same DLL,
/// with overlapping exports, imports every referenced function.
#[test]
fn pr_15013_pe_two_import_libraries_for_one_dll() {
    if !have(&["x86_64-w64-mingw32-dlltool", "x86_64-w64-mingw32-as"]) {
        return;
    }
    let t = TestDir::new();
    let mut libs = Vec::new();
    for (name, second) in [("a", "f2"), ("b", "f3")] {
        let def = t.path(&format!("{name}.def"));
        std::fs::write(&def, format!("LIBRARY libpix.dll\nEXPORTS\nf1\n{second}\n")).unwrap();
        let lib = t.path(&format!("lib{name}.dll.a"));
        checked(Command::new("x86_64-w64-mingw32-dlltool").arg("-d").arg(&def).arg("-l").arg(&lib));
        libs.push(lib);
    }
    let main = gas(
        &t,
        "x86_64-w64-mingw32-as",
        &[],
        "m.s",
        ".text\n.globl mainCRTStartup\nmainCRTStartup:\n call f1\n call f2\n call f3\n ret\n",
    );
    let exe = t.path("m.exe");
    assert_success(&ld(&["-m", "i386pep"], &[&main, &libs[0], &libs[1]], &exe));
    let private = objdump(&["-p"], &exe);
    assert!(private.contains("libpix.dll"), "{private}");
    for name in ["f1", "f2", "f3"] {
        assert!(private.lines().any(|l| l.split_whitespace().last() == Some(name)), "{name}: {private}");
    }
}

/// PR ld/15056: `--gc-sections` dropped the implicit `__tls_get_addr`
/// reference of SPARC's R_SPARC_TLS_LDM_CALL/GD_CALL, so the call in a shared
/// library went to garbage.
/// Checks a `--gc-sections` sparc64 library using local- and global-dynamic
/// TLS imports `__tls_get_addr` and works from a program (qemu).
#[test]
fn pr_15056_sparc64_gc_sections_keeps_implicit_tls_get_addr() {
    if !have(&["sparc64-linux-gnu-gcc", "qemu-sparc64-static"]) {
        return;
    }
    let t = TestDir::new();
    let object = cc(
        &t,
        "sparc64-linux-gnu-gcc",
        &["-O2", "-fPIC", "-ffunction-sections"],
        "l.c",
        "static __thread int counter __attribute__ ((tls_model (\"local-dynamic\")));\n\
         __thread int gd_var = 5;\n\
         int bump (void) { return ++counter + gd_var; }\n",
    );
    let lib = t.path("libl.so");
    let out = link_with(driver(&t, "sparc64-linux-gnu-gcc"), &["-shared", "-Wl,--gc-sections"], &[&object], &lib);
    assert_success(&out);
    let dynsyms = readelf_ok(&["--dyn-syms", "-W"], &lib);
    assert!(dynsyms.lines().any(|l| l.contains("UND") && l.contains("__tls_get_addr")), "{dynsyms}");
    let main = cc(
        &t,
        "sparc64-linux-gnu-gcc",
        &["-O2"],
        "m.c",
        "#include <stdio.h>\nint bump (void);\nint main (void) { bump (); printf (\"%d\\n\", bump ()); return 0; }\n",
    );
    let exe = t.path("m");
    assert_success(&link_with(driver(&t, "sparc64-linux-gnu-gcc"), &[], &[&main, &lib], &exe));
    let result = Command::new("qemu-sparc64-static")
        .args(["-L", "/usr/sparc64-linux-gnu", "-E"])
        .arg(format!("LD_LIBRARY_PATH={}", t.dir.path().display()))
        .arg(&exe)
        .output()
        .unwrap();
    assert_eq!(String::from_utf8_lossy(&result.stdout), "7\n", "{result:?}");
}

/// PR ld/15141: `--trace-symbol` reported nothing for symbols of LTO IR
/// objects.
/// Checks an LTO link with `--trace-symbol=foo` reports main.o's reference and
/// foo.o's definition.
#[test]
fn pr_15141_trace_symbol_reports_lto_ir_symbols() {
    if !elf_x86_64_host() || !have(&["gcc"]) {
        return;
    }
    let t = TestDir::new();
    let foo = cc(&t, "gcc", &["-O2", "-flto"], "foo.c", "int foo (void) { return 3; }\n");
    let main = cc(&t, "gcc", &["-O2", "-flto"], "main.c", "int foo (void);\nint main (void) { return foo (); }\n");
    let exe = t.path("m");
    let out = link_with(driver(&t, "gcc"), &["-O2", "-flto", "-Wl,--trace-symbol=foo"], &[&main, &foo], &exe);
    let stderr = assert_success(&out);
    assert!(stderr.lines().any(|l| l.contains("main.o") && l.contains("reference to foo")), "{stderr}");
    assert!(stderr.lines().any(|l| l.contains("foo.o") && l.contains("definition of foo")), "{stderr}");
    assert_eq!(run(&exe).status.code(), Some(3));
}

/// PR ld/15146: a reference from an LTO IR object that the optimized code no
/// longer made still added a DT_NEEDED for (or complained about) a library
/// that was only an indirect dependency.
/// Checks ld-plugin pr15146 (1): no DT_NEEDED for pr15146b.so; and (2): a
/// real reference to `xxx` from IR is still an undefined-symbol error.
#[test]
fn pr_15146_dead_ir_reference_adds_no_indirect_dt_needed() {
    if !elf_x86_64_host() || !have(&["gcc"]) {
        return;
    }
    let t = TestDir::new();
    let a = cc(
        &t,
        "gcc",
        &["-flto", "-O2"],
        "pr15146a.c",
        "extern int xxx;\n\nint\nbar (void)\n{\n  return xxx;\n}\n\nint\nmain ()\n{\n  return 0;\n}\n",
    );
    let b = cc(&t, "gcc", &["-O2", "-fpic"], "pr15146b.c", "int xxx = 3;\n");
    let c = cc(&t, "gcc", &["-O2", "-fpic"], "pr15146c.c", "extern int xxx;\n\nint\nmain ()\n{\n  return xxx;\n}\n");
    let d = cc(&t, "gcc", &["-flto", "-O2"], "pr15146d.c", "extern int xxx;\n\nint\nmain ()\n{\n  return xxx;\n}\n");
    let libb = t.path("pr15146b.so");
    assert_success(&link_with(driver(&t, "gcc"), &["-shared"], &[&b], &libb));
    let libc = t.path("pr15146c.so");
    let out = link_with(driver(&t, "gcc"), &["-shared", "-Wl,--no-as-needed", "./pr15146b.so"], &[&c], &libc);
    assert_success(&out);
    let flags = ["-O2", "-flto", "-Wl,-rpath-link,.", "-Wl,--no-copy-dt-needed-entries", "-Wl,--no-as-needed"];
    let exe = t.path("pr15146a.exe");
    assert_success(&link_with(driver(&t, "gcc"), &flags, &[&a, &libc], &exe));
    let dynamic = readelf_ok(&["-dW"], &exe);
    assert!(dynamic.contains("pr15146c.so") && !dynamic.contains("pr15146b.so"), "{dynamic}");
    let stderr = rejected(&link_with(driver(&t, "gcc"), &flags, &[&d, &libc], &t.path("pr15146-2.exe")));
    assert!(stderr.contains("xxx"), "{stderr}");
}

/// PR ld/15217: a Thumb `bl` to a global ARM routine assembled without
/// `.type %function` (clang's integrated assembler, hand-written assembly)
/// stayed a Thumb BL, so the ARM code ran as Thumb. The object's `$a`
/// mapping symbol says the label is ARM code.
/// Checks the call interworks (BLX or a veneer) and the program returns 42,
/// in each personality.
#[test]
fn pr_15217_thumb_call_to_untyped_arm_label_interworks() {
    if !have(&["arm-linux-gnueabihf-as", "qemu-arm-static"]) {
        return;
    }
    let t = TestDir::new();
    let caller = gas(
        &t,
        "arm-linux-gnueabihf-as",
        &[],
        "caller.s",
        ".syntax unified\n.arch armv7-a\n.thumb\n.text\n.globl _start\n.type _start, %function\n\
         .thumb_func\n_start:\n\tbl armfunc\n\tmovs r7, #1\n\tsvc #0\n",
    );
    let callee = gas(
        &t,
        "arm-linux-gnueabihf-as",
        &[],
        "callee.s",
        ".syntax unified\n.arch armv7-a\n.arm\n.text\n.globl armfunc\narmfunc:\n\tmov r0, #42\n\tbx lr\n",
    );
    let lld = bald_as(t.dir.path(), "ld.lld");
    for (name, linker) in [("gnu", gnu()), ("lld", Command::new(&lld))] {
        let exe = t.path(name);
        assert_success(&link_with(linker, &[], &[&caller, &callee], &exe));
        let ran = Command::new("qemu-arm-static").arg(&exe).output().unwrap();
        assert_eq!(
            ran.status.code(),
            Some(42),
            "{name}: {}",
            tool_stdout("arm-linux-gnueabihf-objdump", &["-d"], &exe)
        );
    }
}

/// PR ld/15222: with `> region AT> other_region`, the LMA of an aligned
/// output section was padded to the VMA's alignment, wasting flash.
/// Checks ld-scripts rgn-at6 (same region: LMA aligned like the VMA) and
/// rgn-at7 (separate LMA region: LMA only follows the script's ALIGN(16)).
#[test]
fn pr_15222_lma_in_other_region_is_not_aligned_like_vma() {
    if !elf_x86_64_host() || !have(&["as"]) {
        return;
    }
    let t = TestDir::new();
    let object = gas(&t, "as", &[], "rgn-at6.s", " .text\n .long 0\n\n .data\n .p2align 8\n .long 0\n");
    let script = |name: &str, lma: &str, memory: &str| {
        write(
            &t,
            name,
            &format!(
                "MEMORY\n{{\n  ram : ORIGIN = 0x10000, LENGTH = 0x10000\n{memory}}}\n\nSECTIONS\n{{\n\
                 \x20 .text : {{*(.text)}} > ram AT> {lma}\n\
                 \x20 .data : ALIGN (16) {{*(.data)}} > ram AT> {lma}\n\
                 \x20 /DISCARD/ : {{*(*)}}\n}}\n"
            ),
        );
        t.path(name)
    };
    let cases = [
        (script("rgn-at6.t", "ram", ""), 0x10000, 0x10100),
        (script("rgn-at7.t", "rom", "  rom : ORIGIN = 0x20000, LENGTH = 0x10000\n"), 0x20000, 0x20010),
    ];
    for (script, text_lma, data_lma) in cases {
        let out = t.path("out");
        let args = ["--no-error-rwx-segments", "-T", script.to_str().unwrap()];
        assert_success(&ld(&args, &[&object], &out));
        let headers = objdump(&["-h", "-w"], &out);
        let lma = |section: &str| {
            let line = headers.lines().find(|l| l.split_whitespace().nth(1) == Some(section)).expect(section);
            let fields: Vec<&str> = line.split_whitespace().collect();
            (u64::from_str_radix(fields[3], 16).unwrap(), u64::from_str_radix(fields[4], 16).unwrap())
        };
        assert_eq!(lma(".text"), (0x10000, text_lma), "{headers}");
        assert_eq!(lma(".data"), (0x10100, data_lma), "{headers}");
    }
}

/// PR ld/15270: symbols referenced only by LTO IR that the optimizer
/// removed still ended up as undefined entries in the dynamic symbol table.
/// Checks a reference from a dead IR function adds no dynamic symbol, and
/// that an LTO `-rdynamic` C++ program using std::fstream imports no
/// construction vtables (`_ZTC*`) and runs.
#[test]
fn pr_15270_lto_dead_references_leave_no_dynamic_symbols() {
    if !elf_x86_64_host() || !have(&["gcc", "g++"]) {
        return;
    }
    let t = TestDir::new();
    let lib_object =
        cc(&t, "gcc", &["-fPIC"], "lib.c", "int used_fn (void) { return 1; }\nint unused_fn (void) { return 2; }\n");
    let lib = t.path("libl.so");
    assert_success(&link_with(driver(&t, "gcc"), &["-shared"], &[&lib_object], &lib));
    let main = cc(
        &t,
        "gcc",
        &["-O2", "-flto"],
        "m.c",
        "int used_fn (void);\nint unused_fn (void);\nint helper (void) { return unused_fn (); }\n\
         int main (void) { return used_fn () - 1; }\n",
    );
    let exe = t.path("m");
    assert_success(&link_with(driver(&t, "gcc"), &["-O2", "-flto"], &[&main, &lib], &exe));
    let dynsyms = readelf_ok(&["--dyn-syms", "-W"], &exe);
    assert!(dynsyms.contains("used_fn") && !dynsyms.contains("unused_fn"), "{dynsyms}");
    assert_eq!(run_with_library_path(&exe, t.dir.path()).status.code(), Some(0));
    let source = t.path("f.cc");
    std::fs::write(&source, "#include <fstream>\nint main () { std::fstream x; }\n").unwrap();
    let exe = t.path("f");
    assert_success(&link_with(driver(&t, "g++"), &["-O2", "-flto", "-rdynamic"], &[&source], &exe));
    let dynsyms = readelf_ok(&["--dyn-syms", "-W"], &exe);
    assert!(!dynsyms.contains("_ZTC"), "{dynsyms}");
    assert!(run(&exe).status.success());
}

/// PR ld/15302: on a Thumb-only CPU (Cortex-M3) a `bl` to a linker-script
/// symbol with the Thumb bit set became `blx`, which faults there.
/// Checks ld-arm thumb-bl-lks-sym / thumb-b-lks-sym: the calls stay `bl` /
/// `b.w` straight to 0x1000.
#[test]
fn pr_15302_thumb_only_branch_to_script_symbol_stays_thumb() {
    if !have(&["arm-linux-gnueabihf-as", "arm-linux-gnueabihf-objdump"]) {
        return;
    }
    let t = TestDir::new();
    write(&t, "branch-lks-sym.ld", "extFunc = 0x1000 + 1;\n");
    let script = t.path("branch-lks-sym.ld");
    let head = "\t.syntax unified\n\t.cpu cortex-m3\n\t.fpu softvfp\n\t.thumb\n\t.text\n\t.align 2\n\
                \t.global main\n\t.thumb\n\t.thumb_func\n\t.type main, %function\nmain:\n";
    for (name, body, expected) in [
        ("bl", "\tpush {r7, lr}\n\tadd r7, sp, #0\n\tbl extFunc\n\tpop {r7, pc}\n", "bl\t1000"),
        ("b", "\tb extFunc\n", "b.w\t1000"),
    ] {
        let object = gas(&t, "arm-linux-gnueabihf-as", &[], &format!("{name}.s"), &format!("{head}{body}"));
        let out = t.path(&format!("{name}.out"));
        let args = ["-m", "armelf_linux_eabi", "-T", script.to_str().unwrap()];
        assert_success(&ld(&args, &[&object], &out));
        let disasm = tool_stdout("arm-linux-gnueabihf-objdump", &["-d"], &out);
        let main = disasm.split("<main>:").nth(1).unwrap().split("\n\n").next().unwrap();
        assert!(main.contains(expected), "{name}: {disasm}");
        assert!(!main.contains("blx"), "{name}: {disasm}");
    }
}

/// PR ld/15323: a weak function defined in an LTO `-r` output (or a non-LTO
/// object) could not be overridden by a strong LTO definition ("defined in
/// discarded section").
/// Checks ld-plugin pr15323: both the plain-object and the `-flto -r` forms
/// link with pr15323b's strong `foobar` and print "OK".
#[test]
fn pr_15323_lto_strong_definition_overrides_weak_one() {
    if !elf_x86_64_host() || !have(&["gcc"]) {
        return;
    }
    let t = TestDir::new();
    let source = "#include <stdio.h>\n\nint x;\nint y;\n\n__attribute__((weak))\nvoid foobar (void) { y++; x++; }\n\n\
                  int main (void)\n{\n  foobar ();\n  if (y == 0)\n    {\n      if (x == -1)\n\tprintf (\"OK\\n\");\n\
                  \x20   }\n  else\n    {\n      if (x == 1)\n\tprintf (\"OK\\n\");\n    }\n  return 0;\n}\n";
    let plain = cc(&t, "gcc", &["-O2"], "pr15323a.c", source);
    let ir = cc(&t, "gcc", &["-O2", "-flto"], "pr15323a-ir.c", source);
    let b = cc(&t, "gcc", &["-O2", "-flto"], "pr15323b.c", "extern int x;\n\nvoid foobar (void) { x--; }\n");
    let partial = t.path("pr15323a-r.o");
    assert_success(&link_with(driver(&t, "gcc"), &["-O2", "-flto", "-r", "-nostdlib"], &[&ir], &partial));
    for (name, first) in [("plain", &plain), ("partial", &partial)] {
        let exe = t.path(name);
        assert_success(&link_with(driver(&t, "gcc"), &["-O2", "-flto"], &[first, &b], &exe));
        assert_eq!(String::from_utf8_lossy(&run(&exe).stdout), "OK\n", "{name}");
    }
}

/// PR ld/15371: a shared library whose global IFUNC was both called through
/// the PLT and stored in a data pointer left the pointer uninitialised.
/// Checks the library gets an R_X86_64_64 against the IFUNC and the pointer
/// and the call both reach the implementation at run time.
#[test]
fn pr_15371_dso_data_pointer_to_called_ifunc_is_relocated() {
    if !elf_x86_64_host() || !have(&["gcc"]) {
        return;
    }
    let t = TestDir::new();
    let object = cc(
        &t,
        "gcc",
        &["-O2", "-fPIC"],
        "lib.c",
        "static int impl (void) { return 42; }\nstatic void *resolve (void) { return impl; }\n\
         int ifunc (void) __attribute__ ((ifunc (\"resolve\")));\n\
         int (*ifunc_ptr) (void) = ifunc;\nint bar (void) { return ifunc (); }\n",
    );
    let lib = t.path("libl.so");
    assert_success(&ld(&["-shared", "-z", "nocombreloc"], &[&object], &lib));
    let relocs = readelf_ok(&["-rW"], &lib);
    assert!(relocs.lines().any(|l| l.contains("R_X86_64_64") && l.contains("ifunc")), "{relocs}");
    let main = cc(
        &t,
        "gcc",
        &[],
        "m.c",
        "#include <stdio.h>\nextern int (*ifunc_ptr) (void);\nint bar (void);\n\
         int main (void) { printf (\"%d %d\\n\", ifunc_ptr ? ifunc_ptr () : -1, bar ()); return 0; }\n",
    );
    let exe = t.path("m");
    assert_success(&link_with(driver(&t, "gcc"), &[], &[&main, &lib], &exe));
    let result = run_with_library_path(&exe, t.dir.path());
    assert_eq!(String::from_utf8_lossy(&result.stdout), "42 42\n", "{result:?}");
}

/// PR ld/15762: `.gnu.warning.SYM` sections were dropped from shared
/// libraries, so programs linked against them (glibc's tmpnam) were no
/// longer warned.
/// Checks ld-elf "Build warn libbar.so": the library keeps
/// `.gnu.warning.foo`, and both its own link and a program's link against it
/// print the warning.
#[test]
fn pr_15762_shared_library_keeps_gnu_warning_section() {
    if !elf_x86_64_host() || !have(&["gcc"]) {
        return;
    }
    let t = TestDir::new();
    let begin = cc(
        &t,
        "gcc",
        &["-fPIC", "-g"],
        "beginwarn.c",
        "static const char _evoke_link_warning_foo []\n\
         \x20 __attribute__ ((used, section (\".gnu.warning.foo\")))\n\
         \x20   = \"function foo is deprecated\";\n\n\
         extern void foo (void);\n\n\
         static void (*const init_array []) (void)\n\
         \x20 __attribute__ ((used, section (\".init_array\"), aligned (sizeof (void *))))\n\
         \x20 = { foo };\n",
    );
    let end_source = "#include <stdio.h>\n\nvoid\nfoo ()\n{\n  printf (\"TEST1\\n\");\n}\n";
    let end = cc(&t, "gcc", &["-fPIC", "-g"], "end.c", end_source);
    let lib = t.path("libbarw.so");
    let stderr = assert_success(&link_with(driver(&t, "gcc"), &["-shared"], &[&begin, &end], &lib));
    assert!(stderr.contains("function foo is deprecated"), "{stderr}");
    let sections = readelf_ok(&["-SW"], &lib);
    assert!(sections.contains(".gnu.warning.foo"), "{sections}");
    let main = cc(&t, "gcc", &[], "m.c", "void foo (void);\nint main (void) { foo (); return 0; }\n");
    let exe = t.path("m");
    let stderr = assert_success(&link_with(driver(&t, "gcc"), &[], &[&main, &lib], &exe));
    assert!(stderr.contains("function foo is deprecated"), "{stderr}");
    assert!(!readelf_ok(&["-SW"], &exe).contains(".gnu.warning"));
    let result = run_with_library_path(&exe, t.dir.path());
    assert_eq!(String::from_utf8_lossy(&result.stdout), "TEST1\nTEST1\n", "{result:?}");
}
