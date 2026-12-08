//! Batch b38: GNU ld PRs 31067-31847.

use super::*;

/// PR ld/31092: x86-64 PE `@SECREL32` operands against a `.tls$` subsection
/// were resolved to a garbage value instead of the offset in `.tls`.
/// Checks each displacement is the variable's offset from the start of `.tls`.
#[test]
fn pr_31092_pe_secrel32_into_tls_subsection() {
    if !have(&["x86_64-w64-mingw32-as"]) {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "x86_64-w64-mingw32-as",
        &[],
        "t.s",
        ".text\n.globl _start\n_start:\nmovl _tls_index(%rip), %eax\nmovq %gs:88, %rcx\n\
         movq (%rcx,%rax,8), %rax\nmovl my_value@SECREL32(%rax), %edx\nmovl other@SECREL32(%rax), %ecx\nret\n\
         .section .tls$,\"dw\"\n.globl my_value\n.p2align 2\n.long 7\nmy_value: .long 42\nother: .long 43\n\
         .section .tls,\"dw\"\n.globl _tls_start\n.p2align 3\n_tls_start: .quad 0\n\
         .section .tls$ZZZ,\"dw\"\n.globl _tls_end\n_tls_end: .quad 0\n\
         .bss\n.globl _tls_index\n_tls_index: .long 0\n\
         .section .rdata,\"dr\"\n.globl _tls_used\n_tls_used: .quad _tls_start\n.quad _tls_end\n.quad _tls_index\n\
         .quad 0\n.long 0\n.long 0\n",
    );
    let exe = t.path("t.exe");
    assert_success(&ld(&["-m", "i386pep", "-e", "_start"], &[&object], &exe));
    let disasm = objdump(&["-d"], &exe);
    // .tls holds _tls_start (8 bytes), then .tls$: 7, my_value, other.
    assert!(disasm.contains("0xc(%rax),%edx"), "{disasm}");
    assert!(disasm.contains("0x10(%rax),%ecx"), "{disasm}");
}

/// PR ld/31100: on RISC-V a non-PIE executable linked against a library whose
/// IFUNC resolver calls through a data pointer to an executable function
/// (ld-ifunc pr18841) crashed at startup.
/// Checks the program runs under qemu with lazy and `-z now` libraries.
#[test]
fn pr_31100_riscv_ifunc_resolver_calls_executable_function() {
    if !have(&["riscv64-linux-gnu-gcc", "qemu-riscv64-static"]) {
        return;
    }
    let t = TestDir::new();
    let main = cc(
        &t,
        "riscv64-linux-gnu-gcc",
        &["-fno-PIE"],
        "a.c",
        "#include <stdio.h>\nextern void test(void);\nvoid zoo(){}\n\
         int main() { test(); printf(\"OK\\n\"); return 0; }\n",
    );
    let lib_object = cc(
        &t,
        "riscv64-linux-gnu-gcc",
        &["-fPIC"],
        "c.c",
        "void foo() __attribute__((ifunc(\"resolve_foo\")));\nstatic void foo_impl() {}\n\
         extern void zoo(void);\nvoid (*pz)(void) = zoo;\n\
         void test() { void (*pg)(void) = foo; pg(); }\n\
         static void* resolve_foo() { pz(); return foo_impl; }\n",
    );
    for (name, flags) in [("libc1.so", &[][..]), ("libcn.so", &["-Wl,-z,now"][..])] {
        let lib = t.path(name);
        let mut command = driver(&t, "riscv64-linux-gnu-gcc");
        let out = command.arg("-shared").args(flags).arg(&lib_object).arg("-o").arg(&lib).output();
        assert_success(&out.unwrap());
        let exe = t.path("pr18841");
        let out = driver(&t, "riscv64-linux-gnu-gcc")
            .arg("-no-pie")
            .arg(&main)
            .arg(&lib)
            .arg(format!("-Wl,-rpath,{}", t.dir.path().display()))
            .arg("-o")
            .arg(&exe)
            .output();
        assert_success(&out.unwrap());
        let result = qemu_run("qemu-riscv64-static", "/usr/riscv64-linux-gnu", &exe);
        assert!(result.status.success(), "{name}: {result:?}");
        assert_eq!(String::from_utf8_lossy(&result.stdout), "OK\n", "{name}");
    }
}

/// PR ld/31120: a `FILL ($0001020304050607)` value wider than 32 bits was read
/// as -1 (all 0xff bytes) when the linker's address type was 32 bits wide.
/// Checks the 8-byte hex fill, the truncated `$`-hex fill and an over-long fill.
#[test]
fn pr_31120_wide_fill_values() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = gas(&t, "as", &["--64"], "f.s", ".text\n.byte 1,1,1,1\n");
    write(
        &t,
        "f.t",
        "SECTIONS {\n  .foo : {\n    FILL (0x0001020304050607)\n    . += 8;\n    FILL ($0001020304050607)\n\
         . += 8;\n    FILL (0x08090a0b0c0d0e0f)\n    . += 4;\n    LONG(0xffffffff)\n  } =0\n\
         /DISCARD/ : { *(*) }\n}\n",
    );
    let exe = t.path("f");
    assert_success(&ld(&["-T", t.path("f.t").to_str().unwrap()], &[&object], &exe));
    let dump = readelf_stdout(&["-x", ".foo"], &exe);
    assert!(dump.contains("00010203 04050607 04050607 04050607"), "{dump}");
    assert!(dump.contains("08090a0b ffffffff"), "{dump}");
}

/// PR ld/31289: `--fatal-warnings` only applied to command-line warnings for
/// options that came after it, so `-z bad-option --fatal-warnings` succeeded.
/// Checks the unknown `-z` option fails the link wherever the flag is.
#[test]
fn pr_31289_fatal_warnings_covers_earlier_options() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = gas(&t, "as", &["--64"], "s.s", ".globl _start\n_start: ret\n");
    let exe = t.path("a");
    let out = ld(&["-z", "bad-option1", "--fatal-warnings"], &[&object], &exe);
    let stderr = rejected(&out);
    assert!(stderr.contains("-z bad-option1"), "{stderr}");
    assert!(!exe.exists());
    let out = ld(&["--fatal-warnings", "-z", "bad-option1"], &[&object], &exe);
    let stderr = rejected(&out);
    assert!(stderr.contains("-z bad-option1"), "{stderr}");
    let out = ld(&["-z", "bad-option1"], &[&object], &exe);
    let stderr = assert_success(&out);
    assert!(stderr.contains("-z bad-option1 ignored"), "{stderr}");
}

/// PR ld/31299: with `--warn-execstack --fatal-warnings` the missing
/// .note.GNU-stack diagnostic was followed by a note that the behaviour is
/// deprecated, although the link fails.
/// Checks the link fails and prints no deprecation note.
#[test]
fn pr_31299_fatal_execstack_warning_has_no_deprecation_note() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = gas(&t, "as", &["--64"], "x.s", ".globl f\nf: ret\n");
    let lib = t.path("x.so");
    let out = ld(&["-shared", "-z", "stack-size=0x123400", "--warn-execstack", "--fatal-warnings"], &[&object], &lib);
    let stderr = rejected(&out);
    assert!(stderr.contains("executable stack"), "{stderr}");
    assert!(!stderr.contains("deprecated"), "{stderr}");
}

/// PR ld/31615: with LTO and `--as-needed`, a versioned `bar` in an as-needed
/// library overriding a weak versioned `bar` from a later library sent the
/// linker into an endless loop.
/// Checks both upstream variants link and print PASS.
#[test]
fn pr_31615_lto_as_needed_versioned_override_links() {
    if !elf_x86_64_host() || !have(&["gcc"]) {
        return;
    }
    let t = TestDir::new();
    write(&t, "v.ver", "BAR {\nglobal:\n  bar;\n};\n");
    let version = format!("-Wl,--version-script={}", t.path("v.ver").display());
    let sources = [
        ("libpb.so", "#include <stdio.h>\nvoid bar (void) { printf (\"PASS\\n\"); }\n"),
        ("libpc.so", "#include <stdio.h>\n__attribute__ ((weak)) void bar (void) { printf (\"PASS\\n\"); }\n"),
        ("libpd.so", "__attribute__ ((weak)) void bar (void) { }\n"),
    ];
    for (name, source) in sources {
        let src = format!("{name}.c");
        write(&t, &src, source);
        let mut command = driver(&t, "gcc");
        let out = command.args(["-shared", "-fPIC", &version]).arg(t.path(&src)).arg("-o").arg(t.path(name)).output();
        assert_success(&out.unwrap());
    }
    write(&t, "a.c", "extern void bar ();\nint main() { bar (); return 0; }\n");
    for first in ["libpb.so", "libpc.so"] {
        let exe = t.path("a.out");
        let out = driver(&t, "gcc")
            .args(["-O3", "-flto"])
            .arg(t.path("a.c"))
            .arg("-Wl,--as-needed")
            .arg(t.path(first))
            .arg("-Wl,--no-as-needed")
            .arg(t.path("libpd.so"))
            .arg(format!("-Wl,-rpath,{}", t.dir.path().display()))
            .arg("-o")
            .arg(&exe)
            .output();
        assert_success(&out.unwrap());
        let result = run(&exe);
        assert_eq!(String::from_utf8_lossy(&result.stdout), "PASS\n", "{first}: {result:?}");
    }
}

/// PR ld/31644: with an LTO main object defining `bar`, an archive member that
/// defines `foo` (only weakly defined by a later shared library and referenced
/// by nobody) was pulled in, leaving its reference to `bar` undefined.
/// Checks the link succeeds and the program runs, with and without --as-needed.
#[test]
fn pr_31644_lto_does_not_extract_unreferenced_archive_member() {
    if !elf_x86_64_host() || !have(&["gcc", "ar"]) {
        return;
    }
    let t = TestDir::new();
    let member = cc(&t, "gcc", &[], "b.c", "extern void bar (void);\nvoid foo (void) { bar (); }\n");
    let archive = t.path("libmember.a");
    checked(Command::new("ar").arg("rc").arg(&archive).arg(&member));
    let lib_object = cc(&t, "gcc", &["-fPIC"], "c.c", "__attribute__ ((weak)) void foo (void) { }\n");
    let lib = t.path("libweak.so");
    let out = driver(&t, "gcc").arg("-shared").arg(&lib_object).arg("-o").arg(&lib).output();
    assert_success(&out.unwrap());
    write(&t, "a.c", "#include <stdio.h>\nvoid bar (void) { }\nint main() { printf (\"PASS\\n\"); return 0; }\n");
    for needed in ["-Wl,--no-as-needed", "-Wl,--as-needed"] {
        let exe = t.path("a.out");
        let out = driver(&t, "gcc")
            .arg("-flto")
            .arg(t.path("a.c"))
            .arg(needed)
            .arg(&archive)
            .arg(&lib)
            .arg(format!("-Wl,-rpath,{}", t.dir.path().display()))
            .arg("-o")
            .arg(&exe)
            .output();
        assert_success(&out.unwrap());
        let result = run(&exe);
        assert_eq!(String::from_utf8_lossy(&result.stdout), "PASS\n", "{needed}: {result:?}");
    }
}

/// PR ld/31847: AArch64 GOT references from a /DISCARD/ed section to a hidden
/// symbol hit a BFD assertion; to a local symbol they left an
/// R_AARCH64_NONE dynamic relocation for an unused GOT entry.
/// Checks both libraries link and carry no R_AARCH64_NONE relocation.
#[test]
fn pr_31847_aarch64_discarded_got_reference() {
    if !have(&["aarch64-linux-gnu-as"]) {
        return;
    }
    let t = TestDir::new();
    write(
        &t,
        "bug.ld",
        "OUTPUT_ARCH(aarch64)\nSECTIONS\n{\n  /DISCARD/ : { *(.discard) }\n  . = 0x10000;\n  .text : { *(.text) }\n\
         . = 0x20000;\n  .got  : { *(.got) }\n}\n",
    );
    let script = t.path("bug.ld");
    let got = ".section .discard,\"ax\"\nadrp x0, :got:foo\nldr x0, [x0, :got_lo12:foo]\n";
    let hidden_source = format!(".text\n.global foo\n.hidden foo\nfoo: nop\n{got}");
    let hidden = gas(&t, "aarch64-linux-gnu-as", &[], "hidden.s", &hidden_source);
    let local = gas(&t, "aarch64-linux-gnu-as", &[], "local.s", &format!(".text\nfoo: nop\n{got}"));
    for object in [hidden, local] {
        let lib = object.with_extension("so");
        let out = ld(&["-shared", "-T", script.to_str().unwrap()], &[&object], &lib);
        no_crash(&out);
        assert_success(&out);
        let relocs = readelf_stdout(&["-rW"], &lib);
        assert!(!relocs.contains("R_AARCH64_NONE"), "{relocs}");
    }
}

/// PR ld/31318: a RISC-V R_RISCV_32 whose value does not fit in 32 bits was
/// silently truncated (0xc00005000 became 0x5000).
/// Checks the link is refused, while values that fit are still accepted.
#[test]
#[ignore = "Bald has this bug (GNU ld PR 31318): RISC-V R_RISCV_32 overflow (0xc00005000) silently truncated (x86 reports it)"]
fn pr_31318_riscv_abs32_overflow_is_reported() {
    if !have(&["riscv64-linux-gnu-as"]) {
        return;
    }
    let t = TestDir::new();
    let object = gas(&t, "riscv64-linux-gnu-as", &["-march=rv64i", "-mabi=lp64"], "t.s", ".word abs\n");
    let exe = t.path("t.elf");
    let link = |value: &str| {
        let abs = format!("abs={value}");
        ld(&["-melf64lriscv", "-Ttext", "0x8000", "--defsym", "_start=0x0", "--defsym", &abs], &[&object], &exe)
    };
    let stderr = rejected(&link("0xc00005000"));
    assert!(stderr.contains("R_RISCV_32"), "{stderr}");
    assert_success(&link("0xfffff000"));
    let words = objdump(&["-s", "-j", ".text"], &exe);
    assert!(words.contains("00f0ffff"), "{words}");
}

/// PR ld/31398: on RISC-V a PIE whose code reaches `__start___verbose` through
/// the GOT exported that symbol (and `main`) to .dynsym, so `dlsym` found the
/// __start_ symbol (ld-elf pr21964-4 printed nothing).
/// Checks the program prints PASS under qemu and the symbol is not exported.
#[test]
#[ignore = "Bald has this bug (GNU ld PR 31398): RISC-V -pie exports __start___verbose to .dynsym (x86-64/AArch64 fine)"]
fn pr_31398_riscv_pie_does_not_export_start_symbol() {
    if !have(&["riscv64-linux-gnu-gcc", "qemu-riscv64-static"]) {
        return;
    }
    let t = TestDir::new();
    let object = cc(
        &t,
        "riscv64-linux-gnu-gcc",
        &["-fPIE"],
        "a.c",
        "#define _GNU_SOURCE\n#include <dlfcn.h>\n#include <stdio.h>\nextern int __start___verbose[];\n\
         int bar (void) {\n  static int my_var __attribute__ ((section(\"__verbose\"), used)) = 6;\n\
         int *ptr = (int*) dlsym (RTLD_DEFAULT, \"__start___verbose\");\n\
         if (ptr != NULL || __start___verbose[0] != 6) return -1;\n  return 0;\n}\n\
         int main () { if (bar () == 0) printf (\"PASS\\n\"); return 0; }\n",
    );
    let exe = t.path("pr21964-4");
    let out = driver(&t, "riscv64-linux-gnu-gcc").arg("-pie").arg(&object).arg("-ldl").arg("-o").arg(&exe).output();
    assert_success(&out.unwrap());
    let dynsym = objdump(&["-T"], &exe);
    assert!(!dynsym.contains("__start___verbose"), "{dynsym}");
    let result = qemu_run("qemu-riscv64-static", "/usr/riscv64-linux-gnu", &exe);
    assert_eq!(String::from_utf8_lossy(&result.stdout), "PASS\n", "{result:?}");
}
