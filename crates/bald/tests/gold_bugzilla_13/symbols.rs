//! Symbol resolution and versions: `--wrap` of versioned references,
//! visibility merging across LTO inputs, linker-defined symbols under
//! version scripts, weak references into `--as-needed` libraries and
//! hidden weak undefined symbols.

use super::*;

/// Gold PR 22628: gold dropped the version of a symbol being wrapped, so in
/// `__wrap_memcpy` the call to `memcpy` (bound to `memcpy@GLIBC_2.2.5` with
/// `.symver`) was redirected to `__wrap_memcpy` itself, an infinite loop.
/// The call must go to `memcpy@GLIBC_2.2.5`, as with GNU ld.
#[test]
fn pr_22628_wrap_keeps_symver_reference() {
    let Some(f) = Fixture::native(&["gcc"]) else { return };
    f.cc(
        "gcc",
        "wrapper.c",
        "#include <string.h>\n__asm__(\".symver memcpy,memcpy@GLIBC_2.2.5\");\n\
         void *__wrap_memcpy(void *dest, const void *src, size_t n) { return memcpy(dest, src, n); }\n",
        &["-O3", "-fPIC"],
    );
    f.driver_link_ok("gcc", &["-shared", "wrapper.o", "-Wl,--wrap=memcpy", "-o", "wrapped.so"]);
    let relocs = f.readelf(&["-r"], "wrapped.so");
    assert!(
        relocs.lines().any(|line| line.contains("JUMP_SLOT") && line.contains("memcpy@GLIBC_2.2.5")),
        "no PLT slot for memcpy@GLIBC_2.2.5:\n{relocs}"
    );
    assert!(!relocs.contains("__wrap_memcpy"), "__wrap_memcpy calls itself through the PLT:\n{relocs}");
}

const IR_TRIPLE: &str =
    "target datalayout = \"e-m:e-i64:64-f80:128-n8:16:32:64-S128\"\ntarget triple = \"x86_64-pc-linux-gnu\"\n";

/// Gold PR 22868 (and its duplicate PR 22994): linking LLVM IR files with
/// the gold plugin, a weak function that is `protected` in one IR file and
/// default in another lost its `STV_PROTECTED` when the default one came
/// first; and a weak protected definition beaten by a strong default one
/// stayed weak. The output must be protected in both orders, and global
/// when a strong definition exists.
#[test]
fn pr_22868_plugin_keeps_most_constraining_visibility() {
    let Some(f) = Fixture::native(&["clang"]) else { return };
    let Some(plugin) = llvm_gold_plugin() else { return };
    let plugin = plugin.to_str().unwrap();
    let ir = |name: &str, body: &str| {
        f.write(&format!("{name}.ll"), &format!("{IR_TRIPLE}{body}"));
        f.run_ok("clang", &["-flto", "-c", &format!("{name}.ll"), "-o", &format!("{name}.o")]);
    };
    ir("c1", "define weak_odr i32 @f1(ptr) {\n  ret i32 42\n}\n");
    ir("c2", "define weak_odr protected i32 @f1(ptr %this) {\n  ret i32 41\n}\n");
    ir("v1", "define weak protected void @foo() {\n  ret void\n}\n");
    ir("v2", "define void @foo() {\n  ret void\n}\n");
    let dynsym = |out: &str, name: &str| {
        let syms = f.readelf(&["--dyn-syms"], out);
        syms.lines()
            .find(|line| line.split_whitespace().nth(7) == Some(name))
            .map(str::to_owned)
            .unwrap_or_else(|| panic!("{out}: no {name}:\n{syms}"))
    };
    for (out, inputs) in [("c12.so", ["c1.o", "c2.o"]), ("c21.so", ["c2.o", "c1.o"])] {
        f.gold_ok(&["-m", "elf_x86_64", "-shared", "-plugin", plugin, inputs[0], inputs[1], "-o", out]);
        let line = dynsym(out, "f1");
        assert!(line.contains("PROTECTED"), "{out}: {line}");
    }
    for (out, inputs) in [("v12.so", ["v1.o", "v2.o"]), ("v21.so", ["v2.o", "v1.o"])] {
        f.gold_ok(&["-m", "elf_x86_64", "-shared", "-plugin", plugin, inputs[0], inputs[1], "-o", out]);
        let line = dynsym(out, "foo");
        assert!(line.contains("PROTECTED") && line.contains("GLOBAL"), "{out}: {line}");
    }
}

/// Gold PR 23409: linking a shared library with a version script
/// (`VER1 { global: *; };`) against another one that exports `_end`,
/// `_edata` and `__bss_start` as `@@VER2` produced each of them twice, as
/// `@VER1` and `@@VER1`. Each must appear once, with the default version.
#[test]
fn pr_23409_no_duplicate_linker_defined_symbols() {
    let Some(f) = Fixture::native(&["as"]) else { return };
    f.asm("end", ".globl f\nf: ret\n.data\n.globl p\np: .quad _end\n.quad _edata\n.quad __bss_start\n");
    f.write("end1.ver", "VER1 {\n  global: *;\n};\n");
    f.write("end2.ver", "VER2 {\n  global: *;\n};\n");
    f.gold_ok(&["-shared", "-o", "lib2.so", "end.o", "--version-script", "end2.ver"]);
    f.gold_ok(&["-shared", "-o", "lib1.so", "end.o", "lib2.so", "--version-script", "end1.ver"]);
    let syms = f.readelf(&["--dyn-syms"], "lib1.so");
    for name in ["_end", "_edata", "__bss_start"] {
        let entries: Vec<&str> = syms
            .lines()
            .filter_map(|line| line.split_whitespace().nth(7))
            .filter(|sym| sym.starts_with(&format!("{name}@")))
            .collect();
        assert_eq!(entries, [format!("{name}@@VER1")], "{name}:\n{syms}");
    }
}

/// Gold PR 23455: gold warned "discarding version information for ...,
/// defined in unused shared library ... (linked with --as-needed)" for weak
/// references such as `__cxa_finalize`, which broke `--fatal-warnings`
/// builds; the fix made the warning opt-in (`--warn-drop-version`). A weak
/// reference satisfied only by an unneeded versioned library must link
/// cleanly under `--fatal-warnings`.
#[test]
fn pr_23455_as_needed_weak_ref_no_version_warning() {
    let Some(f) = Fixture::native(&["as"]) else { return };
    f.asm("vlib", ".globl foo\n.type foo,@function\nfoo: ret\n");
    f.write("v1.ver", "V1 { global: foo; local: *; };\n");
    f.gold_ok(&["-shared", "vlib.o", "--version-script", "v1.ver", "-soname", "libv.so", "-o", "libv.so"]);
    f.asm("wref", ".weak foo\n.globl g\ng: call foo@PLT\nret\n");
    let out = f.gold_ok(&["-shared", "--as-needed", "--fatal-warnings", "wref.o", "libv.so", "-o", "wref.so"]);
    assert!(!stderr(&out).contains("version"), "{}", stderr(&out));
    assert!(!f.readelf(&["-d"], "wref.so").contains("libv.so"), "unused --as-needed library recorded");
}

/// Gold PR 23644: a weak undefined hidden symbol in a PIE got GLOB_DAT and
/// JUMP_SLOT dynamic relocations and a `.dynsym` entry, although a hidden
/// symbol cannot be bound at run time. It must resolve to zero statically,
/// as with GNU ld.
#[test]
fn pr_23644_hidden_weak_undefined_gets_no_dynamic_relocs() {
    let Some(f) = Fixture::native(&["gcc"]) else { return };
    f.cc(
        "gcc",
        "test.c",
        "__attribute__((weak, visibility(\"hidden\"))) extern void foo();\n\
         int main() {\n  if (foo)\n    foo();\n  return 0;\n}\n",
        &["-O3", "-fPIE"],
    );
    f.driver_link_ok("gcc", &["-pie", "test.o", "-o", "test"]);
    let relocs = f.readelf(&["-r"], "test");
    assert!(!relocs.contains(" foo"), "dynamic relocations against hidden foo:\n{relocs}");
    let dynsyms = f.readelf(&["--dyn-syms"], "test");
    assert!(!dynsyms.contains(" foo"), "hidden foo in .dynsym:\n{dynsyms}");
    let out = f.exec("test");
    assert!(out.status.success(), "{:?}\n{}", out.status, stderr(&out));
}

/// Gold PR 22844: in a PIE, an `R_X86_64_PC32` reference to a function in a
/// shared library made gold fail ("requires dynamic R_X86_64_PC32 reloc
/// ... may overflow"), where lld (and GNU ld at the time) creates a
/// canonical PLT entry so the address matches the library's own `&foo`.
/// GNU ld 2.42 rejects the input again, so either a clean diagnostic or a
/// program that sees one address for `foo` is acceptable; a wrong address
/// is not.
#[test]
fn pr_22844_pie_pc32_to_shared_function() {
    let Some(f) = Fixture::native(&["gcc", "as"]) else { return };
    f.cc(
        "gcc",
        "lib.c",
        "#include <stdio.h>\nvoid foo(void *bar) { printf(\"%d\\n\", bar == (void *)foo); }\n",
        &["-fPIC"],
    );
    f.driver_link_ok("gcc", &["-shared", "lib.o", "-o", "libpc.so"]);
    f.asm(
        "main",
        "\t.text\n\t.globl main\nmain:\n\tsubq $8, %rsp\n\tleaq foo(%rip), %rdi\n\tcall foo@PLT\n\
         \txorl %eax, %eax\n\taddq $8, %rsp\n\tret\n\t.section .note.GNU-stack,\"\",@progbits\n",
    );
    assert!(f.readelf(&["-r"], "main.o").contains("R_X86_64_PC32"));
    let link = f.driver_link("gcc", &["-pie", "main.o", "libpc.so", "-o", "pie"]);
    if !link.status.success() {
        rejected(&link, "PC32 against a shared function in a PIE");
        return;
    }
    let out = f.exec("pie");
    assert_eq!(stdout(&out), "1\n", "foo's address differs between the PIE and the library: {}", stderr(&out));
}
