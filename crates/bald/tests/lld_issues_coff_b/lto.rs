//! LTO inputs: bitcode objects with PDBs, inline assembly, comdats and late archive members.

use crate::{available, console, lld_link, ok, s, tool, with};
use bald_test_support_pe::pe::{P, contains_bytes, readobj, run};
use std::path::PathBuf;
use std::process::Command;

/// `clang --target=x86_64-pc-windows-msvc -c <flags> <name>` of `source`.
fn clang(t: &P, name: &str, source: &str, flags: &[&str]) -> PathBuf {
    let input = t.path(name);
    std::fs::write(&input, source).unwrap();
    let object = input.with_extension("o");
    run(Command::new("clang")
        .args(["--target=x86_64-pc-windows-msvc", "-c"])
        .args(flags)
        .arg(&input)
        .arg("-o")
        .arg(&object));
    object
}

/// LLD #62342: with `/debug`, building the PDB's public symbols assumes every defined symbol
/// comes from a COFF object, and crashes when a symbol's file is a bitcode file. Bitcode
/// inputs with `/debug` must link and write a PDB.
#[test]
fn lld_62342_bitcode_inputs_with_pdb_link() {
    if !available(&[]) {
        return;
    }
    let t = P::new();
    let first = clang(
        &t,
        "l1.c",
        "int helper(void);\nint entry(void) { return helper(); }\n__declspec(dllexport) int exported(void) { return 3; }\n",
        &["-flto"],
    );
    let second = clang(&t, "l2.c", "int helper(void) { return 42; }\n", &["-flto"]);
    let flags = console("lt.exe");
    ok(&lld_link(&t, &with(&flags, &[s(&first), s(&second), "/debug", "/pdb:lt.pdb"])));
    assert!(std::fs::metadata(t.path("lt.pdb")).unwrap().len() > 0);
}

/// LLD #76046: a label defined by inline assembly inside a function and referenced from C is
/// reported undefined before LTO code generation runs, though the generated object defines it.
#[test]
#[ignore = "Bald has this bug (LLD #76046): reports a symbol defined by function-level inline asm in bitcode as undefined"]
fn lld_76046_lto_function_inline_asm_label_is_defined() {
    if !available(&[]) {
        return;
    }
    let t = P::new();
    let object = clang(
        &t,
        "lr.c",
        "extern char func_pos;\nstatic const void *const jumptable[] = { &func_pos };\n\
         void func(void) {\n  __asm__ volatile(\"func_pos:\\n\" :: \"r\"(jumptable));\n}\n",
        &["-flto"],
    );
    ok(&lld_link(&t, &[s(&object), "/out:lr.exe", "/entry:func", "/subsystem:console", "/nodefaultlib"]));
}

const DATALAYOUT: &str = "target datalayout = \"e-m:w-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"\ntarget triple = \"x86_64-pc-windows-msvc\"\n";

/// LLD #113974: bitcode comdats are resolved as `any` whatever their selection kind, so of two
/// `largest` comdats the first, smaller one is kept instead of the largest.
#[test]
fn lld_113974_lto_largest_comdat_keeps_largest() {
    if !available(&["llvm-as"]) {
        return;
    }
    let t = P::new();
    let module = |name: &str, body: &str| {
        let ir = t.path(&format!("{name}.ll"));
        std::fs::write(&ir, format!("{DATALAYOUT}$obj = comdat largest\n{body}")).unwrap();
        let bitcode = t.path(&format!("{name}.bc"));
        tool("llvm-as", &[s(&ir), "-o", s(&bitcode)]);
        bitcode
    };
    let small = module(
        "small",
        "@obj = dso_local constant [4 x i8] c\"SMAL\", comdat, align 1\ndefine dso_local ptr @entry() {\n  ret ptr @obj\n}\n",
    );
    let large = module(
        "large",
        "@obj = dso_local constant [16 x i8] c\"LARGELARGELARGE!\", comdat, align 1\n\
         define dso_local ptr @other() {\n  ret ptr @obj\n}\n",
    );
    let flags = console("cl.exe");
    ok(&lld_link(&t, &with(&flags, &[s(&small), s(&large), "/include:other"])));
    let image = std::fs::read(t.path("cl.exe")).unwrap();
    assert!(contains_bytes(&image, b"LARGELARGELARGE!"), "the largest comdat was not kept");
    assert!(!contains_bytes(&image, b"SMAL"), "the smaller comdat was kept");
}

/// LLD #158248: an archive member pulled in only by a libcall that LTO code generation emits
/// (`pow` from `llvm.pow`) carries a `-export:` directive; LLD never resolves that late export
/// and crashes. The export must be honoured.
#[test]
fn lld_158248_late_lto_libcall_member_export() {
    if !available(&["llvm-ar"]) {
        return;
    }
    let t = P::new();
    let entry = clang(
        &t,
        "e.c",
        "double pow(double, double);\ndouble entry(double d) { return pow(d, d); }\n",
        &["-flto=thin", "-fno-math-errno"],
    );
    let pow = clang(&t, "pw.c", "double __declspec(dllexport) pow(double x, double y) { return x; }\n", &[]);
    let fltused = clang(&t, "fu.c", "int _fltused;\n", &[]);
    let library = t.path("math.lib");
    tool("llvm-ar", &["rcs", s(&library), s(&pow), s(&fltused)]);
    let flags = console("pw.exe");
    ok(&lld_link(&t, &with(&flags, &[s(&entry), s(&library)])));
    let exports = readobj(&["--coff-exports"], &t.path("pw.exe"));
    assert!(exports.contains("Name: pow"), "{exports}");
}
