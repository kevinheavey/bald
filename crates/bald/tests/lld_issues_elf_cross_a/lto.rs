//! LTO reproducers for non-x86-64 targets.

use std::process::Command;

use bald_test_support_base::elf_core::TestDir;
use bald_test_support_base::elf_tools::tools_available;

use crate::support::{bytes_at, clang, clang_targets, lld_ok, readelf, section, symbol_value};

/// LLD #38982: the IR symbol table did not record undefined symbols used
/// only by function-local inline asm (`_GLOBAL_OFFSET_TABLE_` and GOT
/// references), so linking the bitcode failed with "undefined symbol:
/// _GLOBAL_OFFSET_TABLE_" although the same module compiled to an object
/// links. The GOT must be created with entries for the three functions.
#[test]
fn lld_38982_inline_asm_undefined_symbols_in_lto() {
    let target = "armv7-unknown-linux-gnueabihf";
    if !clang_targets(target, true) {
        return;
    }
    let t = TestDir::new();
    let asm = ".l4a:\\0Aldr r0, .l1\\0Aldr r0, [r0, r4]\\0Aldr r3, .l2\\0Aldr r3, [r3, r4]\\0A\
               ldr r12, .l3\\0Aldr r12, [r12, r4]\\0A.l1:\\0A.long __elements_entry_point_helper(GOT)\\0A\
               .l2:\\0A.long __elements_init(GOT)\\0A.l3:\\0A.long __elements_fini(GOT)\\0A\
               .l4:\\0A.long _GLOBAL_OFFSET_TABLE_-(.l4a+8)\\0A";
    let module = format!(
        "target datalayout = \"e-m:e-p:32:32-i64:64-v128:64:128-a:0:32-n32-S64\"\n\
         target triple = \"{target}\"\n\
         @llvm.used = appending global [3 x ptr] [ptr @__elements_entry_point_helper, ptr @__elements_init, \
         ptr @__elements_fini], section \"llvm.metadata\"\n\
         define dso_local void @_start() #0 {{\n  call void asm sideeffect \"{asm}\", \"\"()\n  ret void\n}}\n\
         define void @__elements_entry_point_helper() #0 {{ ret void }}\n\
         define void @__elements_init() #0 {{ ret void }}\n\
         define void @__elements_fini() #0 {{ ret void }}\n\
         attributes #0 = {{ noinline nounwind optnone }}\n"
    );
    let object = clang(&t, target, "prfail.ll", &module, &["-flto", "-O2"]);
    lld_ok(&t, &["--dynamic-linker", "/lib/ld-linux-armhf.so.3", &object, "-o", "out"]);
    let got = section(&t, "out", ".got");
    let words: Vec<u64> = bytes_at(&t, "out", got.address, got.size as usize)
        .chunks(4)
        .map(|word| u32::from_le_bytes(word.try_into().unwrap()) as u64)
        .collect();
    for function in ["__elements_entry_point_helper", "__elements_init", "__elements_fini"] {
        let address = symbol_value(&t, "out", function);
        assert!(words.contains(&address), "no GOT entry for {function} ({address:#x}) in {words:x?}");
    }
}

/// LLD #57207: `__aeabi_uidiv` is defined both by a builtins archive (first
/// on the command line) and by a later shared library. A libcall that only
/// LTO code generation introduces bound to the shared library, while an
/// explicit call or a non-LTO build takes the archive member; the archive
/// member must win in both cases.
#[test]
#[ignore = "Bald has this bug (LLD #57207): as ld.lld an LTO-generated libcall binds to the later .so instead of the earlier archive"]
fn lld_57207_lto_libcall_prefers_earlier_archive() {
    let target = "armv7a-linux-androideabi32";
    if !clang_targets(target, true) || !tools_available(&["llvm-ar"]) {
        return;
    }
    let t = TestDir::new();
    let mylibc = clang(
        &t,
        target,
        "mylibc.c",
        "unsigned int __aeabi_uidiv(unsigned int x, unsigned int y) { return 42; }\n",
        &["-fpic"],
    );
    let archived = Command::new("llvm-ar").current_dir(t.dir.path()).args(["rcs", "mybuiltins.a", &mylibc]).status();
    assert!(archived.unwrap().success(), "llvm-ar");
    lld_ok(&t, &["-shared", &mylibc, "-soname", "libmylibc.so", "-o", "libmylibc.so"]);
    let object = clang(
        &t,
        target,
        "somelib.c",
        "unsigned foo(unsigned x, unsigned y) { return x / y; }\n",
        &["-O2", "-fpic", "-flto"],
    );
    lld_ok(&t, &["-shared", &object, "mybuiltins.a", "libmylibc.so", "-o", "libsomelib.so"]);
    let symbols = readelf(&t, &["--dyn-syms"], "libsomelib.so");
    let row = symbols.lines().find(|line| line.ends_with(" __aeabi_uidiv")).expect("__aeabi_uidiv");
    assert!(!row.contains(" UND "), "__aeabi_uidiv must come from mybuiltins.a: {row}");
}

/// LLD #59350: a relocatable (`-r`) link of RISC-V bitcode built with
/// `-mrelax` dropped the R_RISCV_RELAX companions of R_RISCV_CALL_PLT, which
/// a relocatable link of the equivalent machine code keeps.
#[test]
fn lld_59350_relocatable_lto_keeps_relax_relocations() {
    let target = "riscv64-unknown-elf";
    if !clang_targets(target, true) {
        return;
    }
    let t = TestDir::new();
    let object = clang(
        &t,
        target,
        "a.c",
        "void *memcpy(void *, const void *, unsigned long);\n\
         int f(char *a, char *b, unsigned long n) { memcpy(a, b, n); return a[0] + 47; }\n",
        &["-march=rv64gc", "-mrelax", "-O1", "-flto"],
    );
    lld_ok(&t, &["-r", &object, "-o", "out.o"]);
    let relocations = readelf(&t, &["-r"], "out.o");
    let rows: Vec<Vec<&str>> = relocations.lines().map(|line| line.split_whitespace().collect()).collect();
    let calls: Vec<&str> =
        rows.iter().filter(|row| row.len() > 2 && row[2] == "R_RISCV_CALL_PLT").map(|row| row[0]).collect();
    assert!(!calls.is_empty(), "no call to memcpy:\n{relocations}");
    for offset in calls {
        assert!(
            rows.iter().any(|row| row.len() > 2 && row[0] == offset && row[2] == "R_RISCV_RELAX"),
            "R_RISCV_CALL_PLT at {offset} has no R_RISCV_RELAX:\n{relocations}"
        );
    }
}
