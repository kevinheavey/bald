//! Link-time optimization regressions from LLVM's tools/gold and GCC's gcc.dg/lto.

#![cfg(all(target_os = "linux", target_arch = "x86_64"))]

use bald_test_support_base::bald_bfd_executable;
use bald_test_support_base::elf_core::{TestDir, output_ok};
use bald_test_support_base::elf_tools::readelf_stdout;
use bald_test_support_dynamic::driver::{compile_with, with_bald};
use bald_test_support_dynamic::elf_dynamic::clang_llvmgold_path;
use std::path::{Path, PathBuf};
use std::process::Command;

fn gcc_lto_available() -> bool {
    let output = Command::new("gcc").arg("-print-file-name=liblto_plugin.so").output();
    if output.is_ok_and(|o| o.status.success() && Path::new(String::from_utf8_lossy(&o.stdout).trim()).is_file()) {
        true
    } else {
        eprintln!("skipping: GCC's liblto_plugin.so is unavailable");
        false
    }
}

#[test]
fn gcc_lto_one_to_one_partitions_preserve_a_private_function_address() {
    // gcc.dg/lto/20081202-2 tests taking and using a local function address
    // from a different translation unit with 1-to-1 WHOPR partitioning.
    if !gcc_lto_available() {
        return;
    }
    let t = TestDir::new();
    let flags = ["-flto", "-flto-partition=1to1", "-O3"];
    let provider = compile_with(
        &t,
        "gcc",
        &flags,
        "provider.c",
        r#"
static int __attribute__((noinline)) transform(int value) { return value + 17; }
int (*choose(void))(int) { return transform; }
int direct(int value) { return transform(value); }
"#,
    );
    let consumer = compile_with(
        &t,
        "gcc",
        &flags,
        "consumer.c",
        r#"
int (*choose(void))(int);
int direct(int);
int main(void) {
    int (*volatile selected)(int) = choose();
    return selected(25) != direct(25) || selected(25) != 42;
}
"#,
    );
    let exe = t.path("test-partitions");
    output_ok(with_bald("gcc", &t).args(flags).args([consumer, provider]).arg("-o").arg(&exe), "GCC WHOPR link");
    output_ok(&mut Command::new(exe), "run GCC WHOPR result");
}

#[test]
fn gcc_lto_relocatable_link_merges_complete_and_incomplete_array_types() {
    // gcc.dg/lto/20081204-1 exercises a defined array and its incomplete
    // declaration when LTO emits an ordinary relocatable object.
    if !gcc_lto_available() {
        return;
    }
    let t = TestDir::new();
    let flags = ["-flto", "-flto-partition=1to1", "-fPIC"];
    let provider = compile_with(&t, "gcc", &flags, "provider.c", "const int values[1] = { 42 };");
    let consumer = compile_with(
        &t,
        "gcc",
        &flags,
        "consumer.c",
        "extern const int values[]; int read_value(void) { return values[0]; }",
    );
    let combined = t.path("combined.o");
    output_ok(
        with_bald("gcc", &t)
            .args(flags)
            .args(["-r", "-nostdlib", "-flinker-output=nolto-rel"])
            .args([provider, consumer])
            .arg("-o")
            .arg(&combined),
        "GCC native relocatable LTO link",
    );
    let listing = readelf_stdout(&["-hSW"], &combined);
    assert!(listing.contains("REL (Relocatable file)") && !listing.contains(".gnu.lto_"), "{listing}");
    let main =
        compile_with(&t, "gcc", &[], "main.c", "int read_value(void); int main(void) { return read_value() != 42; }");
    let exe = t.path("test-partial");
    output_ok(with_bald("gcc", &t).args([main, combined]).arg("-o").arg(&exe), "final link of native LTO result");
    output_ok(&mut Command::new(exe), "run final link");
}

fn llvmgold() -> Option<PathBuf> {
    let plugin = clang_llvmgold_path();
    if plugin.is_none() || !Command::new("llvm-dis").arg("--version").output().is_ok_and(|o| o.status.success()) {
        eprintln!("skipping: needs clang's LLVMgold.so and llvm-dis");
        return None;
    }
    plugin
}

fn lto_object(t: &TestDir, name: &str, ir: &str) -> PathBuf {
    compile_with(t, "clang", &["-flto", "-Wno-override-module"], name, ir)
}

fn emit_llvm(t: &TestDir, plugin: &Path, inputs: &[&Path]) -> String {
    let bitcode = t.path("linked.bc");
    output_ok(
        Command::new(bald_bfd_executable())
            .arg("-plugin")
            .arg(plugin)
            .args(["--plugin-opt=emit-llvm", "-shared", "-o"])
            .arg(&bitcode)
            .args(inputs),
        "LLVMgold emit-llvm link",
    );
    String::from_utf8(
        output_ok(Command::new("llvm-dis").arg(bitcode).args(["-o", "-"]), "disassemble plugin output").stdout,
    )
    .unwrap()
}

#[test]
fn llvmgold_available_externally_yields_to_a_real_definition_in_both_orders() {
    // llvm/test/tools/gold/X86/available-externally.ll.
    let Some(plugin) = llvmgold() else { return };
    let t = TestDir::new();
    let users = lto_object(
        &t,
        "users.ll",
        r#"
define i32 @entry() {
    %a = call i32 @fallback()
    %b = call i32 @selected()
    %sum = add i32 %a, %b
    ret i32 %sum
}
define available_externally i32 @fallback() { ret i32 4 }
define available_externally i32 @selected() { ret i32 8 }
"#,
    );
    let provider = lto_object(&t, "provider.ll", "define i32 @selected() { ret i32 38 }");
    for inputs in [[users.as_path(), provider.as_path()], [provider.as_path(), users.as_path()]] {
        let ir = emit_llvm(&t, &plugin, &inputs);
        assert!(ir.contains("define available_externally i32 @fallback()"), "{ir}");
        let (_, selected) = ir.split_once("define i32 @selected()").unwrap_or_else(|| panic!("{ir}"));
        assert!(selected.split_once('}').unwrap().0.contains("ret i32 38"), "{ir}");
    }
}

#[test]
fn llvmgold_emit_llvm_keeps_internal_constructor_roots() {
    // llvm/test/tools/gold/X86/ctors.ll.
    let Some(plugin) = llvmgold() else { return };
    let t = TestDir::new();
    let object = lto_object(
        &t,
        "init.ll",
        r#"
@llvm.global_ctors = appending global [1 x { i32, ptr, ptr }] [
    { i32, ptr, ptr } { i32 221, ptr @initialize, ptr null }
]
define internal void @initialize() { ret void }
"#,
    );
    let ir = emit_llvm(&t, &plugin, &[&object]);
    let ctors = ir.lines().find(|line| line.starts_with("@llvm.global_ctors =")).unwrap_or_else(|| panic!("{ir}"));
    assert!(ctors.contains("i32 221, ptr @initialize, ptr null"), "{ctors}");
    assert!(ir.contains("define internal void @initialize()"), "{ir}");
}

#[test]
fn llvmgold_thinlto_preserves_a_common_symbol_and_its_indirect_target() {
    // llvm/test/tools/gold/X86/common_thinlto.ll keeps the prevailing
    // common global and the function assigned to it across ThinLTO modules.
    let Some(plugin) = llvmgold() else { return };
    let t = TestDir::new();
    let flags = ["-flto=thin", "-Wno-override-module"];
    let provider = compile_with(
        &t,
        "clang",
        &flags,
        "set.ll",
        r#"
@callback = common global ptr null, align 8
define i32 @implementation() { ret i32 42 }
define void @install() {
    store ptr @implementation, ptr @callback, align 8
    ret void
}
"#,
    );
    let caller = compile_with(
        &t,
        "clang",
        &flags,
        "get.ll",
        r#"
@callback = external global ptr, align 8
define i32 @invoke() {
    %target = load ptr, ptr @callback, align 8
    %answer = call i32 %target()
    ret i32 %answer
}
"#,
    );
    let library = t.path("libcallbacks.so");
    output_ok(
        Command::new(bald_bfd_executable())
            .arg("-plugin")
            .arg(plugin)
            .args(["--plugin-opt=thinlto", "-shared", "-soname", "libcallbacks.so", "-o"])
            .arg(&library)
            .args([provider, caller]),
        "LLVMgold ThinLTO shared link",
    );
    let symbols = readelf_stdout(&["--dyn-syms", "-W"], &library);
    for name in ["callback", "implementation"] {
        assert!(
            symbols.lines().any(|line| {
                let columns: Vec<_> = line.split_whitespace().collect();
                columns.get(7) == Some(&name) && columns[6] != "UND"
            }),
            "{symbols}"
        );
    }
    let main = compile_with(
        &t,
        "cc",
        &[],
        "main.c",
        r#"
void install(void);
int invoke(void);
int main(void) { install(); return invoke() != 42; }
"#,
    );
    let exe = t.path("run-thin");
    output_ok(with_bald("cc", &t).arg(main).arg(library).arg("-o").arg(&exe), "link ThinLTO consumer");
    output_ok(Command::new(exe).env("LD_LIBRARY_PATH", t.dir.path()), "run ThinLTO consumer");
}

#[test]
fn llvmgold_strong_data_replaces_a_weak_alias() {
    // llvm/test/tools/gold/X86/alias.ll.
    let Some(plugin) = llvmgold() else { return };
    let t = TestDir::new();
    let weak = lto_object(&t, "weak.ll", "@fallback = global i32 17\n@chosen = weak alias i32, ptr @fallback");
    let strong = lto_object(&t, "strong.ll", "@chosen = global i32 29");
    let ir = emit_llvm(&t, &plugin, &[&strong, &weak]);
    assert!(ir.contains("@chosen = global i32 29"), "{ir}");
    assert!(ir.contains("@fallback = global i32 17"), "{ir}");
    assert!(!ir.contains("alias i32"), "{ir}");
}

#[test]
fn llvmgold_native_definition_stays_a_declaration_in_emitted_ir() {
    // llvm/test/tools/gold/X86/drop-linkage.ll.
    let Some(plugin) = llvmgold() else { return };
    let t = TestDir::new();
    let native = compile_with(&t, "cc", &["-fPIC"], "native.c", "int native_answer(void) { return 42; }");
    let ir = lto_object(
        &t,
        "caller.ll",
        r#"
declare i32 @native_answer()
define i32 @entry() {
    %answer = call i32 @native_answer()
    ret i32 %answer
}
"#,
    );
    let linked = emit_llvm(&t, &plugin, &[&native, &ir]);
    assert!(linked.contains("declare i32 @native_answer()"), "{linked}");
    assert!(linked.contains("call i32 @native_answer()"), "{linked}");
}
