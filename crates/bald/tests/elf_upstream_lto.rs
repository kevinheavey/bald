//! Link-time optimization regressions from LLVM's tools/gold and GCC's gcc.dg/lto.

#![cfg(all(target_os = "linux", target_arch = "x86_64"))]

use bald_test_support_base::elf_core::{TestDir, output_ok};
use bald_test_support_base::elf_tools::readelf_stdout;
use bald_test_support_base::{bald_as, bald_bfd_executable};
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

fn emit_llvm(t: &TestDir, plugin: &Path, inputs: &[&Path], options: &[&str]) -> String {
    let bitcode = t.path("linked.bc");
    output_ok(
        Command::new(bald_bfd_executable())
            .arg("-plugin")
            .arg(plugin)
            .args(["--plugin-opt=emit-llvm", "-shared", "-o"])
            .arg(&bitcode)
            .args(options)
            .args(inputs),
        "LLVMgold emit-llvm link",
    );
    ir_text(&bitcode)
}

fn ir_text(bitcode: &Path) -> String {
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
        let ir = emit_llvm(&t, &plugin, &inputs, &[]);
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
    let ir = emit_llvm(&t, &plugin, &[&object], &[]);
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
    let ir = emit_llvm(&t, &plugin, &[&strong, &weak], &[]);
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
    let linked = emit_llvm(&t, &plugin, &[&native, &ir], &[]);
    assert!(linked.contains("declare i32 @native_answer()"), "{linked}");
    assert!(linked.contains("call i32 @native_answer()"), "{linked}");
}

#[test]
fn binutils_lto_drops_a_hidden_reference_optimized_out_by_the_plugin() {
    // ld-plugin LTO 8, where a const call becomes dead only during LTO.
    if !gcc_lto_available() {
        return;
    }
    let t = TestDir::new();
    let native = compile_with(
        &t,
        "gcc",
        &["-O2"],
        "native.c",
        r#"
void submit(char);
static int result;
void record(int value) { result = value; }
int main(void) { submit(42); return result != 42; }
"#,
    );
    let ir = compile_with(
        &t,
        "gcc",
        &["-flto", "-O2"],
        "ir.c",
        r#"
int unavailable(void) __attribute__((const, visibility("hidden")));
void record(int);
void submit(char value) {
    int result;
    if (unavailable())
        result = value;
    else
        result = value;
    record(result);
}
"#,
    );
    let exe = t.path("dead-call");
    output_ok(
        with_bald("gcc", &t).args(["-flto", "-O2"]).args([ir, native]).arg("-o").arg(&exe),
        "link LTO with an eliminated hidden reference",
    );
    assert!(!readelf_stdout(&["-Ws"], &exe).contains("unavailable"));
    output_ok(&mut Command::new(exe), "run mixed native and LTO result");
}

#[test]
fn binutils_lto_extracts_the_entry_and_its_dependencies_from_an_ir_archive() {
    // ld-plugin LTO 11 puts main and both of its callees in one IR archive.
    if !gcc_lto_available() {
        return;
    }
    let t = TestDir::new();
    let flags = ["-flto", "-O1"];
    let entry = compile_with(
        &t,
        "gcc",
        &flags,
        "entry.c",
        r#"
int plus(void), multiply(void);
int main(void) { return plus() != 17 || multiply() != 25; }
"#,
    );
    let plus = compile_with(&t, "gcc", &flags, "plus.c", "int plus(void) { return 17; }");
    let multiply = compile_with(&t, "gcc", &flags, "multiply.c", "int multiply(void) { return 25; }");
    let archive = t.path("libentry.a");
    output_ok(Command::new("gcc-ar").arg("rcs").arg(&archive).args([plus, multiply, entry]), "index an IR archive");
    let exe = t.path("from-archive");
    output_ok(with_bald("gcc", &t).args(flags).arg(archive).arg("-o").arg(&exe), "link from an IR archive");
    output_ok(&mut Command::new(exe), "run the archived entry point");
}

#[test]
fn binutils_lto_resolves_a_native_archive_between_ir_objects() {
    // ld-plugin LTO 13 interleaves a native archive with two IR files.
    if !gcc_lto_available() {
        return;
    }
    let mut t = TestDir::new();
    let flags = ["-flto", "-O2"];
    let entry = compile_with(
        &t,
        "gcc",
        &flags,
        "entry.c",
        r#"
int native_answer(void), ir_answer(void);
int main(void) { return native_answer() != 17 || ir_answer() != 25; }
"#,
    );
    let ir = compile_with(&t, "gcc", &flags, "ir.c", "int ir_answer(void) { return 25; }");
    let native = t.obj("native.c", "int native_answer(void) { return 17; }", &["-O2"]);
    let archive = t.archive("libnative.a", &[&native], "crs");
    let exe = t.path("interleaved");
    output_ok(
        with_bald("gcc", &t).args(flags).args([entry, archive, ir]).arg("-o").arg(&exe),
        "link LTO with an interleaved native archive",
    );
    output_ok(&mut Command::new(exe), "run mixed archive and LTO result");
}

#[test]
fn binutils_lto_handles_whole_archive_before_a_reference_from_ir() {
    // ld-plugin LTO 14 places --whole-archive before the second IR consumer.
    if !gcc_lto_available() {
        return;
    }
    let t = TestDir::new();
    let flags = ["-flto", "-O2"];
    let entry = compile_with(
        &t,
        "gcc",
        &flags,
        "entry.c",
        r#"
extern int result;
void set_result(void);
int main(void) { set_result(); return result != 42; }
"#,
    );
    let late = compile_with(
        &t,
        "gcc",
        &flags,
        "late.c",
        r#"
extern int result;
int provider(void);
void set_result(void) { result = provider(); }
"#,
    );
    let provider = compile_with(&t, "gcc", &flags, "provider.c", "int result; int provider(void) { return 42; }");
    let archive = t.path("libprovider.a");
    output_ok(Command::new("gcc-ar").arg("rcs").arg(&archive).arg(provider), "index whole-archive LTO fixture");
    let exe = t.path("whole");
    output_ok(
        with_bald("gcc", &t)
            .args(flags)
            .arg(entry)
            .arg("-Wl,--whole-archive")
            .arg(archive)
            .arg("-Wl,--no-whole-archive")
            .arg(late)
            .arg("-o")
            .arg(&exe),
        "link LTO with a whole archive before its consumer",
    );
    output_ok(&mut Command::new(exe), "run result of whole-archive LTO");
}

#[test]
fn gcc_lto_keeps_module_local_weakrefs_distinct() {
    // gcc.dg/lto/attr-weakref-1 gives the same static alias name to weak
    // references to two different definitions in different input modules.
    if !gcc_lto_available() {
        return;
    }
    let t = TestDir::new();
    let flags = ["-flto", "-O2"];
    let first = compile_with(
        &t,
        "gcc",
        &flags,
        "first.c",
        r#"
extern void record_first(void);
static void alias(void) __attribute__((weakref("record_first")));
void first(void) { alias(); }
"#,
    );
    let second = compile_with(
        &t,
        "gcc",
        &flags,
        "second.c",
        r#"
extern void record_second(void);
static void alias(void) __attribute__((weakref("record_second")));
void second(void) { alias(); }
"#,
    );
    let main = compile_with(
        &t,
        "gcc",
        &flags,
        "main.c",
        r#"
void first(void), second(void);
static int seen;
void record_first(void) { seen = 10 * seen + 1; }
void record_second(void) { seen = 10 * seen + 2; }
int main(void) { first(); second(); return seen != 12; }
"#,
    );
    let exe = t.path("weakrefs");
    output_ok(
        with_bald("gcc", &t).args(flags).args([first, second, main]).arg("-o").arg(&exe),
        "link private weakrefs",
    );
    output_ok(&mut Command::new(exe), "run private weakrefs");
}

#[test]
fn gcc_lto_weak_definition_yields_to_native_code_in_both_orders() {
    // gcc.dg/lto/attr-weakref-2 mixes IR weak definitions with one strong
    // native definition. Keep the weak function out of IPA so the check
    // observes the selected linkage when GCC optimizes the caller.
    if !gcc_lto_available() {
        return;
    }
    let t = TestDir::new();
    let flags = ["-flto", "-O2"];
    let ir = compile_with(
        &t,
        "gcc",
        &flags,
        "weak.c",
        r#"
__attribute__((weak, noipa)) int chosen(void) { return 17; }
__attribute__((weak)) int other(void) { return 31; }
"#,
    );
    let native = compile_with(&t, "gcc", &["-O2", "-fno-lto"], "strong.c", "int chosen(void) { return 42; }");
    let main = compile_with(
        &t,
        "gcc",
        &flags,
        "main.c",
        "int chosen(void), other(void); int main(void) { return chosen() != 42 || other() != 31; }",
    );
    for inputs in [[&ir, &native, &main], [&native, &ir, &main]] {
        let exe = t.path("strong-native");
        output_ok(with_bald("gcc", &t).args(flags).args(inputs).arg("-o").arg(&exe), "link native override");
        output_ok(&mut Command::new(exe), "run native override");
    }
}

#[test]
fn gcc_lto_preserves_noreturn_across_one_to_one_partitions() {
    // gcc.dg/lto/noreturn-1 defines the property only in the provider TU.
    if !gcc_lto_available() {
        return;
    }
    let t = TestDir::new();
    let flags = ["-flto", "-O2", "-flto-partition=1to1"];
    let provider = compile_with(
        &t,
        "gcc",
        &flags,
        "terminate.c",
        r#"
#include <stdlib.h>
__attribute__((noreturn)) int terminate(int status) { exit(status); }
"#,
    );
    let main = compile_with(&t, "gcc", &flags, "main.c", "int terminate(int); int main(void) { return terminate(0); }");
    let exe = t.path("partitioned-exit");
    output_ok(with_bald("gcc", &t).args(flags).args([main, provider]).arg("-o").arg(&exe), "link noreturn definition");
    output_ok(&mut Command::new(exe), "run noreturn definition");
}

#[test]
fn llvmgold_version_script_internalizes_only_the_local_definition() {
    // llvm/test/tools/gold/X86/linker-script.ll.
    let Some(plugin) = llvmgold() else { return };
    let t = TestDir::new();
    std::fs::write(t.path("exports.map"), "ABI { global: public_entry; local: *; };").unwrap();
    let object = lto_object(
        &t,
        "visibility.ll",
        r#"
define void @public_entry() {
    call void @private_entry()
    ret void
}
define void @private_entry() { ret void }
"#,
    );
    let script = format!("--version-script={}", t.path("exports.map").display());
    let ir = emit_llvm(&t, &plugin, &[&object], &[&script]);
    assert!(ir.contains("define void @public_entry()"), "{ir}");
    assert!(ir.contains("define internal void @private_entry()"), "{ir}");
}

#[test]
fn llvmgold_resolves_an_ir_reference_to_an_alias_in_both_orders() {
    // llvm/test/tools/gold/X86/resolve-to-alias.ll.
    let Some(plugin) = llvmgold() else { return };
    let t = TestDir::new();
    let caller = lto_object(
        &t,
        "caller.ll",
        r#"
declare i32 @alternate()
define i32 @entry() {
    %answer = call i32 @alternate()
    ret i32 %answer
}
"#,
    );
    let provider = lto_object(
        &t,
        "provider.ll",
        r#"
@alternate = alias i32 (), ptr @implementation
define i32 @implementation() { ret i32 43 }
"#,
    );
    for inputs in [[caller.as_path(), provider.as_path()], [provider.as_path(), caller.as_path()]] {
        let ir = emit_llvm(&t, &plugin, &inputs, &[]);
        assert!(ir.contains("@alternate = alias i32 (), ptr @implementation"), "{ir}");
        assert!(ir.contains("call i32 @alternate()"), "{ir}");
        assert!(ir.contains("define i32 @implementation()"), "{ir}");
    }
}

#[test]
fn llvmgold_keeps_the_common_definition_when_a_lazy_module_is_unselected() {
    // llvm/test/tools/gold/X86/start-lib-common.ll.
    let Some(plugin) = llvmgold() else { return };
    let t = TestDir::new();
    let eager = lto_object(&t, "eager.ll", "@shared_value = common global i32 0, align 4");
    let lazy = lto_object(&t, "lazy.ll", "@shared_value = common global i64 0, align 8\n@lazy_only = global i32 1");
    let bitcode = t.path("common.bc");
    output_ok(
        Command::new(bald_as(t.dir.path(), "ld.gold"))
            .arg("-plugin")
            .arg(plugin)
            .args(["-m", "elf_x86_64", "--plugin-opt=emit-llvm", "-shared", "-o"])
            .arg(&bitcode)
            .arg(eager)
            .arg("--start-lib")
            .arg(lazy)
            .arg("--end-lib"),
        "link eager and unselected LLVMgold bitcode",
    );
    let ir = ir_text(&bitcode);
    assert!(ir.contains("@shared_value = common global i32 0, align 4"), "{ir}");
    assert!(!ir.contains("@lazy_only"), "{ir}");
}

#[test]
fn llvmgold_preserves_an_assembly_weak_undefined_symbol() {
    // llvm/test/tools/gold/X86/asm_undefined.ll.
    let Some(plugin) = llvmgold() else { return };
    let t = TestDir::new();
    let object = lto_object(
        &t,
        "weak.ll",
        r#"
module asm ".weak optional_hook"
declare void @optional_hook()
define void @invoke() {
    call void @optional_hook()
    ret void
}
"#,
    );
    let shared = t.path("weak.so");
    output_ok(
        Command::new(bald_bfd_executable()).arg("-plugin").arg(plugin).args(["-shared", "-o"]).arg(&shared).arg(object),
        "link module-level weak assembly directive",
    );
    let symbols = readelf_stdout(&["--dyn-syms", "-W"], &shared);
    assert!(
        symbols.lines().any(|line| {
            let fields: Vec<_> = line.split_whitespace().collect();
            fields.get(7) == Some(&"optional_hook") && fields[4] == "WEAK" && fields[6] == "UND"
        }),
        "{symbols}"
    );
}
