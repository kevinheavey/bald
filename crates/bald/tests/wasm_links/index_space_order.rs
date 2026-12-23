use crate::support::{compile, imports, link_both, names, setup_with, symbol_labels};
use bald_test_support_drivers::CheckedCommand;
use bald_test_support_drivers::write_fixture;
use bald_test_support_wasm_reader::section;
use std::path::{Path, PathBuf};
use std::process::Command;

/// A scratch directory and whether the external tools the tests need exist.
fn setup() -> Option<tempfile::TempDir> {
    setup_with(&["clang", "llvm-ar", "llvm-mc"])
}

/// Assembles wasm32 `source` into `dir/name.o`.
fn assemble(dir: &Path, name: &str, source: &str) -> PathBuf {
    let s = write_fixture(dir.join(format!("{name}.s")), source);
    let object = dir.join(format!("{name}.o"));
    Command::new("llvm-mc")
        .args(["-triple=wasm32-unknown-unknown", "-filetype=obj", "-mattr=+reference-types"])
        .input_output(&s, &object)
        .checked_output();
    object
}

/// The names in the `linking` section's symbol table, in order (unnamed
/// symbols as an empty string, section symbols as `section`).
fn linking_symbols(module: &[u8]) -> Vec<String> {
    symbol_labels(&section(module, 0, "linking"), |_, _, name| name.unwrap_or_default())
}

/// wasm-ld 23 numbers the functions it synthesizes (`__wasm_call_ctors`,
/// `__wasm_init_memory`, `__wasm_apply_data_relocs`, the trap stubs of weak and
/// ignored undefined functions) before every input function: its
/// `Writer::assignIndexes` adds `ctx.syntheticFunctions` first. This holds in
/// executables, shared-memory output, PIE and shared libraries, with and
/// without garbage collection. Only command export wrappers come last in
/// wasm-ld too.
#[test]
fn linker_functions_are_numbered_before_input_functions() {
    let Some(temp) = setup() else { return };
    let dir = temp.path();
    let object = compile(
        dir,
        "init",
        "int counter;\n\
         int data[4] = {1, 2, 3, 4};\n\
         __attribute__((constructor)) static void init(void) { counter = 7; }\n\
         extern void maybe(void) __attribute__((weak));\n\
         int run(void) { if (maybe) maybe(); return counter + data[2]; }\n",
        &["-O1", "-matomics", "-mbulk-memory"],
    );
    let (reference, bald) =
        link_both(dir, &["--no-entry", "--export=run", "--shared-memory", "--max-memory=131072"], &[object]);
    let expected = names(&reference, 1);
    let position = |name: &str| expected.iter().position(|n| n == name).unwrap();
    assert!(position("undefined_weak:maybe") < position("run"), "{expected:?}");
    assert!(position("__wasm_init_memory") < position("run"), "{expected:?}");
    assert_eq!(names(&bald, 1), expected);
}

/// `-u __wasm_call_ctors` tells wasm-ld 23 that the program runs its own
/// constructors, as code that names the function does: it then wraps no
/// exports in calls of them, and looks for no `__wasm_call_dtors`.
#[test]
fn undefined_constructors_leave_exports_unwrapped() {
    let Some(temp) = setup() else { return };
    let dir = temp.path();
    let main = compile(
        dir,
        "main",
        "volatile int seen;\n\
         __attribute__((constructor)) static void init(void) { seen += 7; }\n\
         int get(void) { return seen; }\n",
        &["-O1"],
    );
    let dtors = compile(dir, "dtors", "void __wasm_call_dtors(void) {}\n", &["-O1"]);
    let archive = dir.join("libdtors.a");
    Command::new("llvm-ar").arg("rc").arg(&archive).arg(&dtors).checked_output();
    let inputs = [main, archive];
    for (options, wrapped) in [(&[][..], true), (&["-u", "__wasm_call_ctors"][..], false)] {
        let options = [&["--no-entry", "--export=get"], options].concat();
        let (reference, bald) = link_both(dir, &options, &inputs);
        let expected = names(&reference, 1);
        assert_eq!(expected.iter().any(|name| name == "get.command_export"), wrapped, "{expected:?}");
        assert_eq!(expected.iter().any(|name| name == "__wasm_call_dtors"), wrapped, "{expected:?}");
        assert_eq!(names(&bald, 1), expected, "{options:?}");
    }
}

/// When a function is called with a signature other than its definition's,
/// wasm-ld 23 sends the mismatched callers to a `signature_mismatch:NAME` trap
/// stub, a synthetic function numbered before the input functions (as all of
/// `ctx.syntheticFunctions`), so its type is registered first too. Separate
/// from the constructor/init functions above: the stub is placed by the
/// object's own function list, not after it.
#[test]
fn signature_mismatch_stubs_are_numbered_before_input_functions() {
    let Some(temp) = setup() else { return };
    let dir = temp.path();
    let caller = assemble(
        dir,
        "caller",
        ".functype target (i32) -> (i32)\n\
         .globl caller1\n\
         caller1:\n\
         \x20 .functype caller1 () -> (i32)\n\
         \x20 i32.const 1\n\
         \x20 call target\n\
         \x20 end_function\n",
    );
    let definition = assemble(
        dir,
        "definition",
        ".globl target\n\
         target:\n\
         \x20 .functype target (i64, i64) -> (i64)\n\
         \x20 local.get 0\n\
         \x20 end_function\n\
         .globl caller2\n\
         caller2:\n\
         \x20 .functype caller2 () -> (i64)\n\
         \x20 i64.const 1\n\
         \x20 i64.const 2\n\
         \x20 call target\n\
         \x20 end_function\n",
    );
    let (reference, bald) =
        link_both(dir, &["--no-entry", "--export=caller1", "--export=caller2"], &[caller, definition]);
    let expected = names(&reference, 1);
    assert_eq!(expected.first().map(String::as_str), Some("signature_mismatch:target"), "{expected:?}");
    assert_eq!(names(&bald, 1), expected);
    assert_eq!(section(&bald, 1, ""), section(&reference, 1, ""), "type section");
}

/// wasm-ld 23 orders a shared library's `GOT.mem`/`GOT.func` imports by the
/// first relocation that needs each entry, scanning each input's functions and
/// then its data (`scanRelocations` calls `ImportSection::addGOTEntry`).
#[test]
fn shared_library_got_imports_follow_first_reference() {
    let Some(temp) = setup() else { return };
    let dir = temp.path();
    let object = compile(
        dir,
        "got",
        "extern int ea, eb;\n\
         int da = 1, db = 2;\n\
         int f1(void) { return da; }\n\
         int f2(void) { return ea; }\n\
         int f3(void) { return db; }\n\
         int f4(void) { return eb; }\n",
        &["-O1", "-fPIC", "-fvisibility=default"],
    );
    let (reference, bald) =
        link_both(dir, &["--experimental-pic", "--shared", "--unresolved-symbols=import-dynamic"], &[object]);
    let got = |module: &[u8]| -> Vec<String> {
        imports(module).into_iter().filter(|import| import.starts_with("GOT.")).collect()
    };
    let expected = got(&reference);
    assert_eq!(expected, ["GOT.mem.da", "GOT.mem.ea", "GOT.mem.db", "GOT.mem.eb"]);
    assert_eq!(got(&bald), expected);
}

/// In PIC output (shared libraries and PIE) wasm-ld 23 imports
/// `env.__stack_pointer` before `env.__memory_base` and `env.__table_base`:
/// they are undefined synthetic symbols created in that order, and imports
/// follow symbol-table order.
#[test]
fn pic_stack_pointer_import_precedes_memory_and_table_bases() {
    let Some(temp) = setup() else { return };
    let dir = temp.path();
    let object = compile(
        dir,
        "stack",
        "void use(int *);\n\
         int stacky(void) { int local[4] = {0}; use(local); return local[1]; }\n\
         static int values[3] = {1, 2, 3};\n\
         int *address(void) { return &values[1]; }\n",
        &["-O1", "-fPIC", "-fvisibility=default"],
    );
    let (reference, bald) =
        link_both(dir, &["--experimental-pic", "--shared", "--unresolved-symbols=import-dynamic"], &[object]);
    let env = |module: &[u8]| -> Vec<String> {
        imports(module).into_iter().filter(|import| import.starts_with("env.__")).collect()
    };
    let expected = env(&reference);
    assert_eq!(expected, ["env.__stack_pointer", "env.__memory_base", "env.__table_base"]);
    assert_eq!(env(&bald), expected);
}

/// wasm-ld 23 defines its synthetic globals in creation order:
/// `__stack_pointer`, then (with shared memory) `__tls_base`, `__tls_size`,
/// `__tls_align`, then the optional ones (`__memory_base`, `__table_base`, and
/// without shared memory `__tls_base`).
#[test]
fn synthetic_globals_follow_wasm_ld_creation_order() {
    let Some(temp) = setup() else { return };
    let dir = temp.path();
    let object = compile(
        dir,
        "tls",
        "_Thread_local int value = 3;\n\
         void use(int *);\n\
         int reader(void) { return value; }\n\
         int stacky(void) { int local[4] = {0}; use(local); return local[1]; }\n",
        &["-O1", "-matomics", "-mbulk-memory"],
    );
    let (reference, bald) =
        link_both(dir, &["--no-entry", "--export=reader", "--export=stacky", "--allow-undefined"], &[object]);
    let expected = names(&reference, 7);
    assert_eq!(expected, ["__stack_pointer", "__tls_base"]);
    assert_eq!(names(&bald, 7), expected);
}

/// When the inputs use explicit table symbols (no MVP object pins the function
/// table to index 0), wasm-ld 23 numbers the tables the inputs define first and
/// the linker's `__indirect_function_table` after them (`ctx.syntheticTables`
/// follow the input tables in `assignIndexes`).
#[test]
fn input_tables_precede_the_indirect_function_table() {
    let Some(temp) = setup() else { return };
    let dir = temp.path();
    let object = assemble(
        dir,
        "tables",
        ".tabletype mytab, externref\n\
         .globl mytab\n\
         mytab:\n\
         .globl fn\n\
         fn:\n\
         \x20 .functype fn () -> ()\n\
         \x20 end_function\n\
         .globl _start\n\
         _start:\n\
         \x20 .functype _start () -> (i32)\n\
         \x20 i32.const fn\n\
         \x20 i32.const 0\n\
         \x20 table.get mytab\n\
         \x20 drop\n\
         \x20 end_function\n",
    );
    let (reference, bald) = link_both(dir, &["--export-table"], &[object]);
    let expected = section(&reference, 4, "");
    // Two tables: externref (0x6f) first, then funcref (0x70).
    assert_eq!(expected.get(..2), Some(&[2, 0x6f][..]), "{expected:02x?}");
    assert_eq!(section(&bald, 4, ""), expected, "table section");
}

/// wasm-ld 23 registers output types in this order: the types each input's
/// `call_indirect`s name, imports, then the functions' signatures in index
/// order. Command export wrappers (`run.command_export`) are added after the
/// input functions, so their (shared) signature is registered there.
#[test]
fn command_export_wrapper_types_follow_input_function_types() {
    let Some(temp) = setup() else { return };
    let dir = temp.path();
    let object = assemble(
        dir,
        "wrapper",
        ".section .text.ctor,\"\",@\n\
         ctor:\n\
         \x20 .functype ctor () -> ()\n\
         \x20 end_function\n\
         .section .text.helper,\"\",@\n\
         .globl helper\n\
         helper:\n\
         \x20 .functype helper (i32, i32) -> (i32)\n\
         \x20 local.get 0\n\
         \x20 end_function\n\
         .section .text.run,\"\",@\n\
         .globl run\n\
         .export_name run, run\n\
         run:\n\
         \x20 .functype run () -> (i64)\n\
         \x20 i32.const 1\n\
         \x20 i32.const 2\n\
         \x20 call helper\n\
         \x20 i64.extend_i32_u\n\
         \x20 end_function\n\
         .section .init_array,\"\",@\n\
         .p2align 2\n\
         .int32 ctor\n",
    );
    let (reference, bald) = link_both(dir, &["--no-entry"], &[object]);
    assert!(names(&reference, 1).iter().any(|n| n == "run.command_export"));
    // () -> (), (i32, i32) -> i32, () -> i64.
    let expected = section(&reference, 1, "");
    assert_eq!(expected, [3, 0x60, 0, 0, 0x60, 2, 0x7f, 0x7f, 1, 0x7f, 0x60, 0, 1, 0x7e]);
    assert_eq!(section(&bald, 1, ""), expected, "type section");
}

/// wasm-ld 23 makes command export wrappers in its symbol table's order, as
/// it lists the exports, not in the order of their export names.
#[test]
fn command_export_wrappers_follow_symbol_order() {
    let Some(temp) = setup() else { return };
    let dir = temp.path();
    let object = compile(
        dir,
        "wrappers",
        "static volatile int base; __attribute__((constructor)) static void init(void) { base = 10; } \
         __attribute__((export_name(\"zz\"))) int zz(int x) { return base + x; } \
         __attribute__((export_name(\"aa\"))) int aa(int x) { return base * x; }",
        &["-O1"],
    );
    let (reference, bald) = link_both(dir, &["--no-entry"], &[object]);
    let wrappers: Vec<_> = names(&reference, 1).into_iter().filter(|n| n.ends_with(".command_export")).collect();
    assert_eq!(wrappers, ["zz.command_export", "aa.command_export"]);
    assert_eq!(bald, reference);
}

/// wasm-ld 23 lists a function's export where its name was first met, even
/// when that was a call of another signature that now goes to a trap stub.
#[test]
fn exports_follow_a_mismatched_first_call() {
    let Some(temp) = setup() else { return };
    let dir = temp.path();
    let caller = compile(dir, "caller", "int f(long long); int uc(void) { return f(1); }", &["-O1"]);
    let other = compile(dir, "other", "int g(int x) { return x * 3; }", &["-O1"]);
    let definition = compile(dir, "definition", "int f(int x) { return x + 1; }", &["-O1"]);
    let (reference, bald) = link_both(dir, &["--no-entry", "--export-all"], &[caller, other, definition]);
    let exports = bald_test_support_wasm_reader::export_names(&reference);
    let position = |name: &str| exports.iter().position(|e| e == name).unwrap();
    assert!(position("f") < position("g"), "{exports:?}");
    assert_eq!(bald, reference);
}

/// For an object without table symbols (Clang 18 and older) that takes a
/// function's address, wasm-ld 23 adds `__indirect_function_table` to its
/// symbol table while reading that object, so in `--emit-relocs` output the
/// table symbol follows that object's symbols and precedes those of later
/// inputs.
#[test]
fn emit_relocs_legacy_table_symbol_follows_first_legacy_object() {
    let Some(temp) = setup() else { return };
    let dir = temp.path();
    let first = compile(
        dir,
        "first",
        "extern int ext(int);\n\
         int gv = 3; static int sv = 4;\n\
         static int helper(int a) { return a * sv; }\n\
         int (*fp)(int) = helper;\n\
         int e1(int a) { return ext(a) + helper(a) + gv; }\n\
         void _start(void) { e1(1); }\n",
        &["-O0"],
    );
    let second = compile(dir, "second", "int gv2 = 8;\nint ext(int a) { return a + gv2; }\n", &["-O0"]);
    let (reference, bald) = link_both(dir, &["--emit-relocs"], &[first, second]);
    let expected = linking_symbols(&reference);
    let table = expected.iter().position(|s| s == "__indirect_function_table").unwrap();
    let gv2 = expected.iter().position(|s| s == "gv2").unwrap();
    assert!(table < gv2, "{expected:?}");
    assert_eq!(linking_symbols(&bald), expected);
}

/// wasm-ld 23 writes a relocatable (`-r`) output's symbol table as it does for
/// `--emit-relocs`: the global symbols in symbol-table order (the order the
/// inputs first name them, defined or not), then every input's local symbols.
/// (The `--emit-relocs` writer already lists locals last; this is the separate
/// `bald-wasm-partial-*` path.)
#[test]
fn relocatable_symbol_table_lists_globals_then_locals() {
    let Some(temp) = setup() else { return };
    let dir = temp.path();
    let first = compile(
        dir,
        "first",
        "extern int ext(void);\n\
         static int helper(void) { return 2; }\n\
         int first(void) { return helper() + ext(); }\n",
        &["-O0"],
    );
    let second = compile(
        dir,
        "second",
        "static int local_two(void) { return 3; }\n\
         int ext(void) { return local_two(); }\n",
        &["-O0"],
    );
    let (reference, bald) = link_both(dir, &["-r"], &[first, second]);
    let named = |module: &[u8]| -> Vec<String> {
        linking_symbols(module)
            .into_iter()
            .filter(|s| !s.is_empty() && s != "section" && s != "__indirect_function_table")
            .collect()
    };
    let expected = named(&reference);
    assert_eq!(expected.iter().rev().take(2).collect::<Vec<_>>(), ["local_two", "helper"], "{expected:?}");
    assert_eq!(named(&bald), expected);
}

/// Synthetic traps retain creation order when signature recovery and weak
/// references coexist with the always-retained no-GC constructor dispatcher.
#[test]
fn constructor_signature_and_weak_stubs_share_synthetic_creation_order() {
    let Some(temp) = setup() else { return };
    let dir = temp.path();
    let caller = assemble(
        dir,
        "mixed-caller",
        ".functype target (i32) -> (i32)\n.functype maybe () -> ()\n.weak maybe\n.globl caller\ncaller:\n .functype caller () -> (i32)\n call maybe\n i32.const 1\n call target\n end_function\n",
    );
    let target = assemble(
        dir,
        "mixed-target",
        ".globl target\ntarget:\n .functype target (i64, i64) -> (i64)\n local.get 0\n end_function\n",
    );
    for extra in [vec![], vec!["--compress-relocations", "--strip-debug"]] {
        let mut flags = vec!["--no-entry", "--export=caller", "--no-gc-sections"];
        flags.extend(extra);
        let (reference, bald) = link_both(dir, &flags, &[caller.clone(), target.clone()]);
        assert_eq!(names(&bald, 1), names(&reference, 1));
        assert_eq!(section(&bald, 1, ""), section(&reference, 1, ""), "type section");
    }
}

/// The startup functions match wasm-ld's byte for byte: PIC output keeps the
/// memory flag's address in a local, initializing the TLS block sets
/// `__tls_base`, segment addresses add `__memory_base` after the offset,
/// internal GOT entries are set in global order, and wasm64 data relocations
/// store with wasm-ld's alignment hint.
#[test]
fn startup_code_matches_wasm_ld() {
    let Some(temp) = setup() else { return };
    let dir = temp.path();
    let source = "_Thread_local int t = 7; _Thread_local int tz; int z[100]; int d[4] = {1, 2, 3, 4}; \
                  int *p = &d[1]; int *q = &z[3]; int get(int i) { return z[i] + d[i] + t + tz + *p + *q; }";
    let threads = ["-fPIC", "-matomics", "-mbulk-memory"];
    let pic = compile(dir, "startup_pic", source, &threads);
    let exe = compile(dir, "startup_exe", source, &threads[1..]);
    let plain = compile(
        dir,
        "startup_plain",
        "int z[100]; int d[4] = {1, 2, 3, 4}; int *p = &d[1]; \
                         int get(int i) { return z[i] + d[i] + *p; }",
        &["-fPIC"],
    );
    let wide = compile(
        dir,
        "startup_wide",
        "int d[4] = {1, 2, 3, 4}; int *p = &d[1]; int get(void) { return *p; }",
        &["--target=wasm64-unknown-unknown", "-fPIC"],
    );
    let shared = ["--shared-memory", "--import-memory", "--max-memory=1310720"];
    let pie = ["--pie", "--experimental-pic", "--no-entry", "--export=get"];
    let cases: [(Vec<&str>, &PathBuf); 5] = [
        ([&pie[..], &shared].concat(), &pic),
        ([&["--no-entry", "--export=get"][..], &shared].concat(), &exe),
        ([&pie[..], &["--import-memory"]].concat(), &plain),
        ([&pie[..], &["--import-memory", "--export-dynamic"]].concat(), &plain),
        ([&["-mwasm64"][..], &pie, &["--import-memory"]].concat(), &wide),
    ];
    for (i, (args, object)) in cases.into_iter().enumerate() {
        let case = dir.join(format!("case{i}"));
        std::fs::create_dir_all(&case).unwrap();
        let (reference, bald) = link_both(&case, &args, std::slice::from_ref(object));
        assert!(bald == reference, "{args:?}");
    }
}

#[test]
fn shared_data_words_and_bss_only_segments_match_wasm_ld() {
    let Some(temp) = setup() else { return };
    let dir = temp.path();
    // The static word for a preemptible data symbol holds its link-time
    // address, which __wasm_apply_data_relocs then rewrites.
    let words = compile(
        dir,
        "words",
        "int d[4] = {1, 2, 3, 4}; int *p = &d[1]; \
                        __attribute__((used)) int get(void) { return *p; }",
        &["-fPIC", "-fvisibility=default"],
    );
    // __wasm_init_memory clears all the data there is: no data section.
    let zeros = compile(
        dir,
        "zeros",
        "int g[10]; __attribute__((used)) int w(int i) { return g[i]; }",
        &["-fPIC", "-mbulk-memory"],
    );
    let shared = ["--shared", "--experimental-pic"];
    let pie = ["--pie", "--experimental-pic", "--no-entry", "--import-memory"];
    let cases: [(&[&str], &PathBuf); 4] = [(&shared, &words), (&shared, &zeros), (&pie, &words), (&pie, &zeros)];
    for (i, (args, object)) in cases.into_iter().enumerate() {
        let case = dir.join(format!("case{i}"));
        std::fs::create_dir_all(&case).unwrap();
        let (reference, bald) = link_both(&case, args, std::slice::from_ref(object));
        assert!(bald == reference, "{args:?} {object:?}");
    }
}

#[test]
fn thread_local_exports_and_init_tls_match_wasm_ld() {
    let Some(temp) = setup() else { return };
    let dir = temp.path();
    // dylink.0 lists thread-local exports in export order with each symbol's
    // own flags (here no-strip and weak), and __wasm_init_tls copies the one
    // template to the TLS base itself.
    let source = "__attribute__((used)) _Thread_local int t_used = 1; \
                  __attribute__((weak)) _Thread_local int t_weak = 3; _Thread_local int t_plain = 5; \
                  int get(void) { return t_used + t_weak + t_plain; }";
    let flags = ["-fPIC", "-fvisibility=default", "-matomics", "-mbulk-memory"];
    let object = compile(dir, "tls_exports", source, &flags);
    let threads = ["--shared-memory", "--max-memory=131072"];
    let cases: [Vec<&str>; 3] = [
        [&["--shared", "--experimental-pic"][..], &threads].concat(),
        [&["--shared", "--experimental-pic", "--export-all"][..], &threads].concat(),
        [&["--pie", "--experimental-pic", "--no-entry", "--import-memory", "--export-dynamic"][..], &threads].concat(),
    ];
    for (i, args) in cases.into_iter().enumerate() {
        let case = dir.join(format!("case{i}"));
        std::fs::create_dir_all(&case).unwrap();
        let (reference, bald) = link_both(&case, &args, std::slice::from_ref(&object));
        assert!(bald == reference, "{args:?}");
    }
}

/// In wasm-ld 23 a trap stub has a null address, so a position-independent
/// module's internal GOT entry for it is an immutable constant 0, which
/// `__wasm_apply_global_relocs` leaves alone.
#[test]
fn pic_got_entry_of_a_stub_is_a_constant_null() {
    let Some(temp) = setup() else { return };
    let dir = temp.path();
    let flags = ["-O1", "-fPIC", "-fvisibility=default"];
    let caller = compile(
        dir,
        "caller",
        "long long f(long long); long long call(void) { return f(3); } void *addr(void) { return (void *)f; }",
        &flags,
    );
    let definition = compile(dir, "definition", "int f(int x) { return x + 1; }", &flags);
    for mode in ["-pie", "-shared"] {
        let case = dir.join(&mode[1..]);
        std::fs::create_dir_all(&case).unwrap();
        let args = ["--experimental-pic", mode, "--no-entry", "--export=call", "--export=addr"];
        let (reference, bald) = link_both(&case, &args, &[caller.clone(), definition.clone()]);
        assert!(bald == reference, "{mode}");
    }
}

/// wasm-ld 23 imports a shared library's public weak globals, tags and
/// tables too, for the loader to override them, while code keeps using the
/// definitions. Bald matches all but the name section, where wasm-ld names
/// the defined global's index twice and the import not at all, and the order
/// of the table import.
#[test]
fn shared_library_imports_its_weak_globals_tags_and_tables() {
    let Some(temp) = setup() else { return };
    let dir = temp.path();
    let s = write_fixture(
        dir.join("weak.s"),
        ".tagtype wt i64\n.tagtype ex i32\n.globaltype wg, i32\n.tabletype wtab, externref\n\
         .globl wt\n.weak wt\nwt:\n.globl wg\n.weak wg\nwg:\n.globl wtab\n.weak wtab\nwtab:\n.globl ex\nex:\n\
         .globl user\nuser:\n\x20 .functype user () -> ()\n\
         \x20 table.size wtab\n\x20 drop\n\x20 global.get wg\n\x20 throw ex\n\x20 unreachable\n\x20 end_function\n\
         .globl user2\nuser2:\n\x20 .functype user2 () -> ()\n\
         \x20 i64.const 1\n\x20 throw wt\n\x20 unreachable\n\x20 end_function\n",
    );
    let object = dir.join("weak.o");
    Command::new("llvm-mc")
        .args(["-triple=wasm32-unknown-unknown", "-filetype=obj", "-mattr=+exception-handling,+reference-types"])
        .input_output(&s, &object)
        .checked_output();
    for (i, extra) in [&[][..], &["--emit-relocs"], &["--export-all"]].into_iter().enumerate() {
        let case = dir.join(format!("case{i}"));
        std::fs::create_dir_all(&case).unwrap();
        let args = [&["--experimental-pic", "-shared"][..], extra].concat();
        let (reference, bald) = link_both(&case, &args, std::slice::from_ref(&object));
        let sorted = |module| {
            let mut imports: Vec<_> = bald_test_support_wasm_reader::imports(module).collect();
            imports.sort();
            imports
        };
        assert_eq!(sorted(&reference).len(), 6, "{extra:?}: memory, the bases, wt, wg and wtab");
        assert_eq!(sorted(&bald), sorted(&reference), "{extra:?}");
        for (id, custom) in [(1, ""), (4, ""), (6, ""), (7, ""), (10, ""), (13, ""), (0, "linking")] {
            assert_eq!(section(&bald, id, custom), section(&reference, id, custom), "{extra:?} {id} {custom}");
        }
    }
}

/// LLVM leaves the TLS flag off an alias of a thread-local variable. As in
/// wasm-ld, the alias is thread-local because its segment is: other objects
/// may use it as such, and it is exported as an offset from `__tls_base`.
#[test]
fn aliases_of_thread_local_variables_are_thread_local() {
    let Some(temp) = setup() else { return };
    let dir = temp.path();
    let threads = ["-matomics", "-mbulk-memory"];
    let definition = "_Thread_local int pad = 9;\n_Thread_local int x = 5;\n\
                      extern _Thread_local int y __attribute__((alias(\"x\")));\n";
    let user = "extern _Thread_local int y;\nint get(void) { return y; }\nint *address(void) { return &y; }\n";
    let definition = compile(dir, "definition", definition, &threads);
    let user = compile(dir, "user", user, &threads);
    for memory in [&["--shared-memory", "--max-memory=1310720"][..], &["--no-check-features"]] {
        for inputs in [[definition.clone(), user.clone()], [user.clone(), definition.clone()]] {
            let (reference, bald) = link_both(dir, &[memory, &["--no-entry", "--export-all"]].concat(), &inputs);
            assert!(bald == reference, "{memory:?} {inputs:?}");
        }
    }
}

/// LLVM's assembler gives every table import the function table's minimum, so
/// objects disagree about an undefined table's limits. As in wasm-ld, the
/// first object's stand.
#[test]
fn undefined_tables_of_different_limits_link() {
    let Some(temp) = setup() else { return };
    let dir = temp.path();
    let size = |name: &str| {
        format!(
            ".tabletype refs, externref\n.globl {name}\n{name}:\n\x20 .functype {name} () -> (i32)\n\
             \x20 table.size refs\n\x20 end_function\n"
        )
    };
    let first = assemble(dir, "first", &size("first"));
    let callback = ".section .data.callback,\"\",@\n.globl callback\ncallback:\n.int32 second\n.size callback, 4\n";
    let second = assemble(dir, "second", &(size("second") + callback));
    for inputs in [[first.clone(), second.clone()], [second, first]] {
        for args in [&["--no-entry", "--allow-undefined", "--export-all"][..], &["-r"]] {
            let (reference, bald) = link_both(dir, args, &inputs);
            assert_eq!(section(&bald, 2, ""), section(&reference, 2, ""), "{args:?}");
        }
    }
}

/// A command's export wrapper is named for the symbol the input defines, not
/// for the `__real_` alias that `--wrap` gives it.
#[test]
fn wrapped_command_exports_keep_their_names() {
    let Some(temp) = setup() else { return };
    let dir = temp.path();
    let source = "static int x;\n__attribute__((constructor)) static void init(void) { x = 1; }\n\
                  __attribute__((export_name(\"out\"))) int f(void) { return x; }\n";
    let inputs = [compile(dir, "command", source, &[])];
    let (reference, bald) = link_both(dir, &["--no-entry", "--wrap=f"], &inputs);
    assert!(bald == reference);
}

/// The GOT entries of a dynamic executable follow the first relocation,
/// functions and data together.
#[test]
fn dynamic_executable_got_imports_follow_relocations() {
    let Some(temp) = setup() else { return };
    let dir = temp.path();
    let pic = ["-ffunction-sections", "-fdata-sections", "-fPIC"];
    let first = "extern int d;\nint f(void);\nint *pd = &d;\nint (*pf)(void) = f;\nint live(void) { return 1; }\n";
    let second = "extern int d, e;\nint f(void), live(void);\nvoid *volatile s;\n\
                  void run(void) { s = (void *)f; s = &e; s = &d; f(); live(); }\n";
    let inputs = [compile(dir, "got1", first, &pic), compile(dir, "got2", second, &pic)];
    for export in ["--export=run", "--export-all"] {
        let args = ["--no-entry", "--unresolved-symbols=import-dynamic", export];
        let (reference, bald) = link_both(dir, &args, &inputs);
        assert!(bald == reference, "{export}");
    }
}

/// Objects that miss the same weak symbol share its GOT entry, for data and
/// functions alike, and it stays null.
#[test]
fn missing_weak_symbols_share_a_got_entry() {
    let Some(temp) = setup() else { return };
    let dir = temp.path();
    let weak = "extern int ud __attribute__((weak));\nint uf(void) __attribute__((weak));\n";
    let first = format!("{weak}void *volatile s;\nvoid g(void);\nvoid run(void) {{ s = &ud; s = (void *)uf; g(); }}\n");
    let second = format!("{weak}extern void *volatile s;\nvoid g(void) {{ s = &ud; s = (void *)uf; }}\n");
    let inputs = [compile(dir, "weak1", &first, &["-fPIC"]), compile(dir, "weak2", &second, &["-fPIC"])];
    let modes: [&[&str]; 4] =
        [&[], &["--unresolved-symbols=ignore-all"], &["--unresolved-symbols=import-dynamic"], &["--no-gc-sections"]];
    for mode in modes {
        let args = [&["--no-entry", "--export=run"][..], mode].concat();
        let (reference, bald) = link_both(dir, &args, &inputs);
        assert!(bald == reference, "{mode:?}");
    }
}
