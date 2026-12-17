//! Symbol resolution cases the Wasm resolution fuzzer
//! (scripts/difftest-wasm-resolution.py) found, reduced: each links with
//! both linkers and compares the imports, exports and what each export does.

use crate::harness::{BALD, LLD, W, execute_with, listing, p};
use bald_test_support_wasm_objects::Linker;
use serde_json::Value;
use std::path::PathBuf;

const PRINT: &str = "void print_i(int);\n";

/// Records each `print_i` argument, and the name of any other import called.
const IMPORTS: &str = "(()=>{globalThis.o=[];const i={};for(const x of WebAssembly.Module.imports(m)){\
    (i[x.module]??={})[x.name]=(...a)=>{o.push(x.name==='print_i'?a[0]:x.module+'.'+x.name);return 0}}return i})()";

/// A link's listing (imports, exports) and what each export called prints.
type Outcome = ((Vec<String>, Vec<String>), Value);

/// A case's objects: name, source and clang flags.
type Sources<'a> = &'a [(&'a str, &'a str, &'a [&'a str])];

/// Compiles `objects`, archives `archives` (name, members), links `inputs`
/// (object or archive names, other words passed as they are) with `flags`, and returns, for each linker,
/// the link's status and, when it links, its listing and what calling each
/// export in `calls` prints (or "trap").
fn both(t: &W, objects: Sources<'_>, archives: &[(&str, &[&str])], inputs: &[&str], flags: &[&str], calls: &[&str]) {
    let mut paths = std::collections::HashMap::new();
    for &(name, source, cflags) in objects {
        paths.insert(name.to_owned(), t.obj(name, &format!("{PRINT}{source}"), cflags));
    }
    for &(name, members) in archives {
        let members: Vec<&PathBuf> = members.iter().map(|m| &paths[*m]).collect();
        let archive = t.archive(&format!("{name}.a"), &members);
        paths.insert(name.to_owned(), archive);
    }
    let args: Vec<&str> =
        inputs.iter().map(|i| paths.get(*i).map_or(*i, |path| p(path))).chain(flags.iter().copied()).collect();
    let calls = calls.iter().map(|c| format!("'{c}'")).collect::<Vec<_>>().join(",");
    let expression =
        format!("[{calls}].map(f=>{{o.length=0;try{{e[f]()}}catch(err){{o.push('trap')}}return o.slice()}})");
    let run = |linker: Linker| -> (bool, Option<Outcome>) {
        let out = t.path(&format!("{}-{linker:?}.wasm", inputs.join("-")));
        let status = t.try_link(linker, &args, &[], &out);
        (status.ok(), status.ok().then(|| (listing(&out), execute_with(&out, &expression, IMPORTS))))
    };
    let [bald, lld] = [BALD, LLD].map(run);
    assert_eq!(bald, lld, "{inputs:?} {flags:?}");
}

/// A compiled definition of another type than the one the IR definition
/// took from a native reference is a variant: the references bound to the
/// IR symbol trap, address-only ones too (null).
#[test]
fn compiled_definitions_of_another_type_leave_references_null() {
    let Some(t) = W::new() else { return };
    let objects: Sources<'_> = &[
        ("lto_void_f", "void f(int x){ print_i(0); }", &["-flto"]),
        ("int_f_address", "int f(int x);\nvoid use_f(void){ int (*volatile p)(int) = f; print_i(p!=0); }", &[]),
    ];
    let flags = ["--no-entry", "--allow-undefined", "--export=use_f"];
    both(&t, objects, &[], &["lto_void_f", "int_f_address"], &flags, &["use_f"]);
}

/// wasm-ld meets a prevailing IR definition where its bitcode is, not where
/// LTO's object is: a native address reference after it types it, and a
/// later call of another type is a trapping variant.
#[test]
fn compiled_definitions_are_met_where_their_bitcode_is() {
    let Some(t) = W::new() else { return };
    let objects: Sources<'_> = &[
        ("lto_g", "int g(int x){ return 301; }", &["-flto"]),
        ("g_address", "int g(int x);\nvoid use_b(void){ int (*volatile p)(int) = g; print_i(p!=0); }", &[]),
        ("g_call", "int g(void);\nint use_c(void){ return g(); }", &[]),
    ];
    let flags = ["--no-entry", "--allow-undefined", "--export=use_b", "--export=use_c"];
    both(&t, objects, &[], &["lto_g", "g_address", "g_call"], &flags, &["use_b", "use_c"]);
}

/// An IR reference calls the unresolved symbol without typing it, so a
/// native definition of another type than its first reference is a variant.
#[test]
fn ir_references_call_without_typing() {
    let Some(t) = W::new() else { return };
    let objects: Sources<'_> = &[
        ("k_address", "int k(int x);\nvoid use_k(void){ int (*volatile p)(int) = k; print_i(p!=0); }", &[]),
        ("lto_k_call", "int k(int x);\nint use_b(void){ return k(3); }", &["-flto"]),
        ("k_void", "int k(void){ return 103; }", &[]),
    ];
    let flags = ["--no-entry", "--allow-undefined", "--export=use_k"];
    for inputs in [["lto_k_call", "k_address", "k_void"], ["k_address", "lto_k_call", "k_void"]] {
        both(&t, objects, &[], &inputs, &flags, &["use_k"]);
    }
}

/// An archive member's IR definition is met where the reference that
/// extracted it is, and keeps the type of the weak native one it replaces.
#[test]
fn archive_bitcode_definitions_have_a_position() {
    let Some(t) = W::new() else { return };
    let objects: Sources<'_> = &[
        (
            "weak_int_h",
            "__attribute__((weak)) int h(int x){ return 102; }\n\
             void use_a(void){ int (*volatile p)(int) = h; print_i(p!=0); }",
            &[],
        ),
        ("lto_long_h", "long long h(long long x){ return 2; }\nvoid use_b(void){}", &["-flto"]),
    ];
    let flags = ["--no-entry", "--allow-undefined", "--export=use_a", "--export=use_b"];
    both(&t, objects, &[("lib_long_h", &["lto_long_h"])], &["weak_int_h", "lib_long_h"], &flags, &["use_a"]);
}

/// A weak reference that meets an archive's lazy offer of its name neither
/// types nor calls it: the first member extracted takes the name.
#[test]
fn weak_references_offered_lazily_type_nothing() {
    let Some(t) = W::new() else { return };
    let objects: Sources<'_> = &[
        ("weak_k_call", "__attribute__((weak)) int k(int x);\nint use_a(void){ return k(2); }", &[]),
        ("strong_k", "int g(int x);\nvoid use_g_4(void){ g(1); }\nint k(int x){ return 403; }", &[]),
        (
            "weak_void_k",
            "__attribute__((weak)) void k(int x){ print_i(3); }\n\
             void use_k_0(void){ void (*volatile p)(int) = k; print_i(p!=0); }",
            &[],
        ),
    ];
    let flags = ["--no-entry", "--allow-undefined", "--export-if-defined=use_g_4", "--export-if-defined=use_k_0"];
    let archives: &[(&str, &[&str])] = &[("lib_k", &["strong_k", "weak_void_k"])];
    both(&t, objects, archives, &["weak_k_call", "lib_k"], &flags, &["use_k_0"]);
}

/// The reference that extracts a member defining a name only extracts it:
/// it does not type the symbol the member's IR definition takes.
#[test]
fn extracting_references_type_nothing() {
    let Some(t) = W::new() else { return };
    let objects: Sources<'_> = &[
        ("lto_h_calls_k", "int k(void);\nint h(int x){ return k()+402; }", &["-flto=thin"]),
        (
            "long_h_call",
            "long long h(long long x);\nvoid use_h_3(void){ print_i((int)h(3)); }\n\
             void use_ci_3(void){ print_i(1); }\nvoid ci(void){ use_h_3(); }",
            &[],
        ),
        (
            "lto_weak_h",
            "__attribute__((weak)) int h(int x){ return 202; }\n\
             void use_h_2(void){ int (*volatile p)(int) = h; print_i(p!=0); }",
            &["-flto"],
        ),
    ];
    let flags = ["--no-entry", "--allow-undefined", "--export-if-defined=use_h_2", "--export-if-defined=use_ci_3"];
    let archives: &[(&str, &[&str])] = &[("lib_h", &["lto_h_calls_k"]), ("lib_calls", &["long_h_call", "lto_weak_h"])];
    both(&t, objects, archives, &["lib_h", "lib_calls"], &flags, &["use_h_2", "use_ci_3"]);
}

/// --wrap takes an IR definition's symbol before LTO: a reference of another
/// type than the compiled definition moves to the wrapper.
#[test]
fn wrapped_ir_definitions_move_references_of_their_type() {
    let Some(t) = W::new() else { return };
    let objects: Sources<'_> = &[
        ("lto_weak_void_k", "__attribute__((weak)) void k(int x){ print_i(3); }", &["-flto"]),
        ("k_call", "int k(int x);\nvoid use_f(void){ print_i(k(2)+200); }", &[]),
    ];
    let flags = ["--no-entry", "--export=use_f", "--allow-undefined", "--wrap=k"];
    both(&t, objects, &[], &["lto_weak_void_k", "k_call"], &flags, &["use_f"]);
}

/// LTO's references to a name whose compiled definition is a variant are
/// checked again for import attributes (LTO undefines the IR symbol).
#[test]
fn lto_references_to_variants_keep_import_attributes() {
    let Some(t) = W::new() else { return };
    let objects: Sources<'_> = &[
        (
            "lto_m1_h",
            "__attribute__((import_module(\"m1\"))) int h(int x);\n\
             void use_h_0(void){ int (*volatile p)(int) = h; print_i(p!=0); }",
            &["-flto=thin"],
        ),
        ("lto_h", "int k(int x);\nint h(int x){ return k(2)+302; }", &["-flto=thin"]),
        (
            "weak_void_h",
            "__attribute__((weak)) int g(int x){ return 201; }\n\
             void use_g_2(void){ int (*volatile p)(int) = g; print_i(p!=0); }\n\
             __attribute__((weak)) void h(int x){ print_i(202); }",
            &[],
        ),
        (
            "lto_named_h",
            "__attribute__((weak,import_name(\"k\"))) int h(int x);\n\
             void use_h_4(void){ int (*volatile p)(int) = h; print_i(p!=0); }",
            &["-flto"],
        ),
    ];
    let archives: &[(&str, &[&str])] = &[("lib_h", &["lto_h"]), ("lib_g", &["weak_void_h"])];
    let flags = [
        "--start-lib",
        "--no-entry",
        "--allow-undefined",
        "--export-if-defined=use_g_2",
        "--export-if-defined=use_h_0",
        "--export-if-defined=use_h_4",
    ];
    // --start-lib applies to the objects after it.
    let mut paths = Vec::new();
    for &(name, source, cflags) in objects {
        paths.push((name, t.obj(name, &format!("{PRINT}{source}"), cflags)));
    }
    let path = |name: &str| paths.iter().find(|(n, _)| *n == name).map(|(_, p)| p.clone()).unwrap();
    let archives: Vec<PathBuf> = (archives.iter())
        .map(|&(name, members)| {
            let members: Vec<PathBuf> = members.iter().map(|m| path(m)).collect();
            t.archive(&format!("{name}.a"), &members)
        })
        .collect();
    let (lazy_named, lazy_m1) = (path("lto_named_h"), path("lto_m1_h"));
    let mut args: Vec<&str> = archives.iter().map(|a| p(a)).collect();
    args.push(flags[0]);
    args.extend([p(&lazy_named), p(&lazy_m1)]);
    args.extend(&flags[1..]);
    let statuses = [BALD, LLD].map(|linker| {
        let out = t.try_link(linker, &args, &[], &t.path(&format!("lazy_attrs-{linker:?}.wasm")));
        (out.ok(), out.stderr.contains("import module mismatch for symbol: h"))
    });
    assert_eq!(statuses, [(false, true); 2]);
}

/// wasm-ld imports an unresolved function under import-dynamic when any
/// object calls it, in dead code too, as well as its table slot.
#[test]
fn dead_calls_import_unresolved_functions() {
    let Some(t) = W::new() else { return };
    let objects: Sources<'_> = &[
        ("pic_h_address", "int h(int x);\nvoid use_h(void){ int (*volatile p)(int) = h; print_i(p!=0); }", &["-fPIC"]),
        ("pic_dead_h_call", "int h(int x);\nint g(int x){ return h(2)+401; }", &["-fPIC"]),
    ];
    let flags = ["-pie", "--no-entry", "--unresolved-symbols=import-dynamic", "--export=use_h"];
    for inputs in [["pic_h_address", "pic_dead_h_call"], ["pic_dead_h_call", "pic_h_address"]] {
        let paths: Vec<PathBuf> =
            (objects.iter()).map(|&(name, source, cflags)| t.obj(name, &format!("{PRINT}{source}"), cflags)).collect();
        let path = |name: &str| &paths[objects.iter().position(|o| o.0 == name).unwrap()];
        let args: Vec<&str> = inputs.iter().map(|i| p(path(i))).collect();
        let [bald, lld] = [BALD, LLD].map(|linker| listing(&t.link(&args, &flags, linker)));
        assert_eq!(bald, lld, "{inputs:?}");
    }
}

/// An IR reference is met called but untyped: the native address-only
/// reference after it then binds to the IR definition of another type that
/// LTO compiles (seed 867).
#[test]
fn ir_references_call_the_symbol_they_meet() {
    let Some(t) = W::new() else { return };
    let objects: Sources<'_> = &[
        (
            "weak_f_address",
            "__attribute__((weak)) int f(int x);\nvoid use_f_5(void){ int (*volatile p)(int) = f; print_i(p!=0); }\nint dv = 12;",
            &[],
        ),
        (
            "lto_f_call",
            "int f(int x);\nvoid use_f_0(void){ print_i(f(3)); }\nextern int dv;\nvoid use_dv_0(void){ print_i(dv); }",
            &["-flto=thin"],
        ),
        (
            "void_f_call",
            "int f(void);\nvoid use_f_3(void){ print_i(f()); int (*volatile p)(void) = f; print_i(p!=0); }",
            &[],
        ),
        (
            "lto_f_address",
            "int f(int x);\nvoid use_f_1(void){ int (*volatile p)(int) = f; print_i(p!=0); }",
            &["-flto=thin"],
        ),
        ("lto_void_f", "int f(void){ return 200; }", &["-flto=thin"]),
    ];
    let inputs = [
        "--start-lib",
        "weak_f_address",
        "--end-lib",
        "lto_f_call",
        "--start-lib",
        "void_f_call",
        "--end-lib",
        "lto_f_address",
        "lto_void_f",
    ];
    let flags = ["--no-entry", "--allow-undefined", "--export-if-defined=use_f_1"];
    both(&t, objects, &[], &inputs, &flags, &["use_f_1"]);
}

/// A native definition absorbed by an IR definition of another type keeps
/// its export_name to itself (seed 790).
#[test]
fn absorbed_definitions_do_not_lend_their_export_name() {
    let Some(t) = W::new() else { return };
    let objects: Sources<'_> = &[
        (
            "lto_k",
            "__attribute__((import_module(\"m1\"))) int f(int x);\n__attribute__((weak)) int k(int x){ return f(2)+203; }",
            &["-flto=thin", "-fPIC"],
        ),
        (
            "named_k",
            "void g(int x);\n__attribute__((weak,export_name(\"k_x\"))) int k(void){ return (g(2),0)+403; }",
            &["-fPIC"],
        ),
    ];
    let archives: &[(&str, &[&str])] = &[("lib_k", &["lto_k", "named_k"])];
    let flags = ["--no-entry", "--unresolved-symbols=import-dynamic"];
    both(&t, objects, archives, &["--whole-archive", "lib_k"], &flags, &[]);
}

/// A member that an earlier reference of a bitcode file extracts is met
/// before that file's later IR definitions: here it holds `h`, so a strong
/// `h` of another type becomes a variant, a null trap stub (seed 213).
#[test]
fn members_an_earlier_ir_reference_extracts_come_before_later_ir_definitions() {
    let Some(t) = W::new() else { return };
    let objects: Sources<'_> = &[
        (
            "weak_f_void_h",
            "int g(int x);\n__attribute__((weak)) int f(int x){ return g(2)+300; }\n\
             __attribute__((weak,visibility(\"hidden\"))) void h(int x){ print_i(302); }",
            &[],
        ),
        (
            "lto_f_call_weak_h",
            "__attribute__((visibility(\"hidden\"))) int f(int x);\nvoid use_f_2(void){ print_i(f(3)); }\n\
             __attribute__((weak,visibility(\"hidden\"))) int h(int x){ return 202; }",
            &["-flto=thin"],
        ),
        (
            "strong_h",
            "int g(int x);\nint f(int x){ return g(2); }\nint h(int x){ return f(2)+2; }\n\
             void use_h_0(void){ print_i(h(3)); int (*volatile p)(int) = h; print_i(p!=0); }",
            &[],
        ),
    ];
    let archives: &[(&str, &[&str])] = &[("lib_f", &["weak_f_void_h"])];
    let inputs = ["lib_f", "lto_f_call_weak_h", "--start-lib", "strong_h"];
    let flags = ["--no-entry", "--allow-undefined", "--export-if-defined=use_h_0"];
    both(&t, objects, archives, &inputs, &flags, &["use_h_0"]);
}

/// A weak data reference through the GOT to a definition nothing extracts
/// imports `GOT.mem`, where wasm-ld 23 imports `GOT.func` (see PARITY.md).
#[test]
fn unextracted_weak_data_imports_got_mem() {
    let Some(t) = W::new() else { return };
    let definition = t.obj("weak_dv", &format!("{PRINT}__attribute__((weak)) int dv = 13;"), &["-fPIC"]);
    let reference = t.obj(
        "weak_dv_address",
        &format!(
            "{PRINT}__attribute__((weak)) extern int dv;\nvoid use_dv(void){{ print_i(&dv!=0); if(&dv) print_i(dv); }}"
        ),
        &["-fPIC"],
    );
    let archive = t.archive("lib_dv.a", &[&definition, &reference]);
    let out = t.path("weak-dv.wasm");
    let flags = ["--unresolved-symbols=import-dynamic", "--export-if-defined=use_dv"];
    assert!(t.try_link(BALD, &[p(&archive)], &flags, &out).ok());
    let (imports, exports) = listing(&out);
    assert!(imports.contains(&"GOT.mem.dv:global".to_owned()), "{imports:?}");
    assert!(exports.contains(&"use_dv".to_owned()), "{exports:?}");
}
