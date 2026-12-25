use crate::support::{link_both, section_ranges, symbol_labels, wasm_compile_o2, wasm_setup};
use bald_test_support_drivers::{CheckedCommand, write_fixture};
use bald_test_support_wasm_reader::name;
use std::process::Command;

/// The payload of the custom section called `custom`.
fn custom_section(module: &[u8], custom: &str) -> Vec<u8> {
    for (id, range) in section_ranges(module, 8..module.len()) {
        let mut at = range.start;
        if id == 0 && name(module, &mut at) == custom {
            return module[at..range.end].to_vec();
        }
    }
    panic!("no {custom} section");
}

/// The `linking` section's symbol table, in order, as `kind flags name`
/// (`?` for an unnamed import, `section` for a section symbol).
fn linking_symbols(module: &[u8]) -> Vec<String> {
    symbol_labels(&custom_section(module, "linking"), |kind, flags, name| {
        format!("{kind} {flags:#x} {}", name.as_deref().unwrap_or("?"))
    })
}

/// wasm-ld 23 creates its own symbols (`__wasm_call_ctors`, the non-PIC
/// `__stack_pointer`, and with shared memory `__tls_size`/`__wasm_init_tls`)
/// before reading any input, as hidden definitions, and `--emit-relocs` lists
/// each one that is live and used: referenced by an input or named by
/// `--export`.
#[test]
fn emit_relocs_lists_linker_symbols_as_hidden_definitions() {
    let Some(temp) = wasm_setup() else { return };
    let dir = temp.path();
    let crt1 = wasm_compile_o2(
        dir,
        "crt1",
        "void __wasm_call_ctors(void);\nint get(void);\n\
         void _start(void) { __wasm_call_ctors(); get(); }\n",
        &[],
    );
    let lib = wasm_compile_o2(
        dir,
        "lib",
        "int counter;\n\
         __attribute__((constructor)) static void init(void) { counter = 5; }\n\
         int get(void) { return counter; }\n",
        &[],
    );
    let (reference, bald) = link_both(dir, &["--emit-relocs", "--export=__stack_pointer"], &[crt1, lib]);
    let expected = linking_symbols(&reference);
    assert_eq!(expected[..2], ["0 0x4 __wasm_call_ctors", "2 0x0 __stack_pointer"], "{expected:?}");
    assert_eq!(linking_symbols(&bald), expected);
}

/// wasm-ld 23 gives the indirect function table a symbol in `--emit-relocs`
/// output only when an input refers to it (a `call_indirect`, a table-index
/// relocation, or a legacy object's implicit table). `--export-table` alone
/// exports the table without making it a symbol.
#[test]
fn emit_relocs_export_table_alone_adds_no_table_symbol() {
    let Some(temp) = wasm_setup() else { return };
    let dir = temp.path();
    let lib = wasm_compile_o2(dir, "lib", "int add(int a, int b) { return a + b; }\n", &[]);
    let (reference, bald) = link_both(dir, &["--emit-relocs", "--no-entry", "--export=add", "--export-table"], &[lib]);
    let expected = linking_symbols(&reference);
    assert_eq!(expected, ["0 0x4 add"]);
    assert_eq!(linking_symbols(&bald), expected);
}

/// ABI definitions must also exist when their only use is an output export.
/// Shared-memory TLS helpers have the same pre-input ordering as constructors.
#[test]
fn emit_relocs_export_only_abi_definitions_follow_reference() {
    let Some(temp) = wasm_setup() else { return };
    for (index, options) in [
        vec!["--export=__wasm_call_ctors", "--export=__stack_pointer"],
        vec![
            "--shared-memory",
            "--no-check-features",
            "--export=__tls_size",
            "--export=__tls_align",
            "--export=__wasm_init_tls",
        ],
    ]
    .into_iter()
    .enumerate()
    {
        let dir = temp.path().join(index.to_string());
        std::fs::create_dir_all(&dir).unwrap();
        let lib = wasm_compile_o2(&dir, "lib", "int add(int a, int b) { return a + b; }\n", &[]);
        let args = [vec!["--emit-relocs", "--no-entry"], options].concat();
        let (reference, bald) = link_both(&dir, &args, &[lib]);
        assert_eq!(linking_symbols(&bald), linking_symbols(&reference), "{args:?}");
    }
    let dir = temp.path().join("dead-reference");
    std::fs::create_dir_all(&dir).unwrap();
    let lib = wasm_compile_o2(
        &dir,
        "lib",
        "void __wasm_call_ctors(void); void unused(void) { __wasm_call_ctors(); }\nint add(int a, int b) { return a + b; }\n",
        &[],
    );
    let (reference, bald) = link_both(&dir, &["--emit-relocs", "--no-entry", "--export=add"], &[lib]);
    assert_eq!(linking_symbols(&bald), linking_symbols(&reference));
}

/// wasm-ld 23 replaces a missing weak function with a local stub symbol, so
/// `--emit-relocs` lists it once among the globals and again among the
/// locals of each input that names it; relocations take the last entry.
#[test]
fn emit_relocs_lists_weak_stubs_again_for_each_input() {
    let Some(temp) = wasm_setup() else { return };
    let dir = temp.path();
    let user = |name: &str| {
        wasm_compile_o2(
            dir,
            name,
            &format!(
                "__attribute__((weak)) int maybe(int);\nstatic int twice(int x) {{ return 2 * x; }}\n\
                 int (*volatile {name}_hook)(int) = twice;\n\
                 int {name}(int x) {{ return {name}_hook(x) + (maybe ? maybe(x) : 0); }}\n"
            ),
            &[],
        )
    };
    let objects = [user("first"), user("second")];
    let (reference, bald) = link_both(dir, &["--emit-relocs", "--no-entry", "--export-all"], &objects);
    let stubs = linking_symbols(&reference).iter().filter(|s| s.ends_with("undefined_weak:maybe")).count();
    assert_eq!(stubs, 3);
    assert!(bald == reference);
}

/// wasm-ld 23 names a trap stub after its symbol as it prints it: demangled
/// unless `--no-demangle`, and C's `main(argc, argv)` (`__main_argc_argv`)
/// as `main` either way. A signature-mismatch stub is local but not hidden.
/// The name section and the `--emit-relocs` symbol table both use the name.
#[test]
fn trap_stubs_take_the_printed_symbol_name() {
    let Some(temp) = wasm_setup() else { return };
    let dir = temp.path();
    let weak = wasm_compile_o2(
        dir,
        "weak",
        "__attribute__((weak)) int _Z2wfi(int);\n__attribute__((weak)) int __main_argc_argv(int, char **);\n\
         __attribute__((export_name(\"weak\"))) int weak(void) {\n\
           return (_Z2wfi ? _Z2wfi(1) : 0) + (__main_argc_argv ? __main_argc_argv(1, 0) : 0);\n\
         }\n",
        &[],
    );
    let defined = wasm_compile_o2(
        dir,
        "defined",
        "int _Z2sfi(int x) { return x; }\nint __main_argc_argv(int argc, char **argv) { return argc; }\n",
        &[],
    );
    let mismatched = wasm_compile_o2(
        dir,
        "mismatched",
        "int _Z2sfi(double);\nint __main_argc_argv(int);\n\
         __attribute__((export_name(\"bad\"))) int bad(void) { return _Z2sfi(1.0) + __main_argc_argv(3); }\n",
        &[],
    );
    for (demangle, wf, sf) in [(true, "wf(int)", "sf(int)"), (false, "_Z2wfi", "_Z2sfi")] {
        let mut args = vec!["--emit-relocs", "--no-entry"];
        if !demangle {
            args.push("--no-demangle");
        }
        let (reference, bald) = link_both(dir, &args, std::slice::from_ref(&weak));
        let symbols = linking_symbols(&reference);
        for stub in [format!("undefined_weak:{wf}"), "undefined_weak:main".into()] {
            assert!(symbols.iter().any(|s| s == &format!("0 0x6 {stub}")), "{stub} in {symbols:?}");
        }
        assert!(bald == reference, "weak stubs, demangle {demangle}");
        let (reference, bald) = link_both(dir, &args, &[mismatched.clone(), defined.clone()]);
        let symbols = linking_symbols(&reference);
        for stub in [format!("signature_mismatch:{sf}"), "signature_mismatch:main".into()] {
            assert!(symbols.iter().any(|s| s == &format!("0 0x2 {stub}")), "{stub} in {symbols:?}");
        }
        assert!(bald == reference, "signature stubs, demangle {demangle}");
    }
}

/// wasm-ld 23 gives each custom section of `--emit-relocs` output a section
/// symbol, in the order of the sections, not of their names: DWARF 5's
/// `.debug_abbrev`, `.debug_info`, `.debug_rnglists`, `.debug_str_offsets`, ...
#[test]
fn emit_relocs_section_symbols_follow_section_order() {
    let Some(temp) = wasm_setup() else { return };
    let dir = temp.path();
    let objects = [
        wasm_compile_o2(
            dir,
            "a",
            "int helper(int x) { return x * 3; }\nint run(int y) { return helper(y) + 1; }\n",
            &["-g", "-gdwarf-5"],
        ),
        wasm_compile_o2(dir, "b", "int other(int x) { return x - 3; }\n", &["-g", "-gdwarf-4"]),
    ];
    let args = ["--emit-relocs", "--no-entry", "--no-gc-sections", "--export=run", "--export=other"];
    let (reference, bald) = link_both(dir, &args, &objects);
    let sections = linking_symbols(&reference).iter().filter(|s| s.starts_with("3 ")).count();
    assert!(sections >= 5, "{:?}", linking_symbols(&reference));
    assert!(bald == reference);
}

/// `--emit-relocs` writes BSS into the data section, but wasm-ld 23 still
/// zero-fills it in `__wasm_init_memory` rather than copying the passive
/// segment and dropping it.
#[test]
fn emit_relocs_shared_memory_still_zero_fills_bss() {
    let Some(temp) = wasm_setup() else { return };
    let dir = temp.path();
    let lib = wasm_compile_o2(
        dir,
        "lib",
        "int zeros[100];\nstatic int more[50];\nint ones[4] = {1, 2, 3, 4};\n\
         int *get(int i) { more[i]++; return zeros + ones[i] + more[i + 1]; }\n",
        &["-matomics", "-mbulk-memory", "-fdata-sections"],
    );
    for merge in [&[][..], &["--no-merge-data-segments"]] {
        let args =
            [&["--emit-relocs", "--shared-memory", "--max-memory=131072", "--no-entry", "--export=get"][..], merge]
                .concat();
        let (reference, bald) = link_both(dir, &args, std::slice::from_ref(&lib));
        assert!(reference.windows(3).any(|w| w == [0xfc, 11, 0]), "wasm-ld clears BSS with memory.fill");
        assert!(reference == bald, "{args:?}");
    }
}

/// wasm-ld 23 lists its indirect function table as visible under
/// `--export-table`, but as hidden when only `--export-all` or `--export`
/// exports it, whether or not an input has a symbol for the table: Clang 18's
/// objects have none, newer ones do.
#[test]
fn emit_relocs_export_table_makes_the_table_symbol_visible() {
    let Some(temp) = wasm_setup() else { return };
    let dir = temp.path();
    let lib = wasm_compile_o2(
        dir,
        "lib",
        "int one(void) { return 1; }\nint (*volatile fp)(void) = one;\nint run(void) { return fp(); }\n",
        &[],
    );
    let source = write_fixture(
        dir.join("named.s"),
        ".tabletype __indirect_function_table, funcref\n.globl run\n.section .text.run,\"\",@\nrun:\n\
         .functype run () -> (i32)\ni32.const 0\ncall_indirect __indirect_function_table, () -> (i32)\nend_function\n",
    );
    let named = dir.join("named.o");
    Command::new("clang")
        .args(["--target=wasm32-unknown-unknown", "-mreference-types", "-c"])
        .input_output(&source, &named)
        .checked_output();
    let symbols = linking_symbols(&std::fs::read(&named).unwrap());
    assert!(symbols.iter().any(|s| s.starts_with("5 ")), "the input names no table: {symbols:?}");
    for (option, flags) in [
        ("--export-table", "5 0x0 __indirect_function_table"),
        ("--export-all", "5 0x4 __indirect_function_table"),
        ("--export=__indirect_function_table", "5 0x4 __indirect_function_table"),
    ] {
        for input in [&lib, &named] {
            let args = ["--emit-relocs", "--no-entry", "--export=run", option];
            let (reference, bald) = link_both(dir, &args, std::slice::from_ref(input));
            let expected = linking_symbols(&reference);
            assert!(expected.iter().any(|s| s == flags), "{option} {input:?}: {expected:?}");
            assert_eq!(linking_symbols(&bald), expected, "{option} {input:?}");
        }
    }
}

/// wasm-ld 23 creates the PIC `__stack_pointer` import before reading any
/// input, just ahead of `__memory_base` and `__table_base`, so
/// `--emit-relocs` lists it there when an input uses it.
#[test]
fn emit_relocs_pic_lists_the_stack_pointer_with_the_bases() {
    let Some(temp) = wasm_setup() else { return };
    let dir = temp.path();
    let pic = ["-fPIC", "-fvisibility=default"];
    let leaf = wasm_compile_o2(dir, "leaf", "int leaf(int x) { return x * 2; }\n", &pic);
    let user = wasm_compile_o2(
        dir,
        "user",
        "void sink(char *);\nint user(int n) { char b[64]; b[n & 63] = 1; sink(b); return b[3]; }\n",
        &pic,
    );
    for mode in ["-shared", "-pie"] {
        let args = ["--experimental-pic", "--emit-relocs", mode, "--export-all", "--unresolved-symbols=import-dynamic"];
        let (reference, bald) = link_both(dir, &[&args[..], &["--no-entry"]].concat(), &[leaf.clone(), user.clone()]);
        let expected = linking_symbols(&reference);
        assert_eq!(expected[..3], ["2 0x10 ?", "2 0x10 ?", "2 0x10 ?"], "{expected:?}");
        assert_eq!(linking_symbols(&bald), expected, "{mode}");
    }
}

/// With cooperative threading, wasm-ld 23 lists its imported
/// `__wasm_set_tls_base` and `__wasm_get_tls_base` after the PIC bases.
#[test]
fn emit_relocs_cooperative_pic_lists_the_tls_base_imports() {
    let Some(temp) = wasm_setup() else { return };
    let dir = temp.path();
    let lib = wasm_compile_o2(dir, "lib", "int add(int a, int b) { return a + b; }\n", &["-fPIC"]);
    for mode in ["-shared", "-pie"] {
        let args = ["--cooperative-threading", "--experimental-pic", "--emit-relocs", mode, "--no-entry"];
        let (reference, bald) = link_both(dir, &args, std::slice::from_ref(&lib));
        let expected = linking_symbols(&reference);
        assert!(expected.iter().filter(|s| *s == "0 0x10 ?").count() == 2, "{mode}: {expected:?}");
        assert_eq!(linking_symbols(&bald), expected, "{mode}");
    }
}

/// A call of another signature that comes before the definition becomes
/// wasm-ld 23's trap stub, but the definition takes over the symbol table
/// slot its name got there, so it is listed where the call first named it.
#[test]
fn emit_relocs_lists_a_mismatched_definition_where_its_call_named_it() {
    let Some(temp) = wasm_setup() else { return };
    let dir = temp.path();
    let caller = wasm_compile_o2(
        dir,
        "caller",
        "int f(long long);\nint first(long long x) { return f(x); }\nint last(int x) { return x - 1; }\n",
        &[],
    );
    let definition = wasm_compile_o2(dir, "definition", "int f(int x) { return x + 7; }\n", &[]);
    let (reference, bald) = link_both(dir, &["--emit-relocs", "--no-entry", "--export-all"], &[caller, definition]);
    let expected = linking_symbols(&reference);
    let position = |name: &str| expected.iter().position(|s| s.ends_with(&format!(" {name}")));
    assert!(position("f") < position("last"), "{expected:?}");
    assert_eq!(linking_symbols(&bald), expected);
}
