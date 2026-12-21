use crate::support::{link_both, section_ranges, symbol_labels, wasm_compile_o2, wasm_setup};
use bald_test_support_wasm_reader::name;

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
