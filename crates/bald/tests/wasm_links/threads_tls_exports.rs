use std::ffi::OsStr;

use crate::support::{wasm_compile_o1, wasm_link, wasm_setup};
use bald_test_support_wasm_objects::{Object, Scratch};
use bald_test_support_wasm_reader::export_names;

/// When constructors exist and nothing calls or exports `__wasm_call_ctors`,
/// wasm-ld wraps every exported function in a `<name>.command_export` function
/// and exports the wrapper instead. The wrappers are new symbols appended to
/// the symbol table, so in wasm-ld 23 every wrapped function export follows all
/// global exports, including the optional linker globals: `__tls_base
/// __tls_size __tls_align __heap_base __wasm_init_tls bump`.
#[test]
fn wrapped_init_tls_export_follows_the_global_exports() {
    let Some(dir) = wasm_setup() else { return };
    let dir = dir.path();
    let object = wasm_compile_o1(
        dir,
        "m",
        "__attribute__((import_module(\"env\"), import_name(\"host_ready\"))) int host_ready(void);\n\
         _Thread_local int counter = 1;\n\
         static int ready;\n\
         __attribute__((constructor)) static void init(void) { ready = host_ready(); }\n\
         int bump(void) { return ready + counter++; }\n",
        &["-matomics", "-mbulk-memory"],
    );
    let args: Vec<&OsStr> = [
        "--no-entry",
        "--shared-memory",
        "--import-memory",
        "--max-memory=1114112",
        "--export=__wasm_init_tls",
        "--export=__tls_size",
        "--export=__tls_align",
        "--export=__tls_base",
        "--export=bump",
        "--export=__heap_base",
    ]
    .iter()
    .map(OsStr::new)
    .chain([object.as_os_str()])
    .collect();
    let reference = export_names(&wasm_link(true, &args, &dir.join("ref.wasm")));
    assert_eq!(
        reference,
        ["__tls_base", "__tls_size", "__tls_align", "__heap_base", "__wasm_init_tls", "bump"],
        "reference export order"
    );
    let bald = export_names(&wasm_link(false, &args, &dir.join("bald.wasm")));
    assert_eq!(bald, reference, "wasm-ld exports the wrapped __wasm_init_tls after every global");
}

/// With threads, the linker defines what a thread needs to start. A definition of a program would either have the same
/// export name, which no engine accepts, or start threads without their variables. wasm-ld refuses these too.
#[test]
fn programs_cannot_define_what_threads_start_with() {
    let Some(t) = Scratch::new(&[], false) else { return };
    let threads = ["--shared-memory", "--max-memory=131072", "--extra-features=atomics,bulk-memory"];
    let refused = |object: &std::path::PathBuf, message: &str| {
        for flags in [&["--export-all"][..], &["--no-gc-sections"]] {
            let error = t.link_error(std::slice::from_ref(object), &[&threads[..], flags].concat());
            assert!(error.contains(message), "{flags:?}: {error}");
        }
        // Without threads, these are ordinary names.
        t.link(std::slice::from_ref(object), &["--export-all"], "out.wasm");
    };
    for name in ["__tls_size", "__tls_align"] {
        let data = t.object(name, &Object { data: &[(Some(name), ".data", 0, b"X", false)], ..Object::default() });
        refused(&data, &format!("symbol type mismatch: {name}"));
    }
    let name = "__wasm_init_tls";
    let function = t
        .object(name, &Object { types: &[b"\x60\x01\x7f\0"], functions: &[(name, 0, b"\0\x0b")], ..Object::default() });
    refused(&function, &format!("duplicate symbol: {name}"));
}
