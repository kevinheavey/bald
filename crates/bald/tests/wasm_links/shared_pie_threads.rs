use std::ffi::OsStr;
use std::path::Path;

use crate::harness::node_json;
use crate::support::{section_ranges, wasm_compile_o1, wasm_setup};
use bald_test_support_wasm_objects::wasm_link_output;
use bald_test_support_wasm_reader::{leb, name};

/// The `module.field flags` rows of the `dylink.0` import-info subsection
/// (`WASM_DYLINK_IMPORT_INFO`, 4), which loaders such as Emscripten's read
/// to learn which imports may stay unresolved.
fn dylink_import_info(module: &Path) -> Vec<String> {
    let bytes = std::fs::read(module).unwrap();
    let mut rows = Vec::new();
    for (id, range) in section_ranges(&bytes, 8..bytes.len()) {
        let mut at = range.start;
        if id != 0 || name(&bytes, &mut at) != "dylink.0" {
            continue;
        }
        for (kind, info) in section_ranges(&bytes, at..range.end) {
            if kind == 4 {
                let mut at = info.start;
                for _ in 0..leb(&bytes, &mut at) {
                    let module = name(&bytes, &mut at);
                    let field = name(&bytes, &mut at);
                    let flags = leb(&bytes, &mut at);
                    rows.push(format!("{module}.{field} {flags:#x}"));
                }
            }
        }
    }
    rows
}

/// wasm-ld 23 lists an import in the `dylink.0` import-info subsection (weak
/// binding) only while the symbol is still undefined after resolution. A weak
/// reference (`__attribute__((weak)) extern int wd;`, `... int wf(void);`) that
/// a shared library on the link line defines resolves to that library's
/// definition, so the reference's PIE has no import info at all; without the
/// library it lists `env.wd` and `env.wf`. Emscripten's loader reads this
/// subsection into `weakImports` and then treats `GOT.mem.wd` and `env.wf` as
/// optional, so a side module that stops providing them is silently accepted
/// (address 0 / null) instead of failing with "undefined symbol".
#[test]
fn weak_reference_defined_by_a_shared_library_input_has_no_weak_import_info() {
    let Some(dir) = wasm_setup() else { return };
    let dir = dir.path();
    let pic = ["-fPIC", "-fvisibility=default"];
    let lib = wasm_compile_o1(dir, "lib", "int wd = 5;\nint wf(void) { return 6; }\n", &pic);
    let main = wasm_compile_o1(
        dir,
        "main",
        "extern void puti(int);\n__attribute__((weak)) extern int wd;\n\
         __attribute__((weak)) extern int wf(void);\n\
         int main(void) { if (&wd) puti(wd); if (wf) puti(wf()); return 0; }\n",
        &pic,
    );
    let library = dir.join("libside.wasm");
    wasm_link_output(true, &[OsStr::new("-shared"), lib.as_os_str()], &library);
    let pie_args = |with_library: bool| {
        let mut args: Vec<&OsStr> = ["-pie", "--experimental-pic", "--import-memory", "--no-entry"]
            .into_iter()
            .chain(["--export=main", "--export-dynamic", "--unresolved-symbols=import-dynamic"])
            .map(OsStr::new)
            .collect();
        args.push(main.as_os_str());
        if with_library {
            args.push(library.as_os_str());
        }
        args
    };
    for with_library in [false, true] {
        let reference = dir.join(format!("ref-{with_library}.wasm"));
        let bald = dir.join(format!("bald-{with_library}.wasm"));
        wasm_link_output(true, &pie_args(with_library), &reference);
        wasm_link_output(false, &pie_args(with_library), &bald);
        assert_eq!(
            dylink_import_info(&bald),
            dylink_import_info(&reference),
            "dylink.0 weak import info, side module on the link line: {with_library}"
        );
    }
}

/// wasm-ld 23 writes the import-info rows in its symbol table's insertion
/// order, where each name first appears among the inputs, not by name and
/// not by import index (GOT.mem entries follow every function import).
#[test]
fn weak_import_info_follows_symbol_insertion_order() {
    let Some(dir) = wasm_setup() else { return };
    let dir = dir.path();
    let pic = ["-fPIC", "-fvisibility=default"];
    let a = wasm_compile_o1(
        dir,
        "a",
        "__attribute__((weak)) int zz(int);\n__attribute__((weak)) extern int zd;\n\
         __attribute__((weak)) int aa(int);\n__attribute__((weak)) extern int ad;\n\
         __attribute__((weak)) int mm(int);\n\
         int run(void) { return (zz ? zz(1) : 0) + (aa ? aa(2) : 0) + zd + ad + (mm ? mm(3) : 0); }\n",
        &pic,
    );
    let b = wasm_compile_o1(
        dir,
        "b",
        "__attribute__((weak)) int bb(int);\n__attribute__((weak)) int aa(int);\n\
         int run2(void) { return (bb ? bb(1) : 0) + (aa ? aa(1) : 0); }\n",
        &pic,
    );
    for (inputs, first) in [([&a, &b], "env.zz 0x11"), ([&b, &a], "env.bb 0x11")] {
        let mut args: Vec<&OsStr> = ["-shared", "--experimental-pic"].into_iter().map(OsStr::new).collect();
        args.extend(inputs.iter().map(|input| input.as_os_str()));
        let reference = dir.join("ref.wasm");
        let bald = dir.join("bald.wasm");
        wasm_link_output(true, &args, &reference);
        wasm_link_output(false, &args, &bald);
        let expected = dylink_import_info(&reference);
        assert_eq!(expected.first().map(String::as_str), Some(first), "{expected:?}");
        assert_eq!(dylink_import_info(&bald), expected);
    }
}

/// Threads agree through a 4-byte atomic flag after the data on who initializes
/// it, so `dylink.0` must ask for that alignment even if the data has only
/// bytes. wasm-ld 23 leaves it out, and the start function then traps when the
/// loader takes `dylink.0` at its word.
#[test]
fn byte_data_leaves_room_for_an_aligned_initialization_flag() {
    let Some(dir) = wasm_setup() else { return };
    let dir = dir.path();
    let source = "char letter = 'x';\nint get(void) { return letter; }\n";
    let object = wasm_compile_o1(dir, "a", source, &["-fPIC", "-fvisibility=default", "-pthread"]);
    let output = dir.join("a.wasm");
    let mut args = ["-shared", "--experimental-pic", "--shared-memory"].map(OsStr::new).to_vec();
    args.push(object.as_os_str());
    wasm_link_output(false, &args, &output);
    let bytes = std::fs::read(&output).unwrap();
    let (_, dylink) = section_ranges(&bytes, 8..bytes.len()).next().unwrap();
    let mut at = dylink.start;
    assert_eq!(name(&bytes, &mut at), "dylink.0");
    let (kind, sizes) = section_ranges(&bytes, at..dylink.end).next().unwrap();
    let mut at = sizes.start;
    let [size, alignment] = std::array::from_fn(|_| leb(&bytes, &mut at));
    assert_eq!((kind, size, alignment), (1, 8, 2));
    let script = "const align=1<<+process.argv[2],memory=new WebAssembly.Memory({initial:1,maximum:65536,shared:true}),\
        global=(value,mutable)=>new WebAssembly.Global({value:'i32',mutable},value),\
        env={memory,__memory_base:global(1000+align,false),__table_base:global(0,false),\
        __stack_pointer:global(60000,true),__indirect_function_table:new WebAssembly.Table({initial:0,element:'anyfunc'})},\
        address=global(1000+align,true),got={get:()=>address},\
        module=new WebAssembly.Module(require('fs').readFileSync(process.argv[1])),\
        instance=new WebAssembly.Instance(module,{env,'GOT.mem':new Proxy({},got)});\
        console.log(JSON.stringify(instance.exports.get()));";
    assert_eq!(node_json(&[], script, &[output.as_os_str(), OsStr::new(&alignment.to_string())]), 120);
}
