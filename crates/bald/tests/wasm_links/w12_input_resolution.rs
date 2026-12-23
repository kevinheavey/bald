//! Positions, types and visibility inputs give a symbol, against wasm-ld:
//! bitcode after extracted members, shared-library and stub declarations,
//! and `-r --wrap` with weak references.

use crate::harness::{W, export_kinds, node};
use bald_test_support_wasm_objects::{LINKERS, Linker};
use serde_json::json;

const LLD: Linker = Linker::Lld;
const PIC: &[&str] = &["-fPIC", "-fvisibility=default"];

/// An address taken under another type keeps reaching the function when
/// bitcode that calls it follows the member defining it.
#[test]
fn bitcode_after_an_extracted_member_retypes_nothing_before_it() {
    let Some(t) = W::new() else { return };
    let table = "extern int f(); typedef int (*cb)(int); cb volatile table[1] = {(cb)f}; \
        int ra(void) { return table[0] ? table[0](21) : -1; }";
    let table = t.obj("table", table, &["-std=gnu17", "-Wno-deprecated-non-prototype"]);
    let library = t.cc("library", "int f(int a) { return a * 2; }");
    let archive = t.archive("library.a", &[&library]);
    let caller = t.obj("caller", "int f(int); int rb(void) { return f(4); }", &["-flto"]);
    let native = t.cc("native", "int rc(void) { return 1; }");
    let flags = ["--export=ra", "--export=rb"];
    t.compare(&[&table, &archive, &caller], &flags, "[e.ra(),e.rb()]", json!([42, 8]));
    t.compare(&[&table, &archive, &native, &caller], &flags, "[e.ra(),e.rb()]", json!([42, 8]));
    // Met first, the call leaves the address on the other type's symbol.
    t.compare(&[&table, &caller, &archive], &flags, "[e.ra(),e.rb()]", json!([-1, 8]));
}

const LOADER: &str = "const fs=require('fs'),read=i=>new WebAssembly.Module(fs.readFileSync(process.argv[i]));\
const memory=new WebAssembly.Memory({initial:2}),table=new WebAssembly.Table({initial:16,element:'anyfunc'});\
const g=(value,mutable)=>new WebAssembly.Global({value:'i32',mutable:!!mutable},value);\
const at=(m,t)=>({memory,__indirect_function_table:table,__memory_base:g(m),__table_base:g(t),__stack_pointer:g(65536,1)});\
const lib=new WebAssembly.Instance(read(1),{env:at(0,0)}).exports;table.set(8,lib.f);\
const GOT=new Proxy({},{get:()=>g(1024,1),has:()=>true});\
const e=new WebAssembly.Instance(read(2),{env:{...at(1024,4),f:lib.f},'GOT.mem':GOT,'GOT.func':{f:g(8,1)}}).exports;\
e.__wasm_apply_data_relocs?.();e.__wasm_call_ctors?.();console.log(";

/// wasm-ld checks a library function's type for direct calls only, and its
/// definition replaces a declaration's visibility.
#[test]
fn references_to_a_library_function_take_its_type_and_visibility() {
    let Some(t) = W::new() else { return };
    let library = t.obj("f", "int f(int a) { return a * 2; }", PIC);
    let library = t.link_named(&[&library], &["-shared", "--experimental-pic"], LLD, "library.so");
    let table = "extern int f(); typedef int (*cb)(int); cb volatile table[1] = {(cb)f}; \
        int ra(void) { return table[0](21); }";
    let untyped = t.obj("untyped", table, &[PIC, &["-std=gnu17", "-Wno-deprecated-non-prototype"]].concat());
    let hidden = "__attribute__((visibility(\"hidden\"))) int f(int); int rb(void) { return f(4); }";
    let hidden = t.obj("hidden", hidden, PIC);
    let address = t.obj("address", "int f(int); int rc(int (*g)(int)) { return g == f; }", PIC);
    let wrong = t.obj("wrong", "int f(void); int rd(void) { return f(); }", PIC);
    for linker in LINKERS {
        for inputs in [[&library, &untyped], [&untyped, &library]] {
            let module = t.link(&inputs, &["-shared", "--experimental-pic"], linker);
            assert_eq!(node(&[], &format!("{LOADER}e.ra())"), &[&library, &module]).trim(), "42", "{linker:?}");
        }
        for inputs in [[&library, &hidden, &address], [&hidden, &address, &library], [&address, &hidden, &library]] {
            let module = t.link(&inputs, &["-shared", "--experimental-pic"], linker);
            let values = node(&[], &format!("{LOADER}[e.rb(),e.rc(8)].join())"), &[&library, &module]);
            assert_eq!(values.trim(), "8,1", "{linker:?}");
        }
    }
    let inputs = [library.to_str().unwrap(), wrong.to_str().unwrap()];
    let result = t.fail(Linker::Bald, &[&["-shared", "--experimental-pic"], &inputs[..], &["-o", "x.wasm"]].concat());
    assert!(result.stderr.contains("type mismatch"), "{}", result.stderr);
}

/// The first stub library naming a symbol gives its dependencies, which
/// may name a global the linker makes.
#[test]
fn the_first_stub_library_gives_a_symbols_dependencies() {
    let Some(t) = W::new() else { return };
    let main = t.cc("main", "void js(void); int ra(void) { js(); return 1; }");
    let first = t.cc("first", "int dep1(void) { return 1; }");
    let second = t.cc("second", "int dep2(void) { return 2; }");
    let stub = |name: &str, text: &str| {
        let path = t.path(name);
        std::fs::write(&path, text).unwrap();
        path
    };
    let one = stub("one.so", "#STUB\njs: dep1\n");
    let two = stub("two.so", "#STUB\njs: dep2\n");
    let both = stub("both.so", "#STUB\njs: dep2\njs: dep1\n");
    let stack = stub("stack.so", "#STUB\njs: __stack_pointer\n");
    for linker in LINKERS {
        let exports = |stubs: &[&std::path::PathBuf]| {
            let module = t.link(&[stubs, &[&main, &first, &second]].concat(), &["--export=ra"], linker);
            export_kinds(&module).join(" ")
        };
        for (stubs, wanted, other) in [
            (&[&one, &two][..], "dep1", "dep2"),
            (&[&two, &one], "dep2", "dep1"),
            (&[&both, &two], "dep1", "dep2"),
            (&[&stack], "__stack_pointer", "dep1"),
        ] {
            let exports = exports(stubs);
            assert!(exports.contains(wanted) && !exports.contains(other), "{linker:?} {stubs:?}: {exports}");
        }
    }
}

/// `-r --wrap` keeps the wrapped symbol and its wrapper apart when a
/// reference to either is weak.
#[test]
fn partial_links_wrap_weak_references() {
    let Some(t) = W::new() else { return };
    let weak = "__attribute__((weak)) int";
    let wrapper = t.cc("wrapper", "int __real_x(void); int __wrap_x(void) { return __real_x() * 100 + 10; }");
    let weak_x = t.cc("weak_x", &format!("{weak} x(void); int ra(void) {{ return x ? x() : -1; }}"));
    let weak_wrap = format!("{weak} __wrap_x(void); int ra(void) {{ return __wrap_x ? __wrap_x() : -1; }}");
    let weak_wrap = t.cc("weak_wrap", &weak_wrap);
    let user = t.cc("user", "int x(void); int rb(void) { return x(); }");
    let x = t.cc("x", "int x(void) { return 12; }");
    let plain = t.cc("plain", "int __wrap_x(void) { return 103; }");
    for linker in LINKERS {
        let partial = t.partial(&[&wrapper, &weak_x], &["--wrap=x"], linker);
        t.compare(&[&partial, &x], &["--export=ra"], "e.ra()", json!(1210));
        for inputs in [&[&weak_wrap, &user][..], &[&weak_wrap, &x, &user]] {
            let partial = t.partial(inputs, &["--wrap=x"], linker);
            t.compare(&[&partial, &plain], &["--export=ra", "--export=rb"], "[e.ra(),e.rb()]", json!([103, 103]));
        }
    }
}
