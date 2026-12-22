//! Non-PIC-mode wasm links against a PIC shared library: imports, startup
//! fixups and execution.

use bald_test_support_wasm_objects::{LINKERS, Linker, Scratch, execute};
use std::path::PathBuf;

const PIC: &[&str] = &["-O2", "-fPIC", "-fvisibility=default"];

/// `side.so`, linked by the reference wasm-ld, and `main.o`, whose `run`
/// reads `side_var` directly or through a data pointer and may reference
/// an absent `missing`.
fn inputs(t: &Scratch, pointers: bool, missing: bool) -> [PathBuf; 2] {
    let side = t.compile("side", "int side_var=7; int side_fn(int x){return x+1;}", PIC);
    let side = t.link_with(Linker::Lld, &[side], &["-shared", "--experimental-pic"], "side.so");
    let mut source = String::from("int side_fn(int); extern int side_var; ");
    source.push_str(if pointers {
        "int *ptr=&side_var; int run(int x){return side_fn(x)+*ptr;}"
    } else {
        "int run(int x){return side_fn(x)+side_var;}"
    });
    if missing {
        source.push_str("extern int missing(int); int absent(void){return missing(1);}");
    }
    [t.compile("main", &source, PIC), side]
}

#[test]
fn dynamic_main_imports_functions_data_and_runs_initializers() {
    let Some(t) = Scratch::new(&["clang"], true) else { return };
    let imports =
        "{env:{side_fn:x=>x+1},\"GOT.mem\":{side_var:new WebAssembly.Global({value:\"i32\",mutable:true},4096)}}";
    let run = "(()=>{new DataView(e.memory.buffer).setUint32(4096,7,true);\
               if(e.__wasm_apply_data_relocs)e.__wasm_apply_data_relocs();e.__wasm_call_ctors();\
               return [WebAssembly.Module.imports(m).map(i=>i.module+\".\"+i.name).sort(),e.run(5)]})()";
    for pointers in [false, true] {
        let objects = inputs(&t, pointers, false);
        for policy in [&[][..], &["--unresolved-symbols=import-dynamic"]] {
            for linker in [Linker::Lld, Linker::Bald] {
                let flags = [
                    &["-Bdynamic", "--export=run", "--export=__wasm_call_ctors"][..],
                    &["--export-if-defined=__wasm_apply_data_relocs"],
                    policy,
                ]
                .concat();
                let out = t.link_with(linker, &objects, &flags, "out.wasm");
                let result = execute(&out, run, imports);
                assert_eq!(
                    result,
                    serde_json::json!([["GOT.mem.side_var", "env.side_fn"], 13]),
                    "{linker:?} pointers={pointers} {policy:?}"
                );
            }
        }
    }
}

#[test]
fn static_input_mode_and_unprovided_symbols_still_fail() {
    let Some(t) = Scratch::new(&["clang"], true) else { return };
    let objects = inputs(&t, false, true);
    for linker in LINKERS {
        for (flags, message) in [(&["-Bstatic"][..], "static"), (&["-Bdynamic", "--export=absent"], "missing")] {
            let result = t.try_link(linker, &objects, &[flags, &["--export=run"]].concat(), "bad.wasm");
            assert!(!result.status.success(), "{linker:?} {flags:?}");
            assert!(String::from_utf8_lossy(&result.stderr).contains(message), "{linker:?} {flags:?}");
        }
    }
}

/// Only what a library defines gets its address from the loader: another
/// imported function has a slot in the module's own table, in ordinary and
/// PIC code and in data, as without any library.
#[test]
fn functions_no_library_defines_keep_table_slots() {
    let Some(t) = Scratch::new(&["clang"], true) else { return };
    let [_, side] = inputs(&t, false, false);
    let source = "int host(int); int side_fn(int); int (*table[])(int)={host,side_fn};\
                  int (*volatile p)(int); int run(int x){p=host; return table[0](x)+p(x)*100;}";
    let imports = "{env:{host:x=>x+2,side_fn:x=>x},\"GOT.func\":\
                   {side_fn:new WebAssembly.Global({value:\"i32\",mutable:true},0)}}";
    for (name, args) in [("absolute", &["-O2"][..]), ("pic", PIC)] {
        let objects = [t.compile(name, source, args), side.clone()];
        for policy in ["--allow-undefined", "--import-undefined"] {
            let flags = ["-Bdynamic", "--export=run", policy];
            let outputs = LINKERS.map(|linker| {
                let out = t.link_with(linker, &objects, &flags, "slots.wasm");
                assert_eq!(execute(&out, "e.run(5)", imports), serde_json::json!(707), "{linker:?} {name} {policy}");
                std::fs::read(out).unwrap()
            });
            assert!(outputs[0] == outputs[1], "{name} {policy}");
        }
    }
}

/// A library's definition satisfies a weak reference, called directly or
/// through data; a weak function that nothing defines stays null.
#[test]
fn a_library_satisfies_weak_references() {
    let Some(t) = Scratch::new(&["clang"], true) else { return };
    let [_, side] = inputs(&t, false, false);
    let source = "__attribute__((weak)) int side_fn(int), none(int);\n\
                  int (*table[])(int)={side_fn,none}; int (*volatile p)(int);\n\
                  int run(int x){p=table[0]; int found=p?1:0; p=table[1]; found+=p?10:0;\n\
                  return found*100+CALL+(none?none(x):0);}";
    let imports = "{env:{side_fn:x=>x+1},\"GOT.func\":\
                   {side_fn:new WebAssembly.Global({value:\"i32\",mutable:true},7)}}";
    let run = "(()=>{e.__wasm_apply_data_relocs();return e.run(5)})()";
    for (name, args) in [("data", &["-O2"][..]), ("pic", PIC)] {
        // Non-PIC code may not take the address itself.
        let guarded = if name == "pic" { "(side_fn?side_fn(x):0)" } else { "side_fn(x)" };
        let objects = [t.compile(name, &source.replace("CALL", guarded), args), side.clone()];
        for policy in [&[][..], &["--unresolved-symbols=import-dynamic"]] {
            let flags = [&["-Bdynamic", "--export=run"][..], policy].concat();
            let outputs = LINKERS.map(|linker| {
                let out = t.link_with(linker, &objects, &flags, "weak.wasm");
                assert_eq!(execute(&out, run, imports), serde_json::json!(106), "{linker:?} {name} {policy:?}");
                std::fs::read(out).unwrap()
            });
            assert!(outputs[0] == outputs[1], "{name} {policy:?}");
        }
    }
}
