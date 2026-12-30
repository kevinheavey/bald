use crate::harness::{IMPORT_DYNAMIC, W, diagnostics, execute_with, listing};
use bald_test_support_wasm_objects::{LINKERS, Linker};
use bald_test_support_wasm_objects::{is_custom, parts};
use serde_json::json;

/// What an assembly file has to say to be linked with thread-locals or shared memory.
const FEATURES: &str = ".section .custom_section.target_features,\"\",@\n.int8 2\n\
                        .int8 43\n.int8 7\n.ascii \"atomics\"\n.int8 43\n.int8 11\n.ascii \"bulk-memory\"\n";

const DATA_IMPORTS: &str = "(()=>{const memory=new WebAssembly.Memory({initial:2});new Int32Array(memory.buffer)[16]=21;\
                            return {env:{memory,twice:n=>n*2},\"GOT.mem\":{value:new WebAssembly.Global({value:\"i32\",mutable:true},64)}}})()";

#[test]
fn pic_static_link() {
    let Some(t) = W::new() else { return };
    let a = t.pic("a", "extern int value; extern int twice(int); int (*volatile ptr)(int)=twice; int result(void) { return ptr(value); }");
    let b = t.pic("b", "int value=21; int twice(int x) { return x*2; }");
    t.compare_with(&[a, b], &["--export=result"], "e.result()", json!(42), "{}");
}

#[test]
fn dynamic_data_import_in_static_module() {
    let Some(t) = W::new() else { return };
    let a = t.pic(
        "dynamic",
        "extern int value, local; extern int twice(int); int result(void) { return twice(value)+local; }",
    );
    let local = t.cc("local", "int local=2;");
    let flags = ["--export=result", IMPORT_DYNAMIC, "--import-memory"];
    t.compare_with(&[a, local], &flags, "e.result()", json!(44), DATA_IMPORTS);
    // As in wasm-ld, __wasm_apply_data_relocs stores an imported address that
    // non-PIC data holds; only code needs a GOT relocation.
    let b = t.cc(
        "absolute",
        "extern int value; int *ptr=&value; struct { int a; int *p; } s={1,&value+1}; \
         int result(void) { return *ptr+(s.p-ptr); }",
    );
    t.compare_with(&[b], &flags, "(e.__wasm_apply_data_relocs(), e.result())", json!(22), DATA_IMPORTS);
    let c = t.cc("absolute_code", "extern int value; int *address(void) { return &value; }");
    for linker in LINKERS {
        let failed =
            t.try_link(linker, std::slice::from_ref(&c), &["--export=address", IMPORT_DYNAMIC], &t.path("bad.wasm"));
        assert!(!failed.ok(), "{linker:?}");
        assert!(
            failed.stderr.contains(
                "relocation R_WASM_MEMORY_ADDR_SLEB cannot be used against symbol `value`; recompile with -fPIC"
            ),
            "{linker:?}: {}",
            failed.stderr
        );
    }
    // Weak undefined data is the loader's to supply too, in code and data.
    let weak = t.pic(
        "weak_dynamic",
        "__attribute__((weak)) extern int value; int *ptr=&value; \
         int result(void) { return (&value ? value : 0)+(ptr ? *ptr : 0); }",
    );
    t.compare_with(
        std::slice::from_ref(&weak),
        &flags,
        "(e.__wasm_apply_data_relocs(), e.result())",
        json!(42),
        DATA_IMPORTS,
    );
    // The module still describes itself to the loader in dylink.0, weak
    // import included.
    let dylink: Vec<Vec<_>> = LINKERS
        .iter()
        .map(|&linker| {
            let out = t.link(std::slice::from_ref(&weak), &flags, linker);
            parts(&out).into_iter().filter(|(k, p)| is_custom(*k, p, "dylink.0")).collect()
        })
        .collect();
    assert_eq!(dylink[0].len(), 1);
    assert_eq!(dylink[0], dylink[1]);
}

/// Like wasm-ld, `--unresolved-symbols=import-dynamic` compiles LTO inputs
/// PIC, so their code reaches imported data, weak or strong, through GOT.mem
/// imports.
#[test]
fn dynamic_imports_compile_lto_as_pic() {
    let Some(t) = W::new() else { return };
    let source = "extern int wd __attribute__((weak)); extern int sd; int ext(int); int local_data=40; \
                  static int helper(int x){return x+1;} int (*volatile fp)(int)=helper; int (*volatile ep)(int)=ext; \
                  int lf(int x){return x*3;} \
                  int result(void){int (*volatile g)(int)=lf; return (&wd?wd:7)+sd+ext(1)+fp(2)+g(3)+local_data+(ep==0);}";
    let imports = "(()=>{const memory=new WebAssembly.Memory({initial:2});new Int32Array(memory.buffer)[16]=21;\
                   return {env:{memory,ext:x=>x+100},\"GOT.mem\":{wd:new WebAssembly.Global({value:\"i32\",mutable:true},64),\
                   sd:new WebAssembly.Global({value:\"i32\",mutable:true},64)},\"GOT.func\":{ext:new WebAssembly.Global({value:\"i32\",mutable:true},0)}}})()";
    for mode in ["full", "thin"] {
        let obj = t.obj(&format!("dynamic_lto_{mode}"), source, &[&format!("-flto={mode}")]);
        let mut names = Vec::new();
        for linker in LINKERS {
            let flags = ["--export=result", IMPORT_DYNAMIC, "--import-memory"];
            let out = t.link(std::slice::from_ref(&obj), &flags, linker);
            assert_eq!(
                execute_with(&out, "(e.__wasm_apply_data_relocs(), e.result())", imports),
                json!(21 + 21 + 101 + 3 + 9 + 40 + 1),
                "{mode} {linker:?}"
            );
            names.push(execute_with(&out, "WebAssembly.Module.imports(m).map(i=>i.module+'.'+i.name).sort()", imports));
        }
        assert_eq!(names[0], names[1], "{mode}");
        assert!(names[0].as_array().unwrap().contains(&json!("GOT.mem.wd")), "{mode}");
    }
}

/// As in wasm-ld, non-PIC data holds the loader's table index for an
/// imported function, from its GOT.func import, stored by
/// `__wasm_apply_data_relocs`; the module's own table has no slot for it, so
/// defined functions keep wasm-ld's slots. Explicitly named imports count
/// too.
#[test]
fn dynamic_function_address_in_static_module() {
    let Some(t) = W::new() else { return };
    let a = t.cc(
        "dynamic_function",
        "int x(void); __attribute__((import_name(\"imp\"))) int named(void); \
         int defined(void) { return 4; } __attribute__((visibility(\"hidden\"))) int hidden(void) { return 5; } \
         int (*fx)(void) = &x; int (*fd)(void) = &defined; int (*fh)(void) = &hidden; int (*fn)(void) = &named; \
         long px(void) { return (long)fx; } long pd(void) { return (long)fd; } long ph(void) { return (long)fh; } \
         long pn(void) { return (long)fn; } long pcode(void) { return (long)&defined; } int cx(void) { return x(); }",
    );
    let imports = "{env:{x:()=>6,imp:()=>7},\"GOT.func\":{x:new WebAssembly.Global({value:\"i32\",mutable:true},40),\
                   named:new WebAssembly.Global({value:\"i32\",mutable:true},41)}}";
    let flags =
        ["--export=px", "--export=pd", "--export=ph", "--export=pn", "--export=pcode", "--export=cx", IMPORT_DYNAMIC];
    t.compare_with(
        &[a],
        &flags,
        "(e.__wasm_apply_data_relocs(), [e.px(),e.pd(),e.ph(),e.pn(),e.pcode(),e.cx()])",
        json!([40, 1, 2, 41, 1, 6]),
        imports,
    );
    // Code cannot take the address without -fPIC.
    let b = t.cc("dynamic_function_code", "int x(void); long px(void) { return (long)&x; }");
    for linker in LINKERS {
        let failed =
            t.try_link(linker, std::slice::from_ref(&b), &["--export=px", IMPORT_DYNAMIC], &t.path("bad.wasm"));
        assert!(!failed.ok(), "{linker:?}");
        assert!(
            failed
                .stderr
                .contains("relocation R_WASM_TABLE_INDEX_SLEB cannot be used against symbol `x`; recompile with -fPIC"),
            "{linker:?}: {}",
            failed.stderr
        );
    }
}

/// A loader supplies the address of `x`, so an index relative to this module's
/// table entries cannot reach it. As in wasm-ld, that is an error.
#[test]
fn relative_table_index_of_imported_function() {
    let Some(t) = W::new() else { return };
    let source = "__attribute__((visibility(\"hidden\"))) int x(void); long get(void) { return (long)&x; }";
    for target in ["wasm32", "wasm64"] {
        let flag = format!("--target={target}-unknown-unknown");
        let object = t.compile("relative_function.c", source, &[&flag, "-O1", "-fPIC"]);
        let width: &[&str] = if target == "wasm64" { &["-mwasm64"] } else { &[] };
        let flags = [&["--export=get", IMPORT_DYNAMIC], width].concat();
        for linker in LINKERS {
            let failed = t.try_link(linker, std::slice::from_ref(&object), &flags, &t.path("bad.wasm"));
            assert!(!failed.ok(), "{linker:?} {target}");
            let kind = if target == "wasm64" { "TABLE_INDEX_REL_SLEB64" } else { "TABLE_INDEX_REL_SLEB" };
            let message = format!("relocation R_WASM_{kind} is not supported against an undefined symbol `x`");
            assert!(failed.stderr.contains(&message), "{linker:?} {target}: {}", failed.stderr);
        }
    }
}

/// The same in a module that a loader places. If the code also called `x`, Bald
/// gave the import a table entry of its own, and so another address than
/// other modules see.
#[test]
fn relative_table_index_of_called_import() {
    let Some(t) = W::new() else { return };
    let object = t.asm(
        "called_import",
        ".globaltype __table_base, i32, immutable\n.functype x () -> (i32)\n.section .text.get,\"\",@\n.globl get\n\
         .type get,@function\nget:\n.functype get () -> (i32)\nglobal.get __table_base\ni32.const x@TBREL\ni32.add\n\
         call x\ni32.add\nend_function\n",
    );
    for mode in ["--shared", "--pie"] {
        let flags = [mode, "--experimental-pic", "--export=get", IMPORT_DYNAMIC];
        for linker in LINKERS {
            let failed = t.try_link(linker, std::slice::from_ref(&object), &flags, &t.path("bad.wasm"));
            assert!(!failed.ok(), "{linker:?} {mode}");
            let message = "relocation R_WASM_TABLE_INDEX_REL_SLEB is not supported against an undefined symbol `x`";
            assert!(failed.stderr.contains(message), "{linker:?} {mode}: {}", failed.stderr);
        }
    }
}

/// Threads have their own copies of `x` in shared memory, at addresses that a
/// pointer in data cannot name.
#[test]
fn relative_pointer_to_thread_local() {
    let Some(t) = W::new() else { return };
    let object = t.assembled(
        "relative_thread_local",
        &format!(
            "{}{FEATURES}",
            ".section .tdata.x,\"T\",@\n.hidden x\n.globl x\n.type x,@object\n.p2align 2\nx:\n .int32 1\n .size x, 4\n\
         .section .data.p,\"\",@\n.globl p\n.type p,@object\n.p2align 2\np:\n .int32 x-p\n .size p, 4\n"
        ),
        &["-matomics", "-mbulk-memory"],
    );
    let shared = ["--experimental-pic", "--shared", "--no-gc-sections"];
    let linked = t.try_link(Linker::Bald, std::slice::from_ref(&object), &shared, &t.path("alone.wasm"));
    assert!(linked.ok(), "{}", linked.stderr);
    let threads = [&shared[..], &["--shared-memory", "--max-memory=1048576"]].concat();
    for linker in LINKERS {
        let failed = t.try_link(linker, std::slice::from_ref(&object), &threads, &t.path("bad.wasm"));
        assert!(!failed.ok(), "{linker:?}");
        if matches!(linker, Linker::Bald) {
            let message = "a relative pointer cannot reach x, which each thread has at another address";
            assert!(failed.stderr.contains(message), "{}", failed.stderr);
        }
    }
}

/// No thread stores an address for a missing thread-local variable, so the
/// global that holds null is a constant.
#[test]
fn missing_thread_local_address_is_constant() {
    let Some(t) = W::new() else { return };
    let object = t.assembled(
        "missing_thread_local",
        &format!(
            "{}{FEATURES}",
            ".weak x\n.section .text.result,\"\",@\n.globl result\n.type result,@function\n\
         result:\n .functype result () -> (i32)\n global.get x@GOT@TLS\n end_function\n"
        ),
        &["-matomics", "-mbulk-memory"],
    );
    let flags = ["--export=result", "--shared-memory", "--max-memory=1048576"];
    t.compare_with(std::slice::from_ref(&object), &flags, "e.result()", json!(0), "{}");
    let out = t.link(std::slice::from_ref(&object), &flags, Linker::Bald);
    let globals: Vec<_> = parts(&out).into_iter().filter(|&(kind, _)| kind == 6).collect();
    // One i32 that nothing can change, and that starts as zero.
    assert_eq!(globals.len(), 1);
    assert_eq!(globals[0].1, [1, 0x7f, 0, 0x41, 0, 0x0b]);
}

/// As in wasm-ld, PIC output, and non-PIC output against a symbol that
/// import-dynamic imports, reject an absolute table index or memory address
/// in code, function or data, wasm32 or wasm64, with one error per
/// relocation in scan order, naming the demangled symbol.
#[test]
fn absolute_relocations_against_dynamic_symbols() {
    let Some(t) = W::new() else { return };
    let cases = [
        ("dynamic_data_address", "extern int d; long get(void) { return (long)&d; }", "c"),
        ("dynamic_data_load", "extern int d; int get(void) { return d; }", "c"),
        ("dynamic_weak_data", "__attribute__((weak)) extern int d; int get(void) { return d; }", "c"),
        (
            "dynamic_both",
            "namespace n { extern int d; int f(int); }\nextern \"C\" long get() { return n::d + (long)&n::f; }",
            "c++",
        ),
        (
            "dynamic_several_functions",
            "extern int a, b, c; __attribute__((noinline)) int one(void) { return a; }\n\
             __attribute__((noinline)) int two(void) { return b; } int get(void) { return two() + one() + c; }",
            "c",
        ),
    ];
    for (name, source, language) in cases {
        for target in ["wasm32", "wasm64"] {
            let target_flag = format!("--target={target}-unknown-unknown");
            let o = t.compile(&format!("{name}.src"), source, &[&target_flag, "-x", language, "-O1"]);
            let width: &[&str] = if target == "wasm64" { &["-mwasm64"] } else { &[] };
            let variants: [&[&str]; 3] = [
                &[IMPORT_DYNAMIC],
                &[IMPORT_DYNAMIC, "--no-demangle"],
                &["--experimental-pic", "--pie", "--import-memory", IMPORT_DYNAMIC],
            ];
            for flags in variants {
                let all = [&["--export=get"], width, flags].concat();
                let errors: Vec<_> = LINKERS
                    .iter()
                    .map(|&linker| {
                        let p = t.try_link(linker, std::slice::from_ref(&o), &all, &t.path(&format!("{name}.wasm")));
                        assert!(!p.ok(), "{linker:?} {name} {target} {flags:?}");
                        diagnostics(&p)
                    })
                    .collect();
                assert_eq!(errors[0], errors[1], "{name} {target} {flags:?}");
                assert!(errors[1][0].contains("recompile with -fPIC"), "{name} {target} {flags:?}");
            }
        }
    }
}

/// Like functions, globals need an explicit import name to be imported
/// without an undefined-symbol policy; a module alone is not enough, and the
/// env module is not special.
#[test]
fn explicit_import_name_exempts_undefined_globals() {
    let Some(t) = W::new() else { return };
    let body = ".functype result () -> (i32)\n.section .text.result,\"\",@\n.globl result\n.type result,@function\n\
                result:\n.functype result () -> (i32)\n";
    let module_only = t.asm(
        "global_module_only",
        &format!(".globaltype gx, i32, immutable\n.import_module gx, foo\n{body}global.get gx\nend_function\n"),
    );
    let named = t.asm("global_env_named", &format!(
            ".globaltype gy, i32, immutable\n.import_module gy, env\n.import_name gy, bar\n{body}global.get gy\nend_function\n"
        ));
    for linker in LINKERS {
        let failed = t.try_link(
            linker,
            std::slice::from_ref(&module_only),
            &["--export=result"],
            &t.path("global-imports.wasm"),
        );
        assert!(!failed.ok(), "{linker:?}");
        assert!(failed.stderr.contains("undefined symbol: gx"), "{linker:?}");
        let out = t.link(std::slice::from_ref(&module_only), &["--export=result", "--allow-undefined"], linker);
        assert_eq!(execute_with(&out, "e.result()", "{foo:{gx:41}}"), 41);
        let out = t.link(std::slice::from_ref(&named), &["--export=result"], linker);
        assert_eq!(execute_with(&out, "e.result()", "{env:{bar:42}}"), 42);
        let out = t.link(std::slice::from_ref(&named), &["--experimental-pic", "--shared", "--export=result"], linker);
        assert!(listing(&out).0.iter().any(|i| i == "env.bar:global"), "{linker:?}");
    }
}
