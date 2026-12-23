//! Stub-library data in PIC links, and --wrap names that chain or name a
//! lazy symbol, compared with wasm-ld.

use crate::harness::{BALD, LLD, W, execute, export_kinds, listing, node_json, p};

/// A `#STUB` library declares the data symbols a loader provides, as it
/// does functions: `-pie` and `-shared` import such data through GOT.mem.
#[test]
fn stub_libraries_supply_data_to_pic_links() {
    let Some(t) = W::new() else { return };
    let object =
        t.obj("stub_data", "extern int earr[]; int get(void){return earr[1];}", &["-fPIC", "-fvisibility=default"]);
    let stub = t.path("stub_data.so");
    std::fs::write(&stub, "#STUB\nearr\n").unwrap();
    for mode in [&["-pie", "--no-entry", "--export=get"][..], &["-shared"]] {
        let [bald, lld] = [BALD, LLD].map(|linker| {
            let out = t.path(&format!("stub_data_{linker:?}.wasm"));
            let args = [&["--experimental-pic"][..], mode, &[p(&object), p(&stub), "-o", p(&out)]].concat();
            t.run_ok(linker, &args);
            listing(&out)
        });
        assert!(lld.0.contains(&"GOT.mem.earr:global".to_owned()), "{lld:?}");
        assert_eq!(bald, lld, "{mode:?}");
    }
}

/// wasm-ld maps the names of each --wrap in command-line order, so a later
/// `--wrap=f` sends `__real_f` to `f` even after `--wrap=__real_f` wrapped it.
#[test]
fn a_later_wrap_takes_over_its_real_name() {
    let Some(t) = W::new() else { return };
    let object = t.obj(
        "wrap_chain",
        "int f(void){return 1;} int __real_f(void); int __wrap_f(void){return 1000;}\n\
         int _start(void){return f() + __real_f() * 1000 + 1;}",
        &["-O0"],
    );
    let wraps = ["--wrap=__real_f", "--wrap=f"];
    let results = [BALD, LLD].map(|linker| {
        let out = t.path(&format!("wrap_chain_{linker:?}.wasm"));
        t.run_ok(linker, &[&wraps[..], &["--export=_start", p(&object), "-o", p(&out)]].concat());
        execute(&out, "e._start()")
    });
    assert_eq!(results[0], 2001);
    assert_eq!(results[0], results[1]);
}

/// `__real_foo` of a function only an unextracted archive member defines is
/// weak to calls, which trap, but an explicit --export of it is missing.
#[test]
fn exporting_the_real_name_of_a_lazy_wrapped_function_fails() {
    let Some(t) = W::new() else { return };
    let member = t.obj("lazy_foo", "int foo(int a){return a+10;}", &[]);
    t.llvm_ar(&["rcs", "lazy_foo.a", p(&member)]);
    let wrapper = t.obj("lazy_wrap", "int __real_foo(int); int __wrap_foo(int a){return __real_foo(a)*100;}", &[]);
    for linker in [BALD, LLD] {
        let out = t.path("lazy_real.wasm");
        let args = ["--no-entry", "lazy_foo.a", p(&wrapper), "--wrap=foo", "--export=__real_foo", "-o", p(&out)];
        let result = t.run(linker, &args);
        assert!(result.failed(), "{linker:?}: {}", result.stderr);
        assert!(result.stderr.contains("symbol exported via --export not found: __real_foo"), "{}", result.stderr);
    }
}

/// `-u f` and `--export=f` give wasm-ld no symbol for `f` to wrap, archive
/// or not, so `__real_f` stays an ordinary undefined function, imported.
#[test]
fn a_wrap_of_a_name_only_options_ask_for_does_nothing() {
    let Some(t) = W::new() else { return };
    let wrapper = t.obj(
        "wrap_unseen",
        "int __real_f(int);\nint __wrap_f(int x){return __real_f(x)+1;}\nint run(void){return __wrap_f(2);}",
        &[],
    );
    let unrelated = t.obj("wrap_unrelated", "int unrelated(void){return 1;}", &[]);
    t.llvm_ar(&["rcs", "wrap_unrelated.a", p(&unrelated)]);
    for option in ["--export=f", "--undefined=f"] {
        let flags = ["--wrap=f", option, "--export=run", "--allow-undefined"];
        for linker in [BALD, LLD] {
            let out = t.link(&[p(&wrapper), "wrap_unrelated.a"], &flags, linker);
            let result = crate::harness::execute_with(&out, "e.run()", "{env:{__real_f:x=>x*10}}");
            assert_eq!(result, 21, "{linker:?} {option}");
        }
    }
}

/// wasm-ld's `--wrap` of a data symbol moves its references to an undefined
/// function, which fails; with no reference but debug information, it changes
/// nothing and the link succeeds.
#[test]
fn a_wrap_of_unreferenced_data_does_nothing() {
    let Some(t) = W::new() else { return };
    let unused = t.obj("wrap_data", "int g = 5; int h(int x){return x+1;}", &["-g"]);
    let used = t.obj("wrap_used_data", "int g = 5; int h(int x){return x+g;}", &[]);
    for linker in [BALD, LLD] {
        let out = t.path(&format!("wrap_data_{linker:?}.wasm"));
        t.run_ok(linker, &["--no-entry", "--export=h", "--wrap=g", p(&unused), "-o", p(&out)]);
        assert_eq!(execute(&out, "e.h(1)"), 2, "{linker:?}");
    }
    let bald = t.run(BALD, &["--no-entry", "--export=h", "--wrap=g", p(&used), "-o", p(&t.path("used.wasm"))]);
    assert!(bald.failed() && bald.stderr.contains("--wrap requires a function symbol: g"), "{}", bald.stderr);
}

/// A definition that loses to the one `--wrap` moves away refers to nothing,
/// also when nothing is collected. So the wrapper may be missing.
#[test]
fn a_losing_wrapped_definition_needs_no_wrapper() {
    let Some(t) = W::new() else { return };
    let weak = t.obj("wrap_weak", "__attribute__((weak)) int f(void){return 1;}", &[]);
    let strong = t.obj("wrap_strong", "int f(void){return 2;} int _start(void){return 3;}", &[]);
    for inputs in [[&weak, &strong], [&strong, &weak]] {
        for linker in [BALD, LLD] {
            let out = t.path(&format!("wrap_losing_{linker:?}.wasm"));
            let args = ["--no-gc-sections", "--export=_start", "--wrap=f", p(inputs[0]), p(inputs[1]), "-o", p(&out)];
            t.run_ok(linker, &args);
            assert_eq!(listing(&out).0, Vec::<String>::new(), "{linker:?}");
            assert_eq!(execute(&out, "e._start()"), 3, "{linker:?}");
        }
    }
}

/// A reference that `--wrap` redirects has the visibility of the wrapper, not
/// of the wrapped name: the loader still gives the address of a missing
/// wrapper when the first reference to the wrapped function was hidden.
#[test]
fn a_hidden_reference_does_not_hide_the_missing_wrapper() {
    let Some(t) = W::new() else { return };
    let pic = &["-fPIC", "-fvisibility=default"][..];
    let hidden = t.obj(
        "wrap_hidden",
        "__attribute__((visibility(\"hidden\"))) void f(int*); int g(void){int x=5; f(&x); return x;}",
        pic,
    );
    let weak = t.obj(
        "wrap_weak_address",
        "__attribute__((weak)) void f(int*); int h(void){int x=5; if(!f) return -1; f(&x); return x;}",
        pic,
    );
    for inputs in [[&hidden, &weak], [&weak, &hidden]] {
        let [bald, lld] = [BALD, LLD].map(|linker| {
            let out = t.path(&format!("wrap_hidden_{linker:?}.wasm"));
            let flags = ["--no-entry", "--unresolved-symbols=import-dynamic", "--wrap=f", "--export=g", "--export=h"];
            t.run_ok(linker, &[&flags[..], &[p(inputs[0]), p(inputs[1]), "-o", p(&out)]].concat());
            listing(&out)
        });
        assert!(lld.0.contains(&"GOT.func.__wrap_f:global".to_owned()), "{lld:?}");
        assert_eq!(bald, lld);
    }
}

/// wasm-ld decides what to wrap once it has every member. A later weak
/// definition does not stop it from extracting `member`, the only file that
/// mentions the wrapped function, for the reference before it.
#[test]
fn a_member_that_a_later_definition_replaces_is_still_wrapped() {
    let Some(t) = W::new() else { return };
    let start = t.obj("late_wrap_start", "int a(void); int _start(void){return a();}", &[]);
    let member = t.obj("late_wrap_member", "int s(void); int a(void){return s() + 10;}", &[]);
    let later = t.obj("late_wrap_later", "__attribute__((weak)) int a(void){return 1;}", &[]);
    let wrapper = t.obj("late_wrap_wrapper", "int __wrap_s(void){return 3;}", &[]);
    t.llvm_ar(&["rcs", "late_wrap.a", p(&member)]);
    for linker in [BALD, LLD] {
        let out = t.path(&format!("late_wrap_{linker:?}.wasm"));
        let inputs = [p(&start), "late_wrap.a", p(&later), p(&wrapper)];
        t.run_ok(linker, &[&inputs[..], &["--wrap=s", "--export=_start", "-o", p(&out)]].concat());
        assert_eq!(execute(&out, "e._start()"), 13, "{linker:?}");
    }
}

/// With --wrap=f, calls to `__real_f` go to `f` even where the calling
/// object defines `__real_f` itself. If `f` is a missing weak function, they
/// trap as any call to one does.
#[test]
fn a_defined_real_function_gives_way_to_a_missing_weak_original() {
    let Some(t) = W::new() else { return };
    let real = t.obj(
        "defined_real",
        "__attribute__((noinline)) int __real_f(int x){__asm__ volatile(\"\"); return 21;}\n\
         __attribute__((export_name(\"real\"))) int real(int x){return __real_f(x);}",
        &[],
    );
    let weak = t.obj(
        "weak_original",
        "__attribute__((weak)) int f(int);\n\
         __attribute__((export_name(\"wrapped\"))) int wrapped(int x){return f(x);}",
        &[],
    );
    let wrapper = t.obj("weak_wrapper", "int __wrap_f(int x){return x+1;}", &[]);
    for inputs in [[&real, &weak, &wrapper], [&weak, &wrapper, &real]] {
        for gc in ["--gc-sections", "--no-gc-sections"] {
            for linker in [BALD, LLD] {
                let out = t.path(&format!("defined_real_{linker:?}.wasm"));
                let mut args = vec!["--no-entry", "--wrap=f", gc, "-o", p(&out)];
                args.extend(inputs.iter().map(|input| p(input)));
                t.run_ok(linker, &args);
                assert_eq!(execute(&out, "e.wrapped(4)"), 5, "{linker:?} {gc}");
                let trapped =
                    "(()=>{try{e.real(1);return 0}catch(x){return x instanceof WebAssembly.RuntimeError?1:2}})()";
                assert_eq!(execute(&out, trapped), 1, "{linker:?} {gc}");
            }
        }
    }
}

/// An input's own `__real_f` that nothing calls does not make the original
/// `f` needed without garbage collection: every reference to it is wrapped.
#[test]
fn an_unused_real_function_does_not_need_the_original() {
    let Some(t) = W::new() else { return };
    let caller =
        t.obj("wrapped_caller", "int f(int); __attribute__((export_name(\"x\"))) int x(void){return f(1);}", &[]);
    let wrapper = t.obj("own_real", "int __wrap_f(int x){return 5;} int __real_f(int x){return 7;}", &[]);
    for linker in [BALD, LLD] {
        let out = t.path(&format!("own_real_{linker:?}.wasm"));
        t.run_ok(linker, &["--no-entry", "--wrap=f", "--no-gc-sections", p(&caller), p(&wrapper), "-o", p(&out)]);
        assert_eq!(execute(&out, "e.x()"), 5, "{linker:?}");
    }
}

/// wasm-ld moves the names of each --wrap in turn, so where one --wrap names
/// another's wrapper, an --export follows the moves in command-line order.
#[test]
fn exports_follow_chained_wraps_in_order() {
    let Some(t) = W::new() else { return };
    let original = t.obj("chained_original", "int f(void){return 9;}", &[]);
    let wrapper = t.obj("chained_wrapper", "int __wrap_f(void){return 5;}", &[]);
    let outer = t.obj("chained_outer", "int __wrap___wrap_f(void){return 33;}", &[]);
    let caller = t.obj(
        "chained_exports_caller",
        "int f(void), __wrap_f(void); __attribute__((export_name(\"y\"))) int y(void){return f()*100+__wrap_f();}",
        &[],
    );
    let (inner, both) = ("__wrap_f:function".to_owned(), "__wrap___wrap_f:function".to_owned());
    for (wraps, export, expected) in [
        (["--wrap=f", "--wrap=__wrap_f"], "f", (&inner, 5)),
        (["--wrap=__wrap_f", "--wrap=f"], "f", (&both, 33)),
        (["--wrap=f", "--wrap=__wrap_f"], "__wrap_f", (&both, 33)),
        (["--wrap=__wrap_f", "--wrap=f"], "__wrap_f", (&both, 33)),
    ] {
        for flag in ["--export", "--export-if-defined"] {
            for inputs in [&[&original, &wrapper, &outer][..], &[&original, &wrapper, &outer, &caller]] {
                for linker in [BALD, LLD] {
                    let out = t.path(&format!("chained_exports_{linker:?}.wasm"));
                    let request = format!("{flag}={export}");
                    let mut args = vec!["--no-entry", wraps[0], wraps[1], request.as_str(), "-o", p(&out)];
                    args.extend(inputs.iter().map(|input| p(input)));
                    t.run_ok(linker, &args);
                    let exports = export_kinds(&out);
                    let wraps_exported: Vec<_> = exports.iter().filter(|e| e.contains("f:")).collect();
                    assert_eq!(wraps_exported, [expected.0], "{linker:?} {args:?}");
                    let call = format!("e.{}()", expected.0.trim_end_matches(":function"));
                    assert_eq!(execute(&out, &call), expected.1, "{linker:?} {args:?}");
                }
            }
        }
    }
}

/// Each --wrap moves a reference once, also to a wrapper that nothing
/// defines: `f` imports `__wrap_f` and `__wrap_f` imports `__wrap___wrap_f`.
#[test]
fn chained_wraps_import_each_missing_wrapper() {
    let Some(t) = W::new() else { return };
    let source = |callee: &str, export: &str| {
        format!(
            "int {callee}(void); __attribute__((export_name(\"{export}\"))) int {export}(void){{return {callee}();}}"
        )
    };
    let first = t.obj("chain_calls_f", &source("f", "x"), &[]);
    let second = t.obj("chain_calls_wrapper", &source("__wrap_f", "y"), &[]);
    let real = t.obj("chain_calls_real", &source("__real___wrap_f", "z"), &[]);
    let js = "const m=new WebAssembly.Module(require('fs').readFileSync(process.argv[1]));\
              const e=new WebAssembly.Instance(m,{env:{f:()=>1,__wrap_f:()=>2,__wrap___wrap_f:()=>3}}).exports;\
              console.log(JSON.stringify([e.x(),e.y(),e.z()]))";
    for wraps in [["--wrap=f", "--wrap=__wrap_f"], ["--wrap=__wrap_f", "--wrap=f"]] {
        for inputs in [[&first, &second, &real], [&real, &second, &first]] {
            for linker in [BALD, LLD] {
                let out = t.path(&format!("chained_missing_{linker:?}.wasm"));
                let mut args = vec!["--no-entry", "--allow-undefined", wraps[0], wraps[1], "-o", p(&out)];
                args.extend(inputs.iter().map(|input| p(input)));
                t.run_ok(linker, &args);
                assert_eq!(node_json(&[], js, &[&out]), serde_json::json!([2, 3, 2]), "{linker:?} {args:?}");
            }
        }
    }
    // No input names `__wrap_f`: only the first --wrap does.
    let js = js.replace("e.y(),", "");
    for inputs in [[&first, &real], [&real, &first]] {
        for linker in [BALD, LLD] {
            let out = t.path(&format!("chained_missing_{linker:?}.wasm"));
            let wraps = ["--wrap=f", "--wrap=__wrap_f"];
            let objects = inputs.map(|input| p(input));
            t.run_ok(linker, &[&["--no-entry", "--allow-undefined", "-o", p(&out)][..], &wraps, &objects].concat());
            assert_eq!(node_json(&[], &js, &[&out]), serde_json::json!([2, 2]), "{linker:?}");
        }
    }
}

/// `-r` output names each function once when one --wrap names another's
/// wrapper, and does not turn an input's own `__real_f` into `f`.
#[test]
fn partial_links_keep_chained_and_displaced_wrap_names_apart() {
    let Some(t) = W::new() else { return };
    let source = |callee: &str, export: &str| {
        format!(
            "int {callee}(void); __attribute__((export_name(\"{export}\"))) int {export}(void){{return {callee}();}}"
        )
    };
    let first = t.obj("partial_calls_f", &source("f", "x"), &[]);
    let second = t.obj("partial_calls_wrapper", &source("__wrap_f", "y"), &[]);
    let wrapper = t.obj("partial_wrapper", "int __wrap_f(void){return 5;}", &[]);
    let real = t.obj(
        "partial_own_real",
        "int __real_f(void){return 21;} __attribute__((weak)) int f(void);\n\
         __attribute__((export_name(\"x\"))) int x(void){return __real_f();}\n\
         __attribute__((export_name(\"y\"))) int y(void){return f();}",
        &["-O0"],
    );
    let original = t.obj("partial_original", "int f(void){return 9;}", &[]);
    let js = "const m=new WebAssembly.Module(require('fs').readFileSync(process.argv[1]));\
              const e=new WebAssembly.Instance(m,{env:{f:()=>1,__wrap_f:()=>2,__wrap___wrap_f:()=>3}}).exports;\
              console.log(JSON.stringify([e.x(),e.y()]))";
    let chained = ["--wrap=f", "--wrap=__wrap_f"];
    for (wraps, inputs, last, expected) in [
        (&chained[..], &[&first, &second][..], None, [2, 3]),
        (&chained, &[&wrapper, &first, &second], None, [5, 3]),
        (&chained[..1], &[&real], Some(&original), [9, 2]),
    ] {
        for linker in [BALD, LLD] {
            let partial = t.path(&format!("partial_wraps_{linker:?}.o"));
            let mut args = vec!["-r", "-o", p(&partial)];
            args.extend(wraps);
            args.extend(inputs.iter().map(|input| p(input)));
            t.run_ok(linker, &args);
            for last_linker in [BALD, LLD] {
                let out = t.path("partial_wraps.wasm");
                let mut args = vec!["--no-entry", "--allow-undefined", p(&partial), "-o", p(&out)];
                args.extend(last.map(|input| p(input)));
                t.run_ok(last_linker, &args);
                assert_eq!(node_json(&[], js, &[&out]), serde_json::json!(expected), "{linker:?} {last_linker:?}");
            }
        }
    }
}
