//! Stub-library data in PIC links, and --wrap names that chain or name a
//! lazy symbol, compared with wasm-ld.

use crate::harness::{BALD, LLD, W, execute, listing, p};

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
