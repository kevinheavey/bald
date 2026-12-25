use crate::harness::{BALD, LLD, W, execute, execute_with, function_names, listing, lto_helper, p, read};
use bald_test_support_wasm_objects::execute_modules;
use serde_json::json;
use std::collections::BTreeMap;
use std::collections::BTreeSet;
use std::path::PathBuf;

#[test]
fn start_lib_lazy_native_and_bitcode() {
    let Some(w) = W::new() else { return };
    let mut entry = PathBuf::new();
    for mode in [&[][..], &["-flto=full"], &["-flto=thin"]] {
        entry = w.obj("entry", "extern int middle(void); int result(void){return middle();}", mode);
        let middle = w.obj("middle", "extern int last(void); int middle(void){return last();}", mode);
        let last = w.obj("last", "int last(void){return 42;}", mode);
        let unused = w.obj("unused", "extern int missing(void); int unused(void){return missing();}", mode);
        // As in wasm-ld, an unterminated --start-lib runs to the end.
        for linker in [BALD, LLD] {
            for (partial, end) in [(false, true), (true, true), (false, false), (true, false)] {
                let mut inputs =
                    vec![entry.clone(), "--start-lib".into(), unused.clone(), middle.clone(), last.clone()];
                if end {
                    inputs.push("--end-lib".into());
                }
                let inputs: Vec<&str> = inputs.iter().map(|input| p(input)).collect();
                let combined = w.path("startlib.o");
                let inputs = if partial {
                    w.run_ok(linker, &[&["-r"][..], &inputs, &["-o", p(&combined)]].concat());
                    vec![p(&combined)]
                } else {
                    inputs
                };
                let out = w.path("startlib.wasm");
                w.run_ok(linker, &[&["--no-entry", "--export=result"][..], &inputs, &["-o", p(&out)]].concat());
                assert_eq!(execute(&out, "e.result()"), json!(42), "{mode:?} {linker:?} {partial} {end}");
            }
        }
    }
    for linker in [BALD, LLD] {
        let stray = w.fail(linker, &[p(&entry), "--end-lib", "-o", p(&w.path("stray.wasm"))]);
        assert!(stray.stderr.contains("stray --end-lib"), "{linker:?}: {}", stray.stderr);
    }
}

#[test]
fn lazy_archive_transitive_and_unused_member() {
    let Some(w) = W::new() else { return };
    let a = w.cc("a", "extern int middle(void); int result(void) { return middle(); }");
    let b = w.cc("b", "extern int last(void); int middle(void) { return last(); }");
    let c = w.cc("long_archive_member_name", "int last(void) { return 42; }");
    let d = w.cc("unused", "extern int missing(void); int unused(void) { return missing(); }");
    let archive = w.archive("libhelpers.a", &[&d, &c, &b]);
    w.compare(&[&a, &archive], &["--export=result"], "e.result()", json!(42));
}

const HOOK_IMPORTS: &str = "(()=>{globalThis.calls=[];return {env:{hook:v=>calls.push(v)}}})()";

/// As in wasm-ld, a member extracted only for dead code contributes no
/// constructors; --whole-archive or a live definition from the member keeps
/// them.
#[test]
fn archive_member_constructors_need_a_live_definition() {
    let Some(w) = W::new() else { return };
    let lib = w.cc(
        "ctor_lib",
        "int def_fn(void); int lib_func(void) { return 1; } int unused_lib_func(void) { return def_fn(); }",
    );
    let ctor = w.cc(
        "ctor_member",
        "extern void hook(int); int def_fn(void) { return 2; } \
         __attribute__((constructor)) static void init(void) { hook(99); }",
    );
    let archive = w.archive("libctors.a", &[&lib, &ctor]);
    let only_lib = "int lib_func(void); int result(void) { return lib_func(); }";
    for (source, inputs, expected) in [
        (only_lib, &[p(&archive)][..], json!([1, []])),
        (only_lib, &["--whole-archive", p(&archive), "--no-whole-archive"], json!([1, [99]])),
        (
            "int lib_func(void), def_fn(void); int result(void) { return lib_func() + def_fn(); }",
            &[p(&archive)],
            json!([3, [99]]),
        ),
    ] {
        let main = w.cc("ctor_main", source);
        for linker in [BALD, LLD] {
            let out = w.link(
                &[&[p(&main)][..], inputs].concat(),
                &["--export=result", "--export=__wasm_call_ctors", "--allow-undefined"],
                linker,
            );
            let calls = execute_with(&out, "(e.__wasm_call_ctors(), [e.result(), calls])", HOOK_IMPORTS);
            assert_eq!(calls, expected, "{linker:?} {inputs:?}");
        }
    }
}

/// wasm-ld roots only global NO_STRIP symbols, so a member extracted for
/// dead code keeps neither its constructors nor a local `used` static. bald
/// keeps that static only once the member is live.
#[test]
fn local_no_strip_does_not_make_archive_member_live() {
    let Some(w) = W::new() else { return };
    let lib = w.cc(
        "used_lib",
        "int dead_fn(void); int lib_func(void) { return 1; } int unused_lib_func(void) { return dead_fn(); }",
    );
    let member = w.cc(
        "used_member",
        "extern void hook(int); int dead_fn(void) { return 2; } \
         __attribute__((used)) static int keepme[4] = {0x5eed1, 0x5eed2, 0x5eed3, 0x5eed4}; \
         __attribute__((constructor)) static void init(void) { hook(40); }",
    );
    let archive = w.archive("libused.a", &[&lib, &member]);
    let keepme: Vec<u8> = [0x5eed1u32, 0x5eed2, 0x5eed3, 0x5eed4].iter().flat_map(|v| v.to_le_bytes()).collect();
    for (source, expected) in [
        ("int lib_func(void); int result(void) { return lib_func(); }", json!([1, []])),
        ("int lib_func(void), dead_fn(void); int result(void) { return lib_func() + dead_fn(); }", json!([3, [40]])),
    ] {
        let main = w.cc("used_main", source);
        let live = expected[1] != json!([]);
        for linker in [BALD, LLD] {
            let out = w.link(
                &[&main, &archive],
                &["--export=result", "--export=__wasm_call_ctors", "--allow-undefined"],
                linker,
            );
            let calls = execute_with(&out, "(e.__wasm_call_ctors(), [e.result(), calls])", HOOK_IMPORTS);
            assert_eq!(calls, expected, "{linker:?}");
            if !live || linker == BALD {
                let kept = read(&out).windows(keepme.len()).any(|window| window == keepme);
                assert_eq!(kept, live, "{linker:?}");
            }
        }
    }
}

/// As in wasm-ld, -u NAME extracts the archive member that defines NAME but
/// does not keep NAME alive for garbage collection.
#[test]
fn undefined_option_extracts_without_rooting() {
    let Some(w) = W::new() else { return };
    let caller = w.cc("u_caller", "int result(void) { return 42; }");
    let member = w.cc(
        "u_member",
        "int helper(void) { return 7; } \
         __attribute__((export_name(\"extracted\"))) int extracted(void) { return 21; }",
    );
    let archive = w.archive("u.a", &[&member]);
    for inputs in [[&caller, &archive], [&caller, &member]] {
        for linker in [BALD, LLD] {
            let out = w.link(&inputs, &["--export=result", "-u", "helper"], linker);
            assert_eq!(execute(&out, "[e.result(), e.extracted()]"), json!([42, 21]), "{linker:?} {inputs:?}");
            assert!(!function_names(&out).values().any(|name| name == "helper"), "{linker:?} {inputs:?}");
        }
    }
}

#[test]
fn archive_member_order_with_multiple_unresolved_symbols() {
    let Some(w) = W::new() else { return };
    let caller = w.cc("caller", "extern int a(void),b(void),chosen(void); int result(void){return a()+b()+chosen();}");
    let a = w.cc("first", "__attribute__((weak,noinline)) int chosen(void){return 21;} int a(void){return 21;}");
    let b = w.cc("second", "__attribute__((weak,noinline)) int chosen(void){return 99;} int b(void){return 0;}");
    for (index, (members, expected)) in [([&a, &b], 42), ([&b, &a], 120)].into_iter().enumerate() {
        let archive = w.archive(&format!("order{index}.a"), &members);
        // Several members are eligible at once. A symbol index must retain
        // bald's member encounter order, including weak-definition choice.
        for roots in [&[][..], &["-ua", "-ub"], &["-ub", "-ua"]] {
            let out = w.link(&[&caller, &archive], &[&["--export=result"][..], roots].concat(), BALD);
            assert_eq!(execute(&out, "e.result()"), json!(expected), "{roots:?}");
        }
    }
}

#[test]
fn bsd_and_thin_archives() {
    let Some(w) = W::new() else { return };
    let a = w.cc("a", "extern int helper(void); int result(void) { return helper(); }");
    let b = w.cc("helper_with_a_long_member_name", "int helper(void) { return 42; }");
    for (style, flags) in [("bsd", &["--format=bsd", "rcs"][..]), ("thin", &["rcsT"])] {
        let archive = w.path(&format!("{style}.a"));
        w.llvm_ar(&[flags, &[p(&archive), p(&b)]].concat());
        w.compare(&[&a, &archive], &["--export=result"], "e.result()", json!(42));
    }
}

/// Repeated inactive members exercise the shared archive fan-out without
/// requiring a large compiler workload. Only one helper is extracted.
#[test]
fn shared_archive_pool_extracts_one_of_many_members() {
    let Some(w) = W::new() else { return };
    let a = w.cc("a", "extern int helper(void); int result(void) { return helper(); }");
    let b = w.cc("b", "int helper(void) { return 42; }");
    let archive = w.path("many.a");
    w.llvm_ar(&[&["qc", p(&archive)][..], &vec![p(&b); 70]].concat());
    for threads in ["--threads=1", "--threads=2"] {
        let out = w.link(&[&a, &archive], &["--export=result", threads], BALD);
        assert_eq!(execute(&out, "e.result()"), json!(42));
    }
}

fn compile_variants<'a>(w: &W, prefix: &str, sources: &[(&'a str, &str)]) -> BTreeMap<(&'a str, bool), PathBuf> {
    let mut objects = BTreeMap::new();
    for &(name, source) in sources {
        let label = format!("{prefix}_{name}");
        objects.insert((name, false), w.cc(&label, source));
        objects.insert((name, true), w.obj(&format!("{label}_lto"), source, &["-flto"]));
    }
    objects
}

/// wasm-ld keeps the weak definition it meets first. The second member
/// defines weak `value` before its reference to `other` extracts the first
/// member, and weak `data` after it, so `value` comes from the member
/// listed second and `data` from the one listed first. The same holds in
/// bitcode, native or not, where a module's functions precede its
/// variables, and against a native definition.
#[test]
fn equally_weak_definitions_keep_the_first_met() {
    let Some(w) = W::new() else { return };
    let sources = [
        (
            "first",
            "__attribute__((weak)) int value(void) { return 1; } \
             __attribute__((weak)) int data = 2; int other(void) { return 3; }",
        ),
        (
            "second",
            "__attribute__((weak)) int value(void) { return 10; } int other(void); \
             int use(void) { return other(); } int entry(void) { return 4; } \
             __attribute__((weak)) int data = 20;",
        ),
        (
            "main",
            "int entry(void); __attribute__((weak)) int value(void); \
             __attribute__((weak)) extern int data; \
             int result(void) { return entry() * 1000 + value() * 100 + data; }",
        ),
    ];
    let objects = compile_variants(&w, "weak_met", &sources);
    let mut results = Vec::new();
    for bitcode in [&[][..], &["main"], &["first", "second"], &["second"], &["main", "first", "second"]] {
        let object = |name| &objects[&(name, bitcode.contains(&name))];
        let [first, second, main] = ["first", "second", "main"].map(object);
        for members in [[first, second], [second, first]] {
            let archive = w.archive("weak_met.a", &members);
            for inputs in [
                vec![p(main), p(&archive)],
                vec![p(&archive), p(main)],
                vec![p(main), "--start-lib", p(members[0]), p(members[1]), "--end-lib"],
            ] {
                let outputs = [LLD, BALD].map(|linker| w.link(&inputs, &["--export=result"], linker));
                let values = execute_modules(&outputs, "e.result()", "{}");
                assert_eq!(values[1], values[0], "{bitcode:?} {inputs:?}");
                results.push(values[0].clone());
            }
        }
    }
    assert!(results.contains(&json!(5002)), "{results:?}");
}

/// Links each input order with every object native, then each in bitcode in
/// turn, then all in bitcode, against wasm-ld 23, and relinks both linkers'
/// -r output with wasm-ld. `lib` names the archive of `members` and
/// `start-lib` the members between --start-lib and --end-lib. Returns the
/// results.
fn lazy_variants(
    w: &W,
    prefix: &str,
    sources: &[(&str, &str)],
    members: &[&str],
    orders: &[&[&str]],
) -> BTreeSet<String> {
    let names: Vec<&str> = sources.iter().map(|(name, _)| *name).collect();
    let mut variants: Vec<Vec<&str>> = vec![vec![]];
    variants.extend(names.iter().map(|name| vec![*name]));
    variants.push(names);
    let objects = compile_variants(w, prefix, sources);
    let mut results = BTreeSet::new();
    for bitcode in &variants {
        let object = |name| &objects[&(name, bitcode.contains(&name))];
        let member_paths: Vec<&str> = members.iter().map(|m| p(object(m))).collect();
        let archive = w.archive(&format!("{prefix}.a"), &member_paths);
        for order in orders {
            let mut inputs: Vec<&str> = Vec::new();
            for name in *order {
                match *name {
                    "lib" => inputs.push(p(&archive)),
                    "start-lib" => {
                        inputs.push("--start-lib");
                        inputs.extend(&member_paths);
                        inputs.push("--end-lib");
                    }
                    name => inputs.push(p(object(name))),
                }
            }
            let flags = &["--export=result"];
            let relinked = [BALD, LLD].map(|linker| {
                let partial = w.partial(&inputs, &[], linker);
                let output = partial.with_extension("wasm");
                // wasm-ld records its output filename in the module's name section.
                std::fs::rename(w.link(&[partial], flags, LLD), &output).unwrap();
                output
            });
            let direct = [LLD, BALD].map(|linker| w.link(&inputs, flags, linker));
            let outputs = [direct, relinked].concat();
            let values = execute_modules(&outputs, "e.result()", "{}");
            for (path, value) in outputs[1..].iter().zip(&values[1..]) {
                assert_eq!(value, &values[0], "{path:?} {order:?} {bitcode:?}");
            }
            results.insert(values[0].to_string());
        }
    }
    results
}

/// wasm-ld meets the inputs in order: a strong reference to a name an
/// archive member offers extracts the member at once, so a weak definition
/// met later loses to it, while a weak definition met before the reference
/// replaces the lazy name and extracts nothing. A weak reference does not
/// extract.
#[test]
fn reference_extracts_before_a_later_weak_definition() {
    let Some(w) = W::new() else { return };
    let sources = [
        ("member", "int value(void) { return 1; } int data = 2;"),
        ("main", "int value(void); extern int data; int result(void) { return value() * 10 + data; }"),
        ("later", "__attribute__((weak)) int value(void) { return 3; } __attribute__((weak)) int data = 4;"),
        ("weakref", "__attribute__((weak)) int value(void); int maybe(void) { return value ? value() : 5; }"),
    ];
    let orders: &[&[&str]] = &[
        &["lib", "main", "later"],
        &["main", "lib", "later"],
        &["lib", "later", "main"],
        &["later", "lib", "main"],
        &["lib", "weakref", "later", "main"],
        &["weakref", "lib", "main", "later"],
        &["start-lib", "main", "later"],
    ];
    let results = lazy_variants(&w, "lazy_weak", &sources, &["member"], orders);
    assert_eq!(results, BTreeSet::from(["12".to_owned(), "34".to_owned()]));
}

/// `result` references `y`, then `x`. The second member, extracted for `y`,
/// defines `x` too, so wasm-ld never extracts the first member, which also
/// defines `x`, whether or not a weak `y` comes later.
#[test]
fn member_extracted_first_leaves_other_providers_lazy() {
    let Some(w) = W::new() else { return };
    let sources = [
        ("p", "int x(void) { return 10; }"),
        ("n", "int y(void) { return 1; } int x(void) { return 20; }"),
        ("main", "int y(void); int x(void); int result(void) { int a = y(); return a * 100 + x(); }"),
        ("later", "__attribute__((weak)) int y(void) { return 3; }"),
    ];
    let orders: &[&[&str]] = &[&["lib", "main"], &["lib", "main", "later"], &["start-lib", "main", "later"]];
    let results = lazy_variants(&w, "lazy_first", &sources, &["p", "n"], orders);
    assert_eq!(results, BTreeSet::from(["120".to_owned()]));
}

/// wasm-ld 23 keeps the weak definition it meets first, bitcode or native,
/// and then writes an invalid module when the other has another signature:
/// the IR definition is untyped when met, so the native one joins it rather
/// than becoming a variant. bald keeps the same definition and traps the
/// mismatched call.
#[test]
fn the_first_weak_definition_wins_over_a_mismatched_one() {
    let Some(w) = W::new() else { return };
    bald_test_support_host_tools::skip_unless!(lto_helper());
    let bitcode = w.obj(
        "weak_sig_bitcode",
        "__attribute__((weak)) int f(int x){return x+1;} int narrow(void){return f(1);}",
        &["-flto"],
    );
    let native = w.cc(
        "weak_sig_native",
        "__attribute__((weak)) long long f(long long x,int y){return x+y+100;} int wide(void){return (int)f(1,2);}",
    );
    let expression = "[e.narrow,e.wide].map(f=>{try{return f()}catch(_){return \"trap\"}})";
    for (order, expected) in [([&bitcode, &native], json!([2, "trap"])), ([&native, &bitcode], json!(["trap", 103]))] {
        let out = w.link(&order, &["--export=narrow", "--export=wide"], BALD);
        assert_eq!(execute(&out, expression), expected, "{order:?}");
    }
}

/// `-u g` alone would extract `first`, and it two members that need each
/// other. `both` defines `f` and `g`, so wasm-ld extracts nothing else.
#[test]
fn members_that_need_each_other_stay_out_with_what_needed_them() {
    let Some(t) = W::new() else { return };
    let start = t.obj("cycle_start", "int f(void); int _start(void){return f();}", &[]);
    let members = [
        ("cycle_first", "int h(void); __attribute__((weak)) int g(void){return h();}"),
        ("cycle_h", "int i(int); int h(void){return i(0);}"),
        ("cycle_i", "int h(void); int host(void); int i(int x){return x ? h() : host();}"),
        ("cycle_both", "int f(void){return 7;} int g(void){return 8;}"),
    ]
    .map(|(name, source)| t.obj(name, source, &[]));
    let inputs = [&[p(&start), "--start-lib"][..], &members.each_ref().map(|m| p(m)), &["--end-lib"]].concat();
    for gc in ["--gc-sections", "--no-gc-sections"] {
        let flags = ["-u", "g", "--export=_start", "--allow-undefined", gc];
        let [bald, lld] = [BALD, LLD].map(|linker| {
            let out = t.path(&format!("cycle_{linker:?}.wasm"));
            t.run_ok(linker, &[&inputs[..], &flags, &["-o", p(&out)]].concat());
            assert_eq!(execute(&out, "e._start()"), 7, "{linker:?}");
            listing(&out)
        });
        assert_eq!(lld.0, Vec::<String>::new());
        assert_eq!(bald, lld, "{gc}");
    }
}

/// An object has its COMDAT groups before its symbols are processed. While
/// it waits for the members it needs, their copies of its inline functions
/// are discarded and define nothing, so a reference can extract the first
/// member that offers the function. Seen in Swift's Foundation.
#[test]
fn discarded_comdat_copies_do_not_satisfy_references() {
    let Some(w) = W::new() else { return };
    let inline = "extern \"C\" __attribute__((noinline)) inline int shared(void){return 1;}";
    for mode in [&["-fno-exceptions"][..], &["-fno-exceptions", "-flto"]] {
        let obj = |name: &str, source: &str| w.obj_with("clang++", name, &format!("extern \"C\" {{ {source} }}"), mode);
        let main = obj("main", "int outer(void); int run(void){return outer();}");
        // Refers to `inner` before it defines `shared`.
        let outer = "int inner(void); int outer(void){return inner();} int more(void){return shared();}";
        let outer = w.obj_with("clang++", "outer", &format!("{inline} extern \"C\" {{ {outer} }}"), mode);
        let inner = "int last(void); int inner(void){return shared()+last();}";
        let inner = w.obj_with("clang++", "inner", &format!("{inline} extern \"C\" {{ {inner} }}"), mode);
        let last = obj("last", "int shared(void); int last(void){return shared();}");
        let offer = "__attribute__((export_name(\"loaded\"),used)) int loaded(void){return shared();}";
        let offer = w.obj_with("clang++", "offer", &format!("{inline} extern \"C\" {{ {offer} }}"), mode);
        let first = w.archive("libfirst.a", &[&offer, &last, &inner]);
        let second = w.archive("libsecond.a", &[&outer]);
        w.compare(
            &[&main, &first, &second],
            &["--export=run"],
            "[e.run(),Object.keys(e).includes('loaded')]",
            json!([2, true]),
        );
    }
}
