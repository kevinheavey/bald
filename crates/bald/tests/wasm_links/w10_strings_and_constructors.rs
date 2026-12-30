//! Links Bald got wrong: string addends past their string, section bounds
//! of thread-local sections, constructors that are missing or in a
//! discarded COMDAT, and stub dependencies an archive member satisfies.

use crate::harness::{BALD, LLD, W, trapped};
use serde_json::json;

/// A pointer one past a merged string is the string's address plus the
/// addend, as in wasm-ld. Looking the target up at that input offset found
/// whatever string the partial link had put next.
#[test]
fn merged_string_addends_past_the_end_keep_their_string() {
    let Some(t) = W::new() else { return };
    let flags = ["-O2", "-Wno-string-plus-int"];
    let p = t.obj(
        "span_p",
        "const char *pr[2] = {\"hello\", \"hello\" + sizeof \"hello\"};\n\
         int pspan(void) { return (int)(pr[1] - pr[0]); }",
        &flags,
    );
    let q = t.obj(
        "span_q",
        "const char *qr[2] = {\"lo\", \"lo\" + sizeof \"lo\"};\n\
         int qspan(void) { return (int)(qr[1] - qr[0]); }",
        &flags,
    );
    let partial = t.partial(&[&p, &q], &[], BALD);
    for input in [&[&p, &q][..], &[&partial]] {
        let flags = ["--export=pspan", "--export=qspan"];
        t.compare(input, &flags, "[e.pspan(),e.qspan()]", json!([6, 3]));
    }
}

/// Thread-local inputs all go to `.tdata`, so their own section name
/// bounds nothing (wasm-ld defines no `__start_`/`__stop_` for them).
#[test]
fn thread_local_sections_have_no_section_bounds() {
    let Some(t) = W::new() else { return };
    let object = t.obj(
        "tls_bounds",
        "__attribute__((section(\"tsec\"))) _Thread_local int x = 5;\n\
         extern char __start_tsec[] __attribute__((weak)), __stop_tsec[] __attribute__((weak));\n\
         long s(int i) { return i == 2 ? x : i ? (long)__stop_tsec : (long)__start_tsec; }",
        &["-pthread", "-matomics", "-mbulk-memory"],
    );
    let flags = ["--export=s", "--shared-memory", "--import-memory", "--max-memory=1048576"];
    let memory = "{env:{memory:new WebAssembly.Memory({initial:2,maximum:16,shared:true})}}";
    t.compare_with(&[&object], &flags, "[e.s(0),e.s(1),e.s(2)]", json!([0, 0, 5]), memory);
}

/// Live thread-locals don't make bounds for dropped data of the same section name.
#[test]
fn live_thread_locals_keep_no_section_bounds() {
    let Some(t) = W::new() else { return };
    let threads = ["-pthread", "-matomics", "-mbulk-memory"];
    let object = t.obj(
        "tls_and_dropped",
        "__attribute__((section(\"tsec\"))) _Thread_local int x = 5;\n\
         extern char __start_tsec[] __attribute__((weak)), __stop_tsec[] __attribute__((weak));\n\
         long s(int i) { return i == 2 ? x : i ? (long)__stop_tsec : (long)__start_tsec; }",
        &threads,
    );
    let dropped = t.obj("dropped", "__attribute__((section(\"tsec\"))) int y = 6;", &threads);
    let flags = ["--export=s", "--shared-memory", "--import-memory", "--max-memory=1048576"];
    let memory = "{env:{memory:new WebAssembly.Memory({initial:2,maximum:16,shared:true})}}";
    t.compare_with(&[&object, &dropped], &flags, "[e.s(0),e.s(1),e.s(2)]", json!([0, 0, 5]), memory);
}

/// A constructor that is a missing weak function calls its trap stub, as
/// in wasm-ld; Bald panicked for want of its index.
#[test]
fn missing_weak_constructors_call_trap_stubs() {
    let Some(t) = W::new() else { return };
    let constructors = t.compile(
        "weak_constructor.ll",
        "target triple = \"wasm32-unknown-unknown\"\n@st = global i32 0\n\
         @llvm.global_ctors = appending global [1 x { i32, ptr, ptr }] \
         [{ i32, ptr, ptr } { i32 100, ptr @extctor, ptr null }]\n\
         declare extern_weak void @extctor()\n\
         define i32 @get() {\n  %v = load i32, ptr @st\n  ret i32 %v\n}\n",
        &["--target=wasm32", "-O1"],
    );
    let provider = t.obj("weak_constructor_provider", "extern int st;\nvoid extctor(void) { st += 5; }", &[]);
    let library = t.archive("libweak_constructor.a", &[&provider]);
    for extra in [None, Some(&library)] {
        let inputs: Vec<_> = [Some(&constructors), extra].into_iter().flatten().collect();
        t.compare(&inputs, &["--export=get"], &trapped("e.get()"), json!(true));
    }
    t.compare(&[&constructors, &provider], &["--export=get"], "e.get()", json!(5));
}

/// A global constructor in a discarded COMDAT resolves to the kept copy
/// and still runs, as in wasm-ld; only a local one goes with its group.
#[test]
fn global_constructors_in_discarded_comdats_still_run() {
    let Some(t) = W::new() else { return };
    let object = |name: &str, data: &str, step: u32, getter: &str| {
        t.compile(
            &format!("{name}.ll"),
            &format!(
                "target triple = \"wasm32-unknown-unknown\"\n$ctorf = comdat any\n{data}\n\
                 @llvm.global_ctors = appending global [1 x {{ i32, ptr, ptr }}] \
                 [{{ i32, ptr, ptr }} {{ i32 100, ptr @ctorf, ptr null }}]\n\
                 define weak void @ctorf() comdat {{\n  %v = load i32, ptr @st\n  %w = add i32 %v, {step}\n\
                   store i32 %w, ptr @st\n  ret void\n}}\n{getter}"
            ),
            // -O0: optimization folds the constructor into `st`.
            &["--target=wasm32", "-O0"],
        )
    };
    let a = object(
        "comdat_ctor_a",
        "@st = global i32 0",
        1,
        "define i32 @get() {\n  %v = load i32, ptr @st\n  ret i32 %v\n}\n",
    );
    let b = object("comdat_ctor_b", "@st = external global i32", 10, "");
    t.compare(&[&a, &b], &["--export=get"], "e.get()", json!(2));
    t.compare(&[&b, &a], &["--export=get"], "e.get()", json!(20));
    // `a` keeps the group, but only `b` lists the constructor. `-r` lost it.
    let source = "define weak void @ctorf() comdat {\n  store i32 7, ptr @st\n  ret void\n}\n\
         define i32 @get() {\n  call void @use(ptr @ctorf)\n  %v = load i32, ptr @st\n  ret i32 %v\n}\n\
         define void @use(ptr %p) {\n  ret void\n}\n";
    let unlisted = t.compile(
        "comdat_ctor_unlisted.ll",
        &format!("target triple = \"wasm32-unknown-unknown\"\n$ctorf = comdat any\n@st = global i32 0\n{source}"),
        &["--target=wasm32", "-O0"],
    );
    for (inputs, expected) in [([&a, &b], 2), ([&unlisted, &b], 7)] {
        t.compare(&inputs, &["--export=get"], "e.get()", json!(expected));
        let partial = t.partial(&inputs, &[], BALD);
        t.compare(&[&partial], &["--export=get"], "e.get()", json!(expected));
    }
}

/// A member extracted only for dead code keeps no constructor of its own, but
/// one that it lists and a live file has runs for the member too, as in wasm-ld.
#[test]
fn unused_archive_members_run_the_constructors_that_stay() {
    let Some(t) = W::new() else { return };
    let object = |name: &str, attribute: &str, rest: &str| {
        let source = format!(
            "extern volatile int count;\n__attribute__(({attribute} weak)) void shared(void) {{ ++count; }}\n{rest}"
        );
        t.obj(name, &source, &[])
    };
    let member = |name: &str| {
        let own =
            format!("__attribute__((constructor)) static void own(void) {{ count += 10; }}\nvoid {name}(void) {{}}\n");
        object(name, "constructor,", &own)
    };
    let library = t.archive("libshared_ctor.a", &[&member("one"), &member("two")]);
    let main = |name: &str, attribute: &str, code: &str| {
        let rest = format!(
            "volatile int count;\nvoid one(void), two(void);\nvoid dead(void) {{ one(); two(); }}\n\
             int get(void) {{ {code} return count; }}\n"
        );
        object(name, attribute, &rest)
    };
    let listed = main("shared_ctor_listed", "constructor,", "");
    let called = main("shared_ctor_called", "", "if (count > 100) shared();");
    let absent = main("shared_ctor_absent", "", "");
    let used = main("shared_ctor_used", "", "one();");
    for (object, expected) in [(&listed, 3), (&called, 2), (&absent, 0), (&used, 12)] {
        t.compare(&[object, &library], &["--export=get"], "e.get()", json!(expected));
    }
}

/// A stub library's dependencies apply only to a symbol that stays
/// undefined: an archive member defining it needs none of them.
#[test]
fn stub_dependencies_wait_for_archive_members() {
    let Some(t) = W::new() else { return };
    let main = t.obj("stub_main", "int host(int);\nint state;\nint t(void) { return host(4) + state; }", &[]);
    let host = t.obj("stub_host", "int host(int x) { return x + 100; }", &[]);
    let dep = t.obj(
        "stub_dep",
        "extern int state;\nint dep(int x) { return x * 3; }\n\
         __attribute__((constructor)) static void init(void) { state = 1000; }",
        &[],
    );
    let libhost = t.archive("libstubhost.a", &[&host]);
    let libdep = t.archive("libstubdep.a", &[&dep]);
    let missing = t.path("missing.so");
    std::fs::write(&missing, "#STUB\nhost: missing\n").unwrap();
    let depends = t.path("depends.so");
    std::fs::write(&depends, "#STUB\nhost: dep\n").unwrap();
    for inputs in
        [vec![&main, &missing, &libhost], vec![&main, &libhost, &missing], vec![&main, &depends, &libdep, &libhost]]
    {
        for linker in [BALD, LLD] {
            let out = t.link(&inputs, &["--export=t"], linker);
            assert_eq!(crate::harness::execute(&out, "e.t()"), json!(104), "{linker:?} {inputs:?}");
        }
    }
}
