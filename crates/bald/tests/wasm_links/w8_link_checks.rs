//! Links wasm-ld refuses or makes, which Bald got wrong: kinds that only
//! LLVM's symbol table or the link itself knows, memory near the address
//! limit, and report files written over earlier ones.

use crate::harness::{BALD, LLD, W};

/// A function reference meeting a data definition, both in full-LTO
/// bitcode, is a kind mismatch (wasm-ld: a type mismatch); merging the
/// modules hid it and the call trapped.
#[test]
fn lto_function_references_to_data_definitions_are_refused() {
    let Some(t) = W::new() else { return };
    for mode in ["-flto=full", "-flto=thin"] {
        let caller = t.obj("kind_caller", "int f0(void);\nint run(void) { return f0(); }", &["-O1", mode]);
        let data = t.obj("kind_data", "int f0 = 499;", &["-O1", mode]);
        for linker in [BALD, LLD] {
            let out = t.try_link(linker, &[&data, &caller], &["--export=run"], &t.path("kind.wasm"));
            assert!(!out.ok(), "{mode} {linker:?} linked");
            assert!(out.stderr.contains("mismatch") && out.stderr.contains("f0"), "{mode} {linker:?}: {}", out.stderr);
        }
    }
}

/// Data naming a global, function or table the link makes is a kind
/// mismatch, even where undefined symbols are allowed; it read address 0.
#[test]
fn data_references_to_linker_made_symbols_are_refused() {
    let Some(t) = W::new() else { return };
    for name in ["__stack_pointer", "__wasm_call_ctors", "__indirect_function_table"] {
        let source = format!("extern int {name};\nint run(void) {{ return {name}; }}");
        let object = t.obj(&format!("made_{name}"), &source, &["-O1"]);
        for linker in [BALD, LLD] {
            let out = t.try_link(linker, &[&object], &["--export=run", "--allow-undefined"], &t.path("made.wasm"));
            assert!(!out.ok(), "{name} {linker:?} linked");
            assert!(
                out.stderr.contains("mismatch") || out.stderr.contains("must be of type"),
                "{name} {linker:?}: {}",
                out.stderr
            );
        }
    }
}

/// wasm-ld reads `--global-base` as a signed 64-bit number; a base past it
/// made a wasm64 `__heap_end` wrap to 0.
#[test]
fn global_bases_past_the_signed_range_are_refused() {
    let Some(t) = W::new() else { return };
    let object = t.cc("base", "int x = 1;\nint run(void) { return x; }");
    for base in ["9223372036854775808", "18446744073709486080"] {
        let flags = ["--export=run", "-mwasm64", &format!("--global-base={base}")];
        for linker in [BALD, LLD] {
            assert!(!t.try_link(linker, &[&object], &flags, &t.path("base.wasm")).ok(), "{base} {linker:?}");
        }
    }
}

/// `--table-base` is a signed 64-bit number too. Links that never place a
/// table (`-r`, or wasm64 code that takes no function address) took a larger
/// one without a word.
#[test]
fn table_bases_past_the_signed_range_are_refused() {
    let Some(t) = W::new() else { return };
    let narrow = t.cc("table_base", "int x = 1;\nint run(void) { return x; }");
    let wide = t.obj("table_base64", "int x = 1;\nint run(void) { return x; }", &["--target=wasm64"]);
    for base in ["9223372036854775808", "18446744073709551615"] {
        let base = format!("--table-base={base}");
        for (object, flags) in [(&narrow, &["-r"][..]), (&wide, &["--export=run", "-mwasm64", "--no-entry"])] {
            for linker in [BALD, LLD] {
                let out = t.try_link(linker, &[object], &[flags, &[&base]].concat(), &t.path("table.wasm"));
                assert!(!out.ok(), "{flags:?} {base} {linker:?}");
                assert!(out.stderr.contains("number expected"), "{linker:?}: {}", out.stderr);
            }
        }
    }
}

/// A shared library's function and an object's variable of the same name are
/// a type mismatch in either order; Bald linked them, and the library's
/// calls to its function would have found an address.
#[test]
fn shared_library_functions_do_not_share_names_with_data() {
    let Some(t) = W::new() else { return };
    let function = t.pic("kind_function", "int f0(void) { return 1; }");
    let library = t.link_named(&[&function], &["-shared", "--no-entry", "--export=f0"], LLD, "libkind.so");
    let data = t.pic("kind_variable", "int f0 = 7;\nint *run(void) { return &f0; }");
    let same = t.pic("kind_same", "int f0(void) { return 2; }\nint run(void) { return f0(); }");
    for linker in [BALD, LLD] {
        for inputs in [[&data, &library], [&library, &data]] {
            let out = t.try_link(linker, &inputs, &["-pie", "--no-entry", "--export=run"], &t.path("kinds.wasm"));
            assert!(!out.ok(), "{linker:?} linked");
            assert!(out.stderr.contains("symbol type mismatch"), "{linker:?}: {}", out.stderr);
        }
        t.link(&[&same, &library], &["-pie", "--no-entry", "--export=run"], linker);
    }
}

/// The room an incremental link leaves after its data stops below 4 GiB:
/// data that fits links, as without the room.
#[test]
fn incremental_room_stops_at_the_address_limit() {
    let Some(t) = W::new() else { return };
    let object = t.obj("room", "int x[4] = {1, 2, 3, 4};\nint run(void) { return x[2]; }", &["-O1", "-g"]);
    for flags in [&["--incremental"][..], &["--no-incremental"]] {
        t.link_named(&[&object], &[&["--export=run", "--global-base=4294901760"], flags].concat(), BALD, "room.wasm");
    }
    t.link(&[&object], &["--export=run", "--global-base=4294901760"], LLD);
}

/// Room is spare: a wasm64 image's stops below the 16 GiB its memory may
/// ask for, and neither image's takes from an initial heap that fits.
#[test]
fn incremental_room_leaves_the_memory_limit_and_initial_heap() {
    let Some(t) = W::new() else { return };
    let source = "int x[4] = {1, 2, 3, 4};\nint run(void) { return x[2]; }";
    for (wide, limit) in [(false, 1u64 << 32), (true, 1 << 34)] {
        let target = if wide { "--target=wasm64" } else { "--target=wasm32" };
        let object = t.obj(&format!("room{limit}"), source, &[target, "-O0", "-g"]);
        let mode: &[&str] = if wide { &["-mwasm64"] } else { &[] };
        let heap = format!("--initial-heap={}", limit - 131072);
        let base = format!("--global-base={}", limit - 384);
        let cases: [&[&str]; 2] = [&[&heap], &[&base]];
        for flags in cases {
            for linker in [BALD, LLD] {
                let extra: &[&str] = if linker == BALD { &["--incremental"] } else { &[] };
                let flags = [mode, &["--no-entry", "--export=run"], flags, extra].concat();
                let out = t.link_named(&[&object], &flags, linker, "room.wasm");
                let (_, minimum, _, _) = crate::harness::memory_limits(&out, false);
                assert!(minimum <= limit >> 16, "{linker:?} {flags:?}: {minimum} pages");
            }
        }
    }
}

/// Report files written over earlier ones leave no copies of them behind.
#[test]
fn rewritten_report_files_leave_nothing_behind() {
    let Some(t) = W::new() else { return };
    let object = t.cc("reports", "int run(void) { return 1; }");
    for flags in [&["--no-incremental"][..], &["--incremental"]] {
        for _ in 0..3 {
            let flags = [&["--export=run", "--Map=map.txt", "--why-extract=why.txt"], flags].concat();
            assert!(t.try_link(BALD, &[&object], &flags, &t.path("reports.wasm")).ok());
        }
        let left: Vec<_> = std::fs::read_dir(t.dir())
            .unwrap()
            .map(|entry| entry.unwrap().file_name().to_string_lossy().into_owned())
            .filter(|name| name.contains(".bald-"))
            .collect();
        assert!(left.is_empty(), "{flags:?}: {left:?}");
    }
}

/// Code generation lowers a bitcode destructor to a `__cxa_atexit` call,
/// after LTO would have internalized and dropped a bitcode definition of
/// it; the definition stays (wasm-ld 23 links this).
#[test]
fn lto_keeps_a_bitcode_cxa_atexit_for_lowered_destructors() {
    let Some(t) = W::new() else { return };
    for mode in ["-flto=full", "-flto=thin"] {
        let destructor = t.obj(
            "atexit_user",
            "int seen;\n__attribute__((destructor)) static void d1(void) { seen = 1; }\nint run(void) { return 42; }",
            &["-O1", mode],
        );
        let atexit = t.obj(
            "atexit_definition",
            "int __cxa_atexit(void (*f)(void *), void *a, void *d) { return 0; }",
            &["-O1", mode],
        );
        let out = t.link(&[&destructor, &atexit], &["--export=run"], BALD);
        assert_eq!(crate::harness::execute(&out, "e.run()"), 42, "{mode}");
    }
}
