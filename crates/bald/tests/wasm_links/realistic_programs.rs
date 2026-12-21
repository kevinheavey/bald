use crate::support::imports;
use crate::support::{archive, compile, link_both, setup_with_ar};
use bald_test_support_wasm_reader::{export_names, section};

/// wasm-ld 23 registers the signatures named by an input's
/// `R_WASM_TYPE_INDEX_LEB` relocations (its `call_indirect`s) in the order of
/// those relocations, i.e. the order of the first indirect call through each
/// signature, before imports and function signatures.
#[test]
fn type_section_follows_first_type_relocation() {
    let Some(temp) = setup_with_ar() else { return };
    let dir = temp.path();
    let object = compile(
        dir,
        "calls",
        "typedef void (*f1)(int); typedef void (*f0)(void); typedef int (*f2)(int, int);\n\
         f1 a; f0 b; f2 c;\n\
         void g(void) { a(1); }\n\
         int _start(void) { g(); b(); return c(1, 2); }\n",
        &["-O1", "-fno-inline"],
    );
    let (reference, bald) = link_both(dir, &[], &[object]);
    let expected = section(&reference, 1, "");
    // (i32) -> (), then () -> (): the order of the first indirect calls.
    assert_eq!(expected.get(..7), Some(&[4, 0x60, 1, 0x7f, 0, 0x60, 0][..]), "{expected:02x?}");
    assert_eq!(section(&bald, 1, ""), expected, "type section");
}

/// This object defines just one symbol. Its indirect calls reference type
/// indices 1, 2 and 3, all of them outside that object's symbol table.
#[test]
fn dynamic_imports_skip_indirect_call_types() {
    let Some(temp) = setup_with_ar() else { return };
    let dir = temp.path();
    let object = compile(
        dir,
        "types",
        "int run(unsigned x) { ((void (*)(int))x)(1); ((void (*)(void))x)(); return ((int (*)(int, int))x)(1, 2); }",
        &["-O2"],
    );
    let (reference, bald) =
        link_both(dir, &["--no-entry", "--export=run", "--unresolved-symbols=import-dynamic"], &[object]);
    assert_eq!(imports(&bald), imports(&reference));
    assert_eq!(section(&bald, 1, ""), section(&reference, 1, ""));
    assert_eq!(section(&bald, 10, ""), section(&reference, 10, ""));
}

/// In a shared library, a called function that the library defines but may be
/// preempted (a default-visibility weak definition, such as a C++ inline method
/// or a C weak hook) is imported from `env` like an undefined one. wasm-ld 23
/// builds the import section in one walk of the symbol table, so those imports
/// keep their symbol order among the undefined ones: for `hook` (weak, defined)
/// called before the undefined `ext` it imports `env.hook` then `env.ext`.
#[test]
fn shared_library_function_imports_follow_symbol_order() {
    let Some(temp) = setup_with_ar() else { return };
    let dir = temp.path();
    let object = compile(
        dir,
        "hooks",
        "__attribute__((weak)) void hook(int x) {}\n\
         void ext(int);\n\
         void caller(int x) { hook(x); ext(x); }\n",
        &["-O2", "-fPIC", "-fvisibility=default"],
    );
    let (reference, bald) =
        link_both(dir, &["--experimental-pic", "-shared", "--unresolved-symbols=import-dynamic"], &[object]);
    let expected = imports(&reference);
    let functions: Vec<_> = expected.iter().filter(|i| *i == "env.hook" || *i == "env.ext").collect();
    assert_eq!(functions, ["env.hook", "env.ext"], "{expected:?}");
    assert_eq!(imports(&bald), expected);
}

/// wasm-ld 23 adds a shared library's exports to the symbol table, in export
/// order, when it reads the library. Given before the objects, the library
/// orders the function imports it provides (and with them the types) ahead
/// of the objects' own undefined names; given after, the objects' first
/// references order them.
#[test]
fn a_shared_library_before_objects_orders_the_imports_it_provides() {
    let Some(temp) = setup_with_ar() else { return };
    let dir = temp.path();
    let pic = ["-O1", "-fPIC", "-fvisibility=default"];
    let library = compile(
        dir,
        "lib",
        "int zdata = 1;\nint zfn(int x) { return x; }\nint mfn(int x) { return x + 1; }\n\
         int adata = 2;\nint afn(int x) { return x + 2; }\n",
        &pic,
    );
    let shared = dir.join("libx.so");
    let output = crate::support::link(true, &["--shared", "--experimental-pic"], &[library], &shared);
    assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
    let main = compile(
        dir,
        "main",
        "void print(int); void other(void); int afn(int); int mfn(int); int zfn(int);\n\
         extern int adata, zdata;\n\
         __attribute__((export_name(\"run\"))) void run(void) {\n\
           other(); print(afn(1) + mfn(2) + zfn(3) + adata + zdata);\n\
         }\n",
        &pic,
    );
    let args = ["--pie", "--experimental-pic", "--no-entry", "--import-memory", "--allow-undefined"];
    for (inputs, first) in [([shared.clone(), main.clone()], "env.zfn"), ([main, shared], "env.other")] {
        let (reference, bald) = link_both(dir, &args, &inputs);
        let expected = imports(&reference);
        assert!(expected.iter().any(|import| import == first), "{expected:?}");
        let functions: Vec<_> = expected.iter().filter(|i| i.starts_with("env.") && i.ends_with("fn")).collect();
        let library_first = first == "env.zfn";
        let order = if library_first { ["env.zfn", "env.mfn", "env.afn"] } else { ["env.afn", "env.mfn", "env.zfn"] };
        assert_eq!(functions, order, "{expected:?}");
        assert_eq!(imports(&bald), expected);
        assert!(reference == bald, "output differs with {inputs:?}");
    }
}

/// wasm-ld 23 adds a bitcode file's symbols to the symbol table when it reads
/// the file, at its command-line position, and the compiled LTO object then
/// defines those same entries; imports and exports follow that symbol order
/// (clanker-docs/compatibility.md promises wasm-ld's "input names in their first-seen
/// order").
#[test]
fn bitcode_symbols_keep_their_command_line_position() {
    let Some(temp) = setup_with_ar() else { return };
    let dir = temp.path();
    let bitcode = compile(
        dir,
        "a",
        "__attribute__((import_module(\"host\"), import_name(\"notify\"))) void notify(int);\n\
         __attribute__((export_name(\"ping\"))) void ping(int x) { notify(x); }\n",
        &["-O2", "-flto"],
    );
    let native = compile(
        dir,
        "b",
        "__attribute__((import_module(\"wasi\"), import_name(\"w\"))) int w(int);\n\
         __attribute__((export_name(\"pong\"))) int pong(int x) { return w(x); }\n",
        &["-O2"],
    );
    let (reference, bald) = link_both(dir, &["--no-entry"], &[bitcode, native]);
    assert_eq!(export_names(&reference), ["memory", "ping", "pong"]);
    assert_eq!(imports(&reference), ["host.notify", "wasi.w"]);
    assert_eq!(export_names(&bald), export_names(&reference), "exports");
    assert_eq!(imports(&bald), imports(&reference), "imports");
}

/// wasm-ld 23 reads an archive member by member and adds each member's defined
/// symbols to the symbol table then (as lazy symbols, extracting the member at
/// once if a symbol is already undefined), so a member extracted later keeps
/// the position its symbols got when the archive was read.
/// clanker-docs/compatibility.md promises wasm-ld's first-seen export order.
#[test]
fn archive_member_symbols_take_their_position_when_the_archive_is_read() {
    let Some(temp) = setup_with_ar() else { return };
    let dir = temp.path();
    let flags = ["-O1", "-fPIC", "-fvisibility=default"];
    let b = compile(dir, "b", "int b1(int x) { return x * 7; }\nint b2(int x) { return x * 8; }\n", &flags);
    let c = compile(dir, "c", "int c1(int x) { return x + 1; }\nint c2(int x) { return x - 2; }\n", &flags);
    let d = compile(dir, "d", "int b1(int);\nint d1(int x) { return b1(x); }\nint d2(int x) { return x; }\n", &flags);
    let lib = compile(dir, "lib", "int c1(int); int d1(int);\nint entry(void) { return c1(2) + d1(3); }\n", &flags);
    let members = archive(dir, "libm.a", &[b, c, d]);
    let (reference, bald) = link_both(dir, &["--experimental-pic", "-shared"], &[lib, members]);
    let expected = export_names(&reference);
    let functions: Vec<_> = expected.iter().filter(|e| e.len() == 2).collect();
    assert_eq!(functions, ["c1", "d1", "b1", "b2", "c2", "d2"], "{expected:?}");
    assert_eq!(export_names(&bald), expected);
}

/// wasm-ld 23 imports a function at the place of its live symbol in the
/// symbol table. A Rust program shows why that matters: the `wasi` crate's
/// `extern` block and wasi-libc declare `environ_get` and the like under
/// different symbol names, and the crate's declarations are read first but
/// usually collected. A dead symbol that shares the import does not move
/// it; without GC that symbol is live and does.
#[test]
fn a_collected_symbol_sharing_an_import_does_not_order_it() {
    let Some(temp) = setup_with_ar() else { return };
    let dir = temp.path();
    let early = compile(
        dir,
        "early",
        "__attribute__((import_module(\"host\"), import_name(\"late\"))) void early_late(void);\n\
         void unused(void) { early_late(); }\n",
        &["-O1"],
    );
    let main = compile(
        dir,
        "main",
        "__attribute__((import_module(\"host\"), import_name(\"first\"))) void first(void);\n\
         void use_late(void);\n\
         __attribute__((export_name(\"run\"))) void run(void) { first(); use_late(); }\n",
        &["-O1"],
    );
    let late = compile(
        dir,
        "late",
        "__attribute__((import_module(\"host\"), import_name(\"late\"))) void late_late(void);\n\
         void use_late(void) { late_late(); }\n",
        &["-O1"],
    );
    let library = archive(dir, "liblate.a", &[late]);
    for (gc, order) in [("--gc-sections", ["host.first", "host.late"]), ("--no-gc-sections", ["host.late", "host.first"])]
    {
        let (reference, bald) =
            link_both(dir, &["--no-entry", gc], &[early.clone(), main.clone(), library.clone()]);
        assert_eq!(imports(&reference), order, "{gc}");
        assert_eq!(imports(&bald), order, "{gc}");
        assert!(reference == bald, "output differs with {gc}");
    }
}

/// In PIC output wasm-ld 23 imports a function that a shared library on
/// the command line defines, even when the object only takes its address
/// (through `GOT.func`) and never calls it: SQLite's table of system calls
/// does this for `close`, `stat` and the rest of libc. Left undefined, the
/// same reference gets only the `GOT.func` import.
#[test]
fn an_address_taken_function_a_library_defines_is_imported() {
    let Some(temp) = setup_with_ar() else { return };
    let dir = temp.path();
    let pic = ["-O1", "-fPIC", "-fvisibility=default"];
    let library = compile(dir, "lib", "int ext(int x) { return x; }\nint ext2(int x) { return x + 1; }\n", &pic);
    let shared = dir.join("libext.so");
    let output = crate::support::link(true, &["--shared", "--experimental-pic"], &[library], &shared);
    assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
    let main = compile(
        dir,
        "main",
        "int ext(int); int ext2(int);\nint (*table[])(int) = { ext };\n\
         __attribute__((export_name(\"go\"))) int go(int i) { return table[0](i) + (int)(long)&ext2; }\n",
        &pic,
    );
    let pie = ["--pie", "--experimental-pic", "--no-entry", "--import-memory"];
    for (args, inputs, imported) in [
        (&["--shared", "--experimental-pic"][..], vec![main.clone(), shared.clone()], true),
        (&pie[..], vec![main.clone(), shared.clone()], true),
        (&["--shared", "--experimental-pic", "--unresolved-symbols=import-dynamic"][..], vec![main.clone()], false),
    ] {
        let (reference, bald) = link_both(dir, args, &inputs);
        let expected = imports(&reference);
        assert_eq!(expected.iter().any(|i| i == "env.ext"), imported, "{args:?}: {expected:?}");
        assert!(expected.iter().any(|i| i == "GOT.func.ext"), "{expected:?}");
        assert_eq!(imports(&bald), expected, "{args:?}");
        assert!(reference == bald, "output differs with {args:?}");
    }
}
