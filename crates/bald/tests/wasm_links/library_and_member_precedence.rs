//! Which definition wins when a shared library, a stub library or an archive
//! member also supplies a name, compared with wasm-ld.

use bald_test_support_wasm_objects::{LINKERS, Linker, Scratch, execute};
use serde_json::json;
use std::path::PathBuf;

const PIC: &[&str] = &["-fPIC", "-fvisibility=default"];

fn library(t: &Scratch, source: &str) -> PathBuf {
    let object = t.compile("library", source, PIC);
    t.link_with(Linker::Lld, &[object], &["-shared", "--experimental-pic"], "library.so")
}

/// Both linkers' outputs, which must be the same and evaluate to `value`.
fn check(t: &Scratch, objects: &[PathBuf], flags: &[&str], imports: &str, value: &serde_json::Value) {
    let outputs = LINKERS.map(|linker| {
        let out = t.link_with(linker, objects, &[&["--export=run"], flags].concat(), "out.wasm");
        assert_eq!(&execute(&out, "e.run()", imports), value, "{linker:?} {flags:?}");
        std::fs::read(out).unwrap()
    });
    assert!(outputs[0] == outputs[1], "{flags:?}");
}

/// Under `--warn-unresolved-symbols`, a library's functions are defined:
/// calls reach them rather than a trapping stub, without a warning.
#[test]
fn warned_links_call_library_functions() {
    let Some(t) = Scratch::new(&["clang"], true) else { return };
    let library = library(&t, "int lib(void){return 0;}");
    let source = "int lib(void); int run(void){return lib();}";
    for (name, args) in [("absolute", &[][..]), ("pic", PIC)] {
        let objects = [t.compile(name, source, args), library.clone()];
        let flags = ["-Bdynamic", "--warn-unresolved-symbols", "--fatal-warnings"];
        check(&t, &objects, &flags, "{env:{lib:()=>5}}", &json!(5));
    }
}

/// A library's definition replaces the import attributes of references to
/// it: they import it from the library, by its own name.
#[test]
fn library_definitions_replace_import_attributes() {
    let Some(t) = Scratch::new(&["clang"], true) else { return };
    let library = library(&t, "int lib(void){return 0;}");
    let named = "__attribute__((import_module(\"m\"),import_name(\"n\"))) int lib(void);";
    let named = t.compile("named", &format!("{named} int run(void){{return lib();}}"), PIC);
    let plain = t.compile("plain", "int lib(void); int other(void){return lib();}", PIC);
    let imports = "{env:{lib:()=>5},m:{n:()=>7}}";
    let orders = [vec![&named, &library], vec![&library, &named], vec![&plain, &library, &named]];
    for order in orders {
        let objects: Vec<_> = order.into_iter().cloned().collect();
        check(&t, &objects, &["-Bdynamic", "--export-if-defined=other"], imports, &json!(5));
    }
}

/// A stub library's dependencies are exported when bitcode refers to the
/// stub weakly, and are not needed when a shared library defines the name.
#[test]
fn stub_dependencies_of_weak_references() {
    let Some(t) = Scratch::new(&["clang"], true) else { return };
    let stub = t.path("stub.so");
    std::fs::write(&stub, "#STUB\nhook: dep\n").unwrap();
    let source = "__attribute__((weak)) int hook(void); int run(void){return hook();}";
    let imports = "{env:{hook:()=>3}}";
    for lto in [&[][..], &["-flto"], &["-flto=thin"]] {
        let main = t.compile("main", source, lto);
        let dep = t.compile("dep", "int dep(void){return 4;}", lto);
        for objects in [[main.clone(), dep.clone(), stub.clone()], [stub.clone(), main, dep]] {
            for linker in LINKERS {
                let out = t.link_with(linker, &objects, &["--export=run"], "stub.wasm");
                assert_eq!(execute(&out, "e.dep()", imports), json!(4), "{linker:?} {lto:?}");
            }
        }
    }
    let library = library(&t, "int hook(void){return 0;}");
    let main = t.compile("main", source, PIC);
    check(&t, &[main, stub, library], &["-Bdynamic"], imports, &json!(3));
}

/// With `--allow-multiple-definition` the first strong definition wins, also
/// one that replaced a weak one while its own object extracts the next.
#[test]
fn the_first_strong_definition_wins() {
    let Some(t) = Scratch::new(&["clang", "llvm-ar"], true) else { return };
    let flags = ["-O0"];
    let weak = t.compile("weak", "__attribute__((weak)) int f(void){return 1;}", &flags);
    let member = t.compile("member", "int f(void){return 3;} int d=4;", &flags);
    let archive = t.archive("member.a", &[member]);
    let extracts = "int f(void){return 2;} extern int d; int run(void){return f()*10+d;}";
    let extracts = t.compile("extracts", extracts, &flags);
    check(&t, &[weak, archive, extracts], &["--allow-multiple-definition"], "{}", &json!(24));

    // A native member that bitcode extracts comes before later bitcode.
    let main = t.compile("main", "int g(void); int run(void){return g();}", &["-flto"]);
    let native = t.compile("native", "int f(void){return 1;} int g(void){return f();}", &flags);
    let native = t.archive("native.a", &[native]);
    let bitcode = t.compile("bitcode", "int f(void){return 2;}", &["-flto"]);
    for linker in LINKERS {
        let objects = [main.clone(), native.clone(), bitcode.clone()];
        let out = t.link_with(linker, &objects, &["--export=run", "--allow-multiple-definition"], "lto.wasm");
        assert_eq!(execute(&out, "e.run()", "{}"), json!(1), "{linker:?}");
    }
}

/// A hidden weak definition, as of a C++ inline function or variable, stays
/// in use after a library that exports the name, as before it. wasm-ld 23
/// writes null addresses for the first order.
#[test]
fn hidden_weak_definitions_outlive_an_earlier_library() {
    let Some(t) = Scratch::new(&["clang"], true) else { return };
    let library = library(&t, "int f(void){return 0;} int d=1; int other(void){return 0;}");
    let hidden = "__attribute__((weak,visibility(\"hidden\"),noinline)) int f(void){return 4;}\n\
                  __attribute__((weak,visibility(\"hidden\"))) int d=3; int other(void);\n\
                  int run(void){int(*volatile p)(void)=f; int*volatile q=&d; return p()*100+*q*10+other();}";
    for lto in [&[][..], &["-flto"], &["-flto=thin"]] {
        let main = t.compile("hidden", hidden, &[PIC, lto].concat());
        for (linker, objects) in [
            (Linker::Lld, [main.clone(), library.clone()]),
            (Linker::Bald, [main.clone(), library.clone()]),
            (Linker::Bald, [library.clone(), main.clone()]),
        ] {
            let out = t.link_with(linker, &objects, &["-Bdynamic", "--export=run"], "hidden.wasm");
            assert_eq!(execute(&out, "e.run()", "{env:{other:()=>5}}"), json!(435), "{linker:?} {lto:?}");
        }
    }
}

/// So does a default one that hidden code refers to, in native objects,
/// bitcode or both: the reference is relative to this module.
#[test]
fn hidden_references_keep_a_weak_definition_after_a_library() {
    let Some(t) = Scratch::new(&["clang"], true) else { return };
    let library = library(&t, "int f(void){return 0;} int d=1;");
    let weak = "__attribute__((weak,noinline)) int f(void){return 4;} __attribute__((weak)) int d=3;";
    let uses = "int run(void){int(*volatile p)(void)=f; int*volatile q=&d; return p()*100+*q*10+f();}";
    let declared = "__attribute__((visibility(\"hidden\"))) extern int f(void),d;";
    let modes = [&[][..], &["-flto"], &["-flto=thin"]];
    for (i, weak_mode) in modes.iter().enumerate() {
        let weak = t.compile(&format!("weak{i}"), weak, &[PIC, weak_mode].concat());
        for (j, mode) in modes.iter().enumerate() {
            let user = t.compile(&format!("user{i}{j}"), &format!("{declared}\n{uses}"), &[PIC, mode].concat());
            for objects in [[&library, &weak, &user], [&library, &user, &weak], [&user, &library, &weak]] {
                // LLVM's merged symbol forgets that a declaration was hidden.
                for options in [
                    &["-Bdynamic"][..],
                    &["-Bdynamic", "--export-dynamic"],
                    &["-pie", "--experimental-pic", "--export-dynamic"],
                    &["-shared", "--experimental-pic", "-Bsymbolic"],
                ] {
                    let args = [options, &["--export=run"]].concat();
                    let out = t.link_with(Linker::Bald, &objects.map(Clone::clone), &args, "user.wasm");
                    if options.contains(&"-shared") {
                        continue; // Another module may replace a weak definition.
                    }
                    let environment = "{env:{memory:new WebAssembly.Memory({initial:9}),\
                        __indirect_function_table:new WebAssembly.Table({initial:9,element:'anyfunc'}),\
                        __memory_base:4096,__table_base:1,\
                        __stack_pointer:new WebAssembly.Global({value:'i32',mutable:true},4096)}}";
                    let result = execute(&out, "(e.__wasm_apply_data_relocs?.(),e.run())", environment);
                    assert_eq!(result, json!(434), "{weak_mode:?} {mode:?} {objects:?} {options:?}");
                }
            }
        }
    }
}

/// `-r` output has one symbol for a hidden reference and the default weak
/// definition it met, but still reaches it at a module-relative address.
#[test]
fn partial_links_keep_a_weak_definition_that_hidden_code_addresses() {
    let Some(t) = Scratch::new(&["clang"], true) else { return };
    let library = library(&t, "int f(void){return 0;} int d=1;");
    let weak = "__attribute__((weak,noinline)) int f(void){return 4;} __attribute__((weak)) int d=3;";
    let weak = t.compile("weak", weak, PIC);
    let hidden = "__attribute__((visibility(\"hidden\"))) extern int f(void),d;";
    for (name, body, value) in [("address", "int(*volatile p)(void)=f; return p();", 4), ("data", "return d;", 3)] {
        let user = t.compile(name, &format!("{hidden} int run(void){{{body}}}"), PIC);
        for linker in LINKERS {
            for objects in [[user.clone(), weak.clone()], [weak.clone(), user.clone()]] {
                let partial = t.link_with(linker, &objects, &["-r"], "partial.o");
                let objects = [library.clone(), partial];
                let out = t.link_with(Linker::Bald, &objects, &["-Bdynamic", "--export=run"], "out.wasm");
                assert_eq!(execute(&out, "e.run()", "{}"), json!(value), "{linker:?} {name}");
            }
        }
    }
}

/// Clang reaches thread-local variables at a module-relative address, which
/// only the generated code shows for bitcode. An unused one cannot be imported
/// without a shared memory. wasm-ld reads the library's as address zero.
#[test]
fn thread_locals_keep_a_weak_definition_after_a_library() {
    let Some(t) = Scratch::new(&["clang"], true) else { return };
    let threads = ["-matomics", "-mbulk-memory"];
    let args = [PIC, &threads].concat();
    let library = t.compile("library", "_Thread_local int t=1,u=1;", &args);
    let library = t.link_with(Linker::Lld, &[library], &["-shared", "--experimental-pic"], "library.so");
    let weak = "__attribute__((weak)) _Thread_local int t=3,u=5;";
    let user = "extern _Thread_local int t; int run(void){return t;}";
    for modes in [["", ""], ["-flto", "-flto"], ["-flto=thin", "-flto=thin"], ["", "-flto=thin"], ["-flto", ""]] {
        let object = |name: &str, source: &str, mode: &str| {
            let mode = (!mode.is_empty()).then_some(mode);
            t.compile(name, source, &args.iter().copied().chain(mode).collect::<Vec<_>>())
        };
        let objects = [library.clone(), object("user", user, modes[0]), object("weak", weak, modes[1])];
        for flags in [&["-Bdynamic"][..], &["-Bdynamic", "--no-gc-sections"]] {
            let out = t.link_with(Linker::Bald, &objects, &[flags, &["--export=run"]].concat(), "out.wasm");
            assert_eq!(execute(&out, "e.run()", "{}"), json!(3), "{modes:?} {flags:?}");
        }
    }
}

/// Data that holds its own distance to a variable (`.int32 x-d`) reaches this
/// module's definition, in the 32-bit field and in the 64-bit one.
#[test]
fn self_relative_data_keeps_a_weak_definition_after_a_library() {
    let Some(t) = Scratch::new(&["clang"], true) else { return };
    let library = library(&t, "int x=7;");
    let data = "__asm__(\".section .data.x,\\\"\\\",@\\n.weak x\\n.p2align 2\\nx:\\n.int32 5\\n.size x,4\\n\
                .section .data.d,\\\"\\\",@\\n.globl d\\n.p2align 3\\nd:\\n.int32 x-d\\n.int32 0\\n.size d,8\\n\");";
    let data = t.compile("data", data, PIC);
    let user = "__attribute__((visibility(\"hidden\"))) extern int d; int run(void){return *(int*)((char*)&d+d);}";
    let user = t.compile("user", user, PIC);
    for kind in [23, 27] {
        // Clang writes only R_WASM_MEMORY_ADDR_LOCREL_I32.
        let mut bytes = std::fs::read(&data).unwrap();
        let record = bytes.windows(10).position(|window| window == b"reloc.DATA").unwrap() + 10 + 2;
        assert!(matches!(bytes[record], 23 | 27));
        bytes[record] = kind;
        std::fs::write(&data, bytes).unwrap();
        let objects = [library.clone(), data.clone(), user.clone()];
        let out = t.link_with(Linker::Bald, &objects, &["-Bdynamic", "--export=run"], "out.wasm");
        assert_eq!(execute(&out, "e.run()", "{}"), json!(5), "{kind}");
    }
}

/// Selection wants the bitcode member for the stub's `f6`, and the replay of
/// wasm-ld's order, in which `f1` comes from another member, does not: the
/// link used to select and return it forever.
#[test]
fn a_member_that_replay_never_reaches_ends_the_search() {
    let Some(t) = Scratch::new(&["clang", "llvm-ar"], true) else { return };
    let weak = "__attribute__((weak)) void";
    let f5 = t.compile("f5", &format!("void f6(void); {weak} f5(void){{f6();}}"), &[]);
    let f1 = t.compile("f1", "void f5(void); void f1(void){f5();}", &[]);
    let f16 = t.compile("f16", &format!("void f1(void){{}} {weak} f16(void){{}}"), &[]);
    let f6 = t.compile("f6", &format!("{weak} f6(void){{}}"), &["-flto"]);
    let main = format!("void f16(void); {weak} j6(void); void _start(void){{f16();j6();}}");
    let main = t.compile("main", &main, &["-flto"]);
    let stub = t.path("stub.so");
    std::fs::write(&stub, "#STUB\nj6: f1, f6\n").unwrap();
    let objects = [t.archive("first.a", &[f5, f1]), stub, t.archive("second.a", &[f16, f6]), main];
    let out = t.link_with(Linker::Bald, &objects, &["--export=_start"], "out.wasm");
    assert_eq!(execute(&out, "typeof e._start", "{env:{j6(){}}}"), json!("function"));
}
