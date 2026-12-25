//! Failed links must name the inputs and symbols at fault, report each
//! error once, and say the same thing in every run.

use crate::support::{archive, compile, link, setup_with_ar};
use bald_test_support_drivers::{CheckedCommand, write_fixture};
use bald_test_support_wasm_objects::gc_links::archive_bytes;
use std::path::{MAIN_SEPARATOR, Path, PathBuf};
use std::process::Command;

/// Link in `dir` with inputs named relative to it, expecting failure.
fn refused(dir: &Path, args: &[&str], inputs: &[&PathBuf]) -> String {
    let inputs: Vec<_> = inputs.iter().map(|path| (*path).clone()).collect();
    let output = link(false, args, &inputs, &dir.join("out.wasm"));
    let stderr = String::from_utf8_lossy(&output.stderr).replace(&format!("{}{MAIN_SEPARATOR}", dir.display()), "");
    assert_eq!(output.status.code(), Some(1), "{stderr}");
    stderr
}

/// The system's text for `error`, without the number that Rust adds.
fn reason(error: std::io::Error) -> String {
    let text = error.to_string();
    text.split(" (os error").next().unwrap().to_owned()
}

#[track_caller]
fn assert_mentions(stderr: &str, texts: &[&str]) {
    for text in texts {
        assert!(stderr.contains(text), "no {text:?} in:\n{stderr}");
    }
}

#[test]
fn an_unwritable_output_names_itself_and_not_a_temporary_file() {
    let Some(t) = setup_with_ar() else { return };
    let object = compile(t.path(), "start", "void _start(void) {}", &[]);
    let out = t.path().join("missing/out.wasm");
    let output = link(false, &[], &[object], &out);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(!output.status.success());
    let reason = reason(std::fs::File::create(&out).unwrap_err());
    assert_mentions(&stderr, &[&format!("cannot create output file {}: {reason}", out.display())]);
    let rest = stderr.replace(&*out.to_string_lossy(), "");
    assert!(!rest.contains(".tmp"), "{stderr}");
}

/// The trace is written last, and its failure named nothing.
#[cfg(target_os = "linux")]
#[test]
fn a_time_trace_that_does_not_fit_is_named() {
    let Some(t) = setup_with_ar() else { return };
    let object = compile(t.path(), "start", "void _start(void) {}", &[]);
    let stderr = refused(t.path(), &["--time-trace=/dev/full"], &[&object]);
    assert_mentions(&stderr, &["cannot write --time-trace /dev/full: No space left on device"]);
}

#[test]
fn inputs_that_are_not_objects_say_so() {
    let Some(t) = setup_with_ar() else { return };
    let dir = t.path();
    let start = compile(dir, "start", "void _start(void) {}", &[]);
    for (name, bytes) in [("empty.o", &b""[..]), ("text.o", b"hello\n")] {
        let stderr = refused(dir, &[], &[&start, &write_fixture(dir.join(name), bytes)]);
        assert_mentions(&stderr, &[&format!("{name}: expected a WebAssembly relocatable object")]);
    }
    // A linked module, which exports its memory.
    let module = dir.join("module.wasm");
    assert!(link(false, &[], std::slice::from_ref(&start), &module).status.success());
    let stderr = refused(dir, &[], &[&start, &module]);
    assert_mentions(&stderr, &["module.wasm: missing linking metadata: final modules are not object files"]);
    // A member's name appears once.
    let bytes = std::fs::read(&start).unwrap();
    // Not `llvm-ar`, which can abort on a cut object even without a symbol table.
    let library = write_fixture(dir.join("libcut.a"), archive_bytes(&bytes[..bytes.len() / 2]));
    let stderr = refused(dir, &["--whole-archive"], &[&start, &library]);
    assert_eq!(stderr.matches("libcut.a(member.o)").count(), 1, "{stderr}");
}

#[test]
fn bitcode_errors_name_the_bitcode_file() {
    let Some(t) = setup_with_ar() else { return };
    let dir = t.path();
    let lto = |name, source| compile(dir, name, source, &["-flto"]);
    let start = lto("start", "extern int first(void), second(void); void _start(void) { first(); }");
    let user = lto("user", "extern int second(void); int first(void) { return second(); }");
    let stderr = refused(dir, &[], &[&start, &user]);
    assert_mentions(&stderr, &["user.o: undefined symbol: second"]);
    assert!(!stderr.contains("<LTO"), "{stderr}");

    let native = compile(dir, "native", "int first(void) { return 1; } int second(void) { return 2; }", &[]);
    let copy = lto("copy", "int first(void) { return 1; } int second(void) { return 2; }");
    let stderr = refused(dir, &[], &[&start, &copy, &native]);
    assert_mentions(
        &stderr,
        &["duplicate symbol first in copy.o and native.o", "duplicate symbol second in copy.o and native.o"],
    );
    let stderr = refused(dir, &[], &[&start, &native, &copy, &user]);
    assert_mentions(&stderr, &["duplicate symbol first in copy.o and user.o", "in native.o and copy.o"]);

    let wrong = compile(dir, "x86", "int first(void) { return 1; }", &["-flto", "--target=x86_64-linux-gnu"]);
    assert_mentions(&refused(dir, &[], &[&start, &wrong]), &["x86.o: LTO requires a WebAssembly target triple"]);
    let wide = compile(dir, "wide", "int first(void) { return 1; }", &["-flto", "--target=wasm64"]);
    assert_mentions(&refused(dir, &[], &[&start, &wide]), &["wide.o: must specify -mwasm64"]);
    assert_mentions(&refused(dir, &["-mwasm64"], &[&wide, &user]), &["memory width mismatch in user.o"]);
    let broken = write_fixture(dir.join("broken.o"), b"BC\xc0\xde1234");
    assert_mentions(&refused(dir, &[], &[&broken]), &["broken.o: "]);
}

#[test]
fn every_duplicate_symbol_is_reported_up_to_the_limit() {
    let Some(t) = setup_with_ar() else { return };
    let dir = t.path();
    let source = "int one(void) { return 1; } int two(void) { return 2; } int three = 3;";
    let (a, b) = (compile(dir, "a", source, &[]), compile(dir, "b", source, &[]));
    for mode in ["--no-entry", "-r"] {
        let stderr = refused(dir, &[mode], &[&a, &b]);
        for name in ["one", "two", "three"] {
            assert_eq!(stderr.matches(&format!("duplicate symbol {name} in a.o and b.o")).count(), 1, "{stderr}");
            assert!(stderr.contains(&format!("error: duplicate symbol {name}")), "{stderr}");
        }
        let stderr = refused(dir, &[mode, "--error-limit=1"], &[&a, &b]);
        assert_eq!(stderr.matches("duplicate symbol").count(), 1, "{stderr}");
        assert_mentions(&stderr, &["too many errors emitted"]);
    }
}

#[test]
fn a_kind_mismatch_names_both_inputs() {
    let Some(t) = setup_with_ar() else { return };
    let dir = t.path();
    let data = compile(dir, "data", "extern int shared; void _start(void) { shared = 1; }", &[]);
    let function = compile(dir, "function", "int shared(void) { return 1; }", &[]);
    let library = archive(dir, "libfunction.a", std::slice::from_ref(&function));
    for (args, second, name) in [
        (&[][..], &function, "function.o"),
        (&["-r"], &function, "function.o"),
        (&[], &library, "libfunction.a(function.o)"),
    ] {
        let stderr = refused(dir, args, &[&data, second]);
        assert_mentions(
            &stderr,
            &[
                "symbol kind mismatch for shared\n>>> defined as data in data.o\n",
                &format!(">>> defined as a function in {name}"),
            ],
        );
    }
}

/// Assembles `body` as function `name`, which declares linker symbols its own way.
fn uses(dir: &Path, name: &str, declarations: &str, body: &str) -> PathBuf {
    let source = format!(
        "{declarations}\n.globl {name}\n.section .text.{name},\"\",@\n{name}:\n.functype {name} () -> ()\n{body}\nend_function\n"
    );
    let path = write_fixture(dir.join(format!("{name}.s")), source);
    let object = dir.join(format!("{name}.o"));
    Command::new("clang")
        .args(["--target=wasm32-unknown-unknown", "-mreference-types", "-c"])
        .input_output(&path, &object)
        .checked_output();
    object
}

/// An input that declares a linker-made symbol wrongly, or two that import
/// one name with different types, were not named.
#[test]
fn conflicting_import_declarations_name_their_inputs() {
    let Some(t) = setup_with_ar() else { return };
    let dir = t.path();
    let read =
        |name, declarations: &str, symbol: &str| uses(dir, name, declarations, &format!("global.get {symbol}\ndrop"));
    let start = compile(dir, "start", "void _start(void) {}", &[]);
    let args = ["--no-gc-sections", "--allow-undefined"];
    let constant = read("constant", ".globaltype __stack_pointer, i32, immutable", "__stack_pointer");
    assert_mentions(&refused(dir, &args, &[&start, &constant]), &["constant.o: stack pointer must be mutable"]);
    let wide = read("wide", ".globaltype __stack_pointer, i64", "__stack_pointer");
    assert_mentions(&refused(dir, &args, &[&start, &wide]), &["wide.o: invalid __stack_pointer type"]);
    let data = compile(dir, "data", "extern int __stack_pointer; int f(void) { return __stack_pointer; }", &[]);
    assert_mentions(&refused(dir, &args, &[&start, &data]), &["data.o: symbol kind mismatch for __stack_pointer"]);
    let call = compile(dir, "call", "void __wasm_call_ctors(int); void f(void) { __wasm_call_ctors(1); }", &[]);
    assert_mentions(&refused(dir, &args, &[&start, &call]), &["call.o: invalid __wasm_call_ctors signature"]);

    let global = |name, ty: &str| {
        let import = ".import_module shared, m\n.import_name shared, n";
        read(name, &format!(".globaltype shared, {ty}\n{import}"), "shared")
    };
    let inputs = [&start, &global("narrow_global", "i32"), &global("wide_global", "i64")];
    let expected = "global import type mismatch for shared\n>>> defined as var i32 in narrow_global.o\n\
                    >>> defined as var i64 in wide_global.o";
    assert_mentions(&refused(dir, &args, &inputs), &[expected]);
    let table =
        |name, ty: &str| uses(dir, name, &format!(".tabletype shared, {ty}"), "i32.const 0\ntable.get shared\ndrop");
    let inputs = [&start, &table("function_table", "funcref"), &table("extern_table", "externref")];
    let expected = "table import type mismatch for shared\n>>> defined in function_table.o\n\
                    >>> defined in extern_table.o";
    assert_mentions(&refused(dir, &args, &inputs), &[expected]);
}

/// Like wasm-ld, one failed link names every missing input or library.
#[test]
fn every_missing_input_is_reported_up_to_the_limit() {
    let Some(t) = setup_with_ar() else { return };
    let dir = t.path();
    let start = compile(dir, "start", "void _start(void) {}", &[]);
    let (a, b) = (dir.join("a.o"), dir.join("b.o"));
    let missing = reason(std::fs::File::open(&a).unwrap_err());
    let [no_a, no_b] = ["a.o", "b.o"].map(|name| format!("cannot open {name}: {missing}"));
    let inputs = [&a, &start, &b];
    let stderr = refused(dir, &[], &inputs);
    assert_mentions(&stderr, &[&no_a, &no_b]);
    assert_eq!(stderr.matches("cannot open").count(), 2, "{stderr}");
    let stderr = refused(dir, &["--error-limit=1"], &inputs);
    assert_mentions(&stderr, &["cannot open a.o", "too many errors emitted"]);
    assert!(!stderr.contains("b.o"), "{stderr}");
    let stderr = refused(dir, &["-lone", "-ltwo"], &[&start]);
    assert_mentions(&stderr, &["cannot find library one", "cannot find library two"]);
    // Libraries and files together, in command-line order.
    let (one, two) = (PathBuf::from("-lone"), PathBuf::from("-ltwo"));
    let mixed = [&a, &start, &one, &b, &two];
    let stderr = refused(dir, &[], &mixed);
    let places = [&*no_a, "find library one", &no_b, "library two"]
        .map(|text| stderr.find(text).unwrap_or_else(|| panic!("no {text:?} in:\n{stderr}")));
    assert!(places.is_sorted(), "{stderr}");
    let stderr = refused(dir, &["--error-limit=2"], &mixed);
    assert_mentions(&stderr, &["cannot open a.o", "find library one", "too many errors emitted"]);
    assert!(!stderr.contains("b.o"), "{stderr}");
}

/// Stub-library dependencies come out of a hash table: every run must still
/// report all of them, in the library's order.
#[test]
fn missing_stub_dependencies_are_all_reported_in_order() {
    let Some(t) = setup_with_ar() else { return };
    let dir = t.path();
    let object =
        compile(dir, "uses", "void f1(void), f2(void), f3(void); void _start(void) { f1(); f2(); f3(); }", &[]);
    let stub = write_fixture(dir.join("stub.so"), "#STUB\nf3: m3, m4\nf1: m1\nunused: m1\nf2: m2\n");
    let expected = [("m3", "f3"), ("m4", "f3"), ("m1", "f1"), ("m2", "f2")]
        .map(|(name, by)| format!("error: stub.so: undefined symbol: {name}. Required by {by}\n"));
    for _ in 0..8 {
        let stderr = refused(dir, &[], &[&object, &stub]);
        let places =
            expected.each_ref().map(|text| stderr.find(text).unwrap_or_else(|| panic!("no {text:?} in:\n{stderr}")));
        assert!(places.is_sorted(), "{stderr}");
    }
}

/// Undefined symbols come in the order the object refers to them, as
/// wasm-ld's do, so `--error-limit` keeps the first ones.
#[test]
fn undefined_symbols_are_reported_in_reference_order() {
    let Some(t) = setup_with_ar() else { return };
    let source = "int u1(void), u2(void), u10(void); int _start(void) { return u1() + u2() + u10(); }";
    let object = compile(t.path(), "refers", source, &[]);
    let stderr = refused(t.path(), &[], &[&object]);
    let places = ["u1", "u2", "u10"].map(|name| stderr.find(&format!("undefined symbol: {name}\n")));
    assert!(places.iter().all(Option::is_some) && places.is_sorted(), "{stderr}");
    let stderr = refused(t.path(), &["--error-limit=2"], &[&object]);
    assert_mentions(&stderr, &["undefined symbol: u1\n", "undefined symbol: u2\n", "too many errors emitted"]);
}

/// A duplicate among definitions of a name with several signatures was
/// reported by its mangled name.
#[test]
fn a_duplicate_signature_variant_is_demangled() {
    let Some(t) = setup_with_ar() else { return };
    let dir = t.path();
    // `late(int)`, whose mangled name does not tell its result type.
    let value = compile(dir, "value", "int _Z4latei(int x) { return x; }", &[]);
    let [a, b] = ["a", "b"].map(|name| compile(dir, name, "void _Z4latei(int x) {}", &[]));
    let inputs = [&value, &a, &b];
    let stderr = refused(dir, &["--no-entry"], &inputs);
    assert_mentions(&stderr, &["duplicate symbol late(int) in a.o and b.o"]);
    let stderr = refused(dir, &["--no-entry", "--no-demangle"], &inputs);
    assert_mentions(&stderr, &["duplicate symbol _Z4latei in a.o and b.o"]);
}
