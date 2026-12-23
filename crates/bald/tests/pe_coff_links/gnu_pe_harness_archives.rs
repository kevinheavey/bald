use crate::support::{bald_as, gcc, gnu_outputs, imported, link, reference};
use bald_test_support_drivers::{command_in, write_fixture};
use bald_test_support_pe::pe::{P, has, output_with_timeout, pe_command, run};
use std::process::Command;
use std::time::Duration;

fn mingw(extra: &[&str]) -> Option<P> {
    if !has("x86_64-w64-mingw32-gcc") || !has("x86_64-w64-mingw32-ar") || !has("llvm-readobj") {
        eprintln!("skipping: the x86_64 MinGW toolchain or llvm-readobj is unavailable");
        return None;
    }
    extra.iter().all(|tool| has(tool)).then(P::new)
}

fn archive(t: &P, name: &str, member: &str) {
    run(command_in("x86_64-w64-mingw32-ar", t.path("")).args(["rcs", name, member]));
}

/// The exit code of `image` under Wine (`None` without Wine).
fn exit_code(t: &P, image: &str) -> Option<i32> {
    let mut command = pe_command(&t.path(image))?;
    command.current_dir(t.path("")).env("WINEDLLOVERRIDES", "winedbg.exe=d");
    let (output, timed_out) = output_with_timeout(&mut command, Duration::from_secs(120));
    assert!(!timed_out, "{image} did not finish");
    output.status.code()
}

fn check_exit(t: &P, args: &[&str], expected: i32, why: &str) {
    let bald = bald_as(t, "x86_64-w64-mingw32-ld");
    for (linker, out) in gnu_outputs(&bald, ["ref.exe", "bald.exe"]) {
        let mut all = args.to_vec();
        all.extend(["-o", out]);
        link(t, linker, &all);
        let Some(code) = exit_code(t, out) else {
            eprintln!("skipping: run: no Wine");
            return;
        };
        assert_eq!(code, expected, "{out}: {why}");
    }
}

#[test]
fn gnu_wrap_redirects_a_weak_reference() {
    let Some(t) = mingw(&[]) else { return };
    gcc(&t, "m", "extern int t(void) __attribute__((weak));\nint start(void) { return t ? t() : 1; }\n");
    gcc(&t, "w", "int __real_t(void);\nint __wrap_t(void) { return 40 + __real_t(); }\n");
    gcc(&t, "d", "int t(void) { return 2; }\n");
    archive(&t, "libd.a", "d.o");
    check_exit(
        &t,
        &["-e", "start", "--wrap=t", "m.o", "w.o", "libd.a"],
        42,
        "GNU ld sends a weak reference to t through __wrap_t",
    );
}

/// GNU wraps the native weak record itself. Its private fallback does not
/// define the original public name for a wrapper's strong __real_t reference.
#[test]
fn gnu_wrap_does_not_publish_a_native_weak_fallback_as_the_real_definition() {
    let Some(t) = mingw(&[]) else { return };
    gcc(&t, "m", "__attribute__((weak)) int t(void) { return 2; }\nint start(void) { return t(); }\n");
    gcc(&t, "w", "int __real_t(void);\nint __wrap_t(void) { return 100 + __real_t(); }\n");
    let bald = bald_as(&t, "x86_64-w64-mingw32-ld");
    for linker in reference().into_iter().chain(std::iter::once(bald.as_path())) {
        let output = command_in(linker, t.path(""))
            .args(["-e", "start", "--wrap=t", "m.o", "w.o", "-o", "bad.exe"])
            .env("BALD_CACHE", "0")
            .output()
            .unwrap();
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(!output.status.success(), "the original public t must remain undefined");
        assert!(stderr.contains("undefined"), "{stderr}");
    }
}

#[test]
fn gnu_defsym_definition_satisfies_a_weak_reference() {
    let Some(t) = mingw(&[]) else { return };
    gcc(&t, "m", "extern int t(void) __attribute__((weak));\nint start(void) { return t ? t() : 1; }\n");
    gcc(&t, "q", "int t2(void) { return 42; }\n");
    check_exit(&t, &["-e", "start", "--defsym=t=t2", "m.o", "q.o"], 42, "GNU ld binds the weak t to --defsym's t2");
}

#[test]
fn gnu_defsym_weak_reference_requires_an_archive_target_through_an_alias_chain() {
    let Some(t) = mingw(&[]) else { return };
    gcc(&t, "m", "extern int t(void) __attribute__((weak));\nint start(void) { return t ? t() : 1; }\n");
    gcc(&t, "q", "int t3(void) { return 42; }\n");
    archive(&t, "libq.a", "q.o");
    check_exit(
        &t,
        &["-e", "start", "--defsym=t=t2", "--defsym=t2=t3", "m.o", "libq.a"],
        42,
        "GNU ld requires --defsym's target even when the source was a weak reference",
    );
}

/// `--defsym=t=t2` replaces every definition of `t`, so an object with its own
/// copy (a COMDAT, as C++ inline functions are, or a common) reaches `t2` too.
/// Bald redirected only the objects that left `t` undefined.
#[test]
fn gnu_defsym_alias_replaces_an_objects_own_definition() {
    let Some(t) = mingw(&[]) else { return };
    gcc(
        &t,
        "m",
        "__declspec(selectany) int t = 1;\nint t2 = 20;\n__attribute__((common)) int c;\nint c2 = 22;\n\
         int *volatile p = &t, *volatile q = &c;\nint start(void) { return *p + *q; }\n",
    );
    check_exit(&t, &["-e", "start", "--defsym=t=t2", "--defsym=c=c2", "m.o"], 42, "GNU ld applies --defsym everywhere");
}

/// An absolute definition replaces a common in either input order, and
/// conflicts with a definition in a section.
#[test]
fn gnu_absolute_definitions_replace_commons_and_conflict_with_sections() {
    let Some(t) = mingw(&["x86_64-w64-mingw32-as"]) else { return };
    gcc(&t, "c", "__attribute__((common)) int t;\nint start(void) { return (int)(long long)&t; }\n");
    gcc(&t, "d", "int t = 1;\nint start(void) { return (int)(long long)&t; }\n");
    write_fixture(t.path("a.s"), ".globl t\n.set t, 42\n");
    run(command_in("x86_64-w64-mingw32-as", t.path("")).args(["a.s", "-o", "a.o"]));
    let flags = ["-e", "start", "--image-base=0x10000", "--disable-dynamicbase"];
    for order in [["c.o", "a.o"], ["a.o", "c.o"]] {
        check_exit(&t, &[&flags[..], &order[..]].concat(), 42, "the absolute value wins");
    }
    let bald = bald_as(&t, "x86_64-w64-mingw32-ld");
    for linker in reference().into_iter().chain(std::iter::once(bald.as_path())) {
        for order in [["d.o", "a.o"], ["a.o", "d.o"]] {
            let output = command_in(linker, t.path(""))
                .args([&flags[..], &order[..], &["-o", "bad.exe"]].concat())
                .env("BALD_CACHE", "0")
                .output()
                .unwrap();
            let stderr = String::from_utf8_lossy(&output.stderr);
            assert!(!output.status.success() && stderr.contains("t"), "{order:?}: {stderr}");
            assert!(stderr.contains("multiple definition") || stderr.contains("duplicate symbol"), "{stderr}");
        }
    }
}

/// A `--defsym` definition is in GNU ld's symbol table before any archive is
/// searched, so no archive member is extracted for the name it defines and its
/// expression's symbol is a reference: the image imports `t2` only and the call
/// reaches `t2` (with plain archives, `libt.a` defining `t` stays unused and
/// the program returns `t2`'s value).
#[test]
fn gnu_defsym_definition_is_not_replaced_by_an_archive_member() {
    let Some(t) = mingw(&[]) else { return };
    gcc(&t, "d", "__declspec(dllexport) int t(void) { return 1; }\n__declspec(dllexport) int t2(void) { return 2; }\n");
    gcc(&t, "m", "int t(void);\nint start(void) { return t(); }\n");
    gcc(&t, "i", "__declspec(dllimport) int t(void);\nint start(void) { return t(); }\n");
    let bald = bald_as(&t, "x86_64-w64-mingw32-ld");
    let dll_linker = reference().unwrap_or(&bald);
    link(&t, dll_linker, &["-shared", "-e", "0", "d.o", "-o", "d.dll", "--out-implib=libd.dll.a"]);
    let expected = [("d.dll".to_owned(), "t2".to_owned())];
    for (linker, out) in gnu_outputs(&bald, ["ref.exe", "bald.exe"]) {
        for (defsym, main) in [("--defsym=t=t2", "m.o"), ("--defsym=__imp_t=__imp_t2", "i.o")] {
            link(&t, linker, &["-e", "start", defsym, main, "libd.dll.a", "-o", out]);
            assert_eq!(
                imported(&t.path(out)),
                expected,
                "{out} {defsym}: GNU ld keeps the --defsym definition and imports only t2"
            );
        }
    }
}

/// GNU ld turns a `.def` IMPORTS line into an import of `d.dll!t` for the names
/// the link still needs: `__imp_t` here (the `dllimport` call), while the local
/// `t` keeps its own definition, as with an import library, whose members are
/// only extracted for undefined names. The program imports `t` from `d.dll` and
/// links in either input order.
#[test]
fn gnu_def_imports_do_not_define_a_name_an_object_defines() {
    let Some(t) = mingw(&[]) else { return };
    gcc(&t, "d", "__declspec(dllexport) int t(void) { return 1; }\n");
    gcc(&t, "m", "__declspec(dllimport) int t(void);\nint start(void) { return t(); }\n");
    gcc(&t, "o", "int t(void) { return 5; }\n");
    gcc(&t, "both", "extern int (*__imp_t)(void);\nint t(void);\nint start(void) { return 10*t() + __imp_t(); }\n");
    std::fs::write(t.path("imports.def"), "IMPORTS\n    t=d.t\n").unwrap();
    let bald = bald_as(&t, "x86_64-w64-mingw32-ld");
    let dll_linker = reference().unwrap_or(&bald);
    link(&t, dll_linker, &["-shared", "-e", "0", "d.o", "-o", "d.dll"]);
    let expected = [("d.dll".to_owned(), "t".to_owned())];
    for (linker, out) in gnu_outputs(&bald, ["ref.exe", "bald.exe"]) {
        for inputs in [["m.o", "o.o", "imports.def"], ["m.o", "imports.def", "o.o"]] {
            let mut args = vec!["-e", "start", "-o", out];
            args.extend(inputs);
            link(&t, linker, &args);
            assert_eq!(imported(&t.path(out)), expected, "{out} {inputs:?}: GNU ld imports t and keeps the local t");
        }
    }
    for provider in ["imports.def", "d.dll"] {
        check_exit(
            &t,
            &["-e", "start", "both.o", "o.o", provider],
            51,
            "the local call and import slot retain separate targets",
        );
    }
}

fn def_import_orders(defs: &[(&str, &str)], orders: [([&str; 2], &str); 2], what: &str) {
    let Some(t) = mingw(&[]) else { return };
    gcc(&t, "d", "__declspec(dllexport) int t(void) { return 1; }\n");
    gcc(&t, "e", "__declspec(dllexport) int t(void) { return 3; }\n");
    gcc(&t, "m", "int t(void);\nint start(void) { return t(); }\n");
    for (name, text) in defs {
        std::fs::write(t.path(name), text).unwrap();
    }
    let bald = bald_as(&t, "x86_64-w64-mingw32-ld");
    let dll_linker = reference().unwrap_or(&bald);
    link(&t, dll_linker, &["-shared", "-e", "0", "d.o", "-o", "d.dll"]);
    link(&t, dll_linker, &["-shared", "-e", "0", "e.o", "-o", "e.dll"]);
    for (linker, out) in gnu_outputs(&bald, ["ref.exe", "bald.exe"]) {
        for (inputs, dll) in orders {
            let mut args = vec!["-e", "start", "-o", out, "m.o"];
            args.extend(inputs);
            link(&t, linker, &args);
            assert_eq!(imported(&t.path(out)), [(dll.to_owned(), "t".to_owned())], "{out} {inputs:?}: {what}");
        }
    }
}

/// GNU ld collects every `.def` file of the link into one definition table and,
/// for a name imported twice, makes the import of the last IMPORTS entry:
/// `a.def b.def` imports `e.dll!t`, `b.def a.def` imports `d.dll!t` (the same
/// holds for two lines in one file).
#[test]
fn gnu_def_imports_repeated_name_imports_the_last_entry() {
    def_import_orders(
        &[("a.def", "IMPORTS\n    t=d.t\n"), ("b.def", "IMPORTS\n    t=e.t\n")],
        [(["a.def", "b.def"], "e.dll"), (["b.def", "a.def"], "d.dll")],
        "GNU ld imports t as the last IMPORTS entry names it",
    );
}

/// Repeating an identical binding does not move it after a distinct provider
/// already registered for the same public name, including direct DLL inputs.
#[test]
fn gnu_def_imports_keep_the_first_position_of_an_identical_binding() {
    let Some(t) = mingw(&[]) else { return };
    gcc(&t, "d", "__declspec(dllexport) int t(void) { return 1; }\n");
    gcc(&t, "e", "__declspec(dllexport) int t(void) { return 3; }\n");
    gcc(&t, "m", "int t(void);\nint start(void) { return t(); }\n");
    std::fs::write(t.path("a.def"), "IMPORTS\n t=d.t\n").unwrap();
    std::fs::write(t.path("b.def"), "IMPORTS\n t=e.t\n").unwrap();
    std::fs::write(t.path("triple.def"), "IMPORTS\n t=d.t\n t=e.t\n t=d.t\n").unwrap();
    let bald = bald_as(&t, "x86_64-w64-mingw32-ld");
    let dll_linker = reference().unwrap_or(bald.as_path());
    for name in ["d", "e"] {
        link(&t, dll_linker, &["-shared", "-e", "0", &format!("{name}.o"), "-o", &format!("{name}.dll")]);
    }
    for linker in reference().into_iter().chain(std::iter::once(bald.as_path())) {
        for providers in [
            vec!["triple.def"],
            vec!["a.def", "b.def", "a.def"],
            vec!["d.dll", "e.dll", "a.def"],
            vec!["a.def", "b.def", "d.dll"],
        ] {
            let mut args = vec!["-e", "start", "m.o", "-o", "repeat.exe"];
            args.extend(&providers);
            link(&t, linker, &args);
            assert_eq!(imported(&t.path("repeat.exe")), [("e.dll".to_owned(), "t".to_owned())], "{providers:?}");
        }
    }
}

/// GNU ld lets the later of the two import definitions of `t` stand: `d.dll
/// imports.def` imports `e.dll!t`, `imports.def d.dll` imports `d.dll!t` (an
/// import library, by contrast, wins in both orders in both linkers).
#[test]
fn gnu_def_imports_after_a_direct_dll_import_the_name() {
    def_import_orders(
        &[("imports.def", "IMPORTS\n    t=e.t\n")],
        [(["d.dll", "imports.def"], "e.dll"), (["imports.def", "d.dll"], "d.dll")],
        "GNU ld imports t from the later import definition",
    );
}

#[test]
fn gnu_exclude_libs_keeps_exporting_a_comdat_a_plain_object_also_defines() {
    let Some(t) = mingw(&["x86_64-w64-mingw32-g++"]) else { return };
    let inline = "extern \"C\" {\ninline int t(void) { return 2; }\n}\n";
    write_fixture(
        t.path("a.cpp"),
        format!("extern \"C\" int s[1] = {{1}};\n{inline}__attribute__((used)) static int (*keep_a)(void) = t;\n"),
    );
    write_fixture(t.path("o.cpp"), format!("{inline}__attribute__((used)) static int (*keep_o)(void) = t;\n"));
    run(command_in("x86_64-w64-mingw32-g++", t.path("")).args(["-O1", "-c", "a.cpp", "o.cpp"]));
    gcc(&t, "m", "extern int s[];\nint entry(void) { return s[0]; }\n");
    archive(&t, "liba.a", "a.o");
    let bald = bald_as(&t, "x86_64-w64-mingw32-ld");
    for (linker, out) in gnu_outputs(&bald, ["ref.dll", "bald.dll"]) {
        link(&t, linker, &["-shared", "-e", "0", "--exclude-libs=ALL", "m.o", "liba.a", "o.o", "-o", out]);
        let text = run(Command::new("llvm-readobj").arg("--coff-exports").arg(t.path(out)));
        let names: Vec<&str> = text.lines().filter_map(|line| line.trim().strip_prefix("Name: ")).collect();
        assert_eq!(names, ["entry", "t"], "{out}: GNU ld exports t, which the plain object o.o defines");
    }
}

#[test]
fn gnu_auto_import_of_data_from_an_import_library_links() {
    let Some(t) = mingw(&[]) else { return };
    gcc(&t, "ds", "__declspec(dllexport) int s[1] = {7};\n");
    gcc(&t, "ms", "extern int s[];\nint start(void) { return s[0]; }\nvoid _pei386_runtime_relocator(void) {}\n");
    let bald = bald_as(&t, "x86_64-w64-mingw32-ld");
    let dll_linker = reference().unwrap_or(&bald);
    link(&t, dll_linker, &["-shared", "-e", "0", "ds.o", "-o", "ds.dll", "--out-implib=libds.dll.a"]);
    let expected = [("ds.dll".to_owned(), "s".to_owned())];
    for (linker, out) in gnu_outputs(&bald, ["ref.exe", "bald.exe"]) {
        link(&t, linker, &["-e", "start", "ms.o", "libds.dll.a", "-o", out]);
        assert_eq!(imported(&t.path(out)), expected, "{out}: auto-import of s from ds.dll");
    }
}
