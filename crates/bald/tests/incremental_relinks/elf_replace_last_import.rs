#![cfg(target_os = "linux")]
//! Edits that take away the last use of a name a shared library defines.
use crate::elf_replace_discarded::{Session, patched};
use crate::support::gnu_dir;
use bald_test_support_base::bald_as;
use bald_test_support_base::elf_tools::available;
use bald_test_support_host_tools::skip_unless;
use std::path::Path;
use std::process::Command;

fn tool(name: &str, args: &[&str]) -> String {
    let output = Command::new(name).env("LC_ALL", "C").args(args).output().unwrap();
    assert!(output.status.success(), "{name}: {}", String::from_utf8_lossy(&output.stderr));
    String::from_utf8(output.stdout).unwrap()
}

/// What the loader is asked for: the names imported, with their versions,
/// the versions required and the libraries.
fn asked(image: &Path) -> Vec<String> {
    let image = image.to_str().unwrap();
    let names = tool("nm", &["-D", "--undefined-only", "--with-symbol-versions", image]);
    let mut asked: Vec<String> = names.lines().map(|line| line.trim().to_owned()).collect();
    let needed = tool("readelf", &["-dVW", image]);
    let needed = needed.lines().filter(|line| line.contains("(NEEDED)") || line.contains("Name: "));
    // (Without its place, index and flags.)
    asked.extend(needed.map(|line| match line.split_once("Name: ") {
        Some((_, version)) => version.split_whitespace().next().unwrap().to_owned(),
        None => line.split_once("(NEEDED)").unwrap().1.trim().to_owned(),
    }));
    asked.sort();
    asked
}

const MAIN: &str = "#include <stdio.h>\nint value(int);\nint main(void) { printf(\"%d\\n\", value(3)); return 0; }\n";

fn value(uses: &str) -> String {
    format!("#include <stdlib.h>\n#include <string.h>\n#include <unistd.h>\nint value(int x) {{ {uses} }}\n")
}

/// An import goes with its last use, whether an earlier patch added it or
/// the link had it, and may come back. The loader is then asked for what a
/// full link's image asks for: no other name, version or library. Names
/// still bound lazily bind as before, on their first call.
#[test]
fn an_import_goes_with_its_last_use() {
    skip_unless!(available("gcc") && available("readelf"), "skipping: gcc or readelf not available");
    let history = |more: &[&str]| {
        let temp = gnu_dir();
        let dir = temp.path();
        bald_as(dir, "ld.lld");
        // Every call stays one, by its own name.
        let flags = [&["-fno-builtin", "-U_FORTIFY_SOURCE"], more].concat();
        let session = Session { dir, driver: "gcc", flags: &flags, objects: &["main.o", "value.o", "other.o"] };
        for (name, text) in [
            ("main.c", MAIN),
            ("other.c", "#include <string.h>\nint length(const char *s) { return (int)strlen(s); }\n"),
        ] {
            std::fs::write(dir.join(name), text).unwrap();
            let output = Command::new("gcc").current_dir(dir).args(["-O1", "-c", name]).args(&flags).status().unwrap();
            assert!(output.success());
        }
        let all = "int length(const char *); return x + atoi(\"4\") + abs(-5) + (getpid() > 0) + length(\"six\");";
        session.step("value.c", &value(all), "16\n");
        session.step("value.c", &value(&all.replace("\"4\"", "\"5\"")), "17\n");
        for (uses, expected) in [
            // One goes, then another; then one comes back, and one comes
            // that the image never had.
            ("int length(const char *); return x + abs(-5) + (getpid() > 0) + length(\"six\");", "12\n"),
            ("int length(const char *); return x + (getpid() > 0) + length(\"six\");", "7\n"),
            ("int length(const char *); return x + atoi(\"4\") + (getpid() > 0) + length(\"six\");", "11\n"),
            ("return x + atoi(\"40\") + (getppid() >= 0) + (getpid() > 0);", "45\n"),
            ("return x + atoi(\"41\") + (getpid() > 0);", "45\n"),
            ("return x + 1;", "4\n"),
            ("return x + 2 + abs(-1);", "6\n"),
        ] {
            let stats = session.step("value.c", &value(uses), expected);
            patched(&stats);
            assert_eq!(asked(&dir.join("out")), asked(&dir.join("fresh")), "{more:?} {uses}\n{stats}");
        }
    };
    std::thread::scope(|scope| {
        scope.spawn(|| history(&["-fPIE", "-pie", "-Wl,-z,lazy"]));
        scope.spawn(|| history(&["-fPIE", "-pie", "-Wl,-z,now"]));
        scope.spawn(|| history(&["-fPIE", "-pie", "-fno-plt"]));
        scope.spawn(|| history(&["-fno-pie", "-no-pie", "-Wl,-z,lazy"]));
        scope.spawn(|| history(&["-fPIE", "-pie", "-ffunction-sections", "-Wl,--gc-sections,-z,lazy"]));
        scope.spawn(|| history(&["-fPIE", "-pie", "-fuse-ld=lld", "-Wl,-z,lazy"]));
    });
}

/// An edit takes away the copy of an inline function the image had, and its
/// object's last use of an import. The patch adds another object's copy, and
/// that object's older code still calls the import.
#[test]
fn an_import_stays_for_the_object_whose_inline_function_a_patch_adds() {
    skip_unless!(available("g++") && available("readelf"), "skipping: g++ or readelf not available");
    for collects in ["-Wl,--no-gc-sections", "-Wl,--gc-sections"] {
        let temp = gnu_dir();
        let dir = temp.path();
        bald_as(dir, "ld.lld");
        let flags = ["-fPIE", "-pie", "-fno-builtin", "-U_FORTIFY_SOURCE", "-ffunction-sections", collects];
        let session = Session { dir, driver: "g++", flags: &flags, objects: &["main.o", "value.o", "other.o"] };
        let shared = "#include <stdlib.h>\ninline __attribute__((noinline)) int shared(int x) { return x + 1; }\n";
        let other = format!("{shared}int other(int x) {{ return shared(x) + atoi(\"30\"); }}\n");
        for (name, text) in [("main.c", MAIN), ("other.c", other.as_str())] {
            std::fs::write(dir.join(name), text).unwrap();
            let output = Command::new("g++").current_dir(dir).args(["-O1", "-c", name]).args(flags).status().unwrap();
            assert!(output.success());
        }
        let value = |uses: &str| format!("{shared}int other(int);\nint value(int x) {{ return other(x) + {uses}; }}\n");
        session.step("value.c", &value("shared(5) + atoi(\"4\")"), "44\n");
        session.step("value.c", &value("shared(5) + atoi(\"5\")"), "45\n");
        let stats = session.step("value.c", &value("7"), "41\n");
        patched(&stats);
        assert!(stats.contains("1 added from unchanged inputs"), "{stats}");
        assert_eq!(asked(&dir.join("out")), asked(&dir.join("fresh")), "{collects}\n{stats}");
    }
}

/// An edit takes away a file's last `catch`, and with it the image's copy of
/// the pointer to the personality routine. Another file's unwind records
/// still use that pointer, which only they name.
#[test]
fn a_personality_stays_for_another_objects_unwind_records() {
    skip_unless!(available("g++") && available("readelf"), "skipping: g++ or readelf not available");
    for more in [&["-Wl,--gc-sections"][..], &["-ffunction-sections", "-Wl,--gc-sections"], &["-Wl,--no-gc-sections"]] {
        let temp = gnu_dir();
        let dir = temp.path();
        let flags = [&["-fPIE", "-pie", "-fno-builtin"], more].concat();
        let session = Session { dir, driver: "g++", flags: &flags, objects: &["main.o", "value.o", "other.o"] };
        let other = "int other(int x) { try { if (x > 2) throw x; return 1; } catch (int e) { return e + 1; } }\n";
        for (name, text) in [("main.c", MAIN), ("other.c", other)] {
            std::fs::write(dir.join(name), text).unwrap();
            let output = Command::new("g++").current_dir(dir).args(["-O1", "-c", name]).args(&flags).status().unwrap();
            assert!(output.success());
        }
        let value = |uses: &str| format!("int other(int);\nint value(int x) {{ {uses} }}\n");
        let catches =
            |by: u32| value(&format!("try {{ throw x + {by}; }} catch (int e) {{ x = e; }} return other(x);"));
        session.step("value.c", &catches(1), "5\n");
        session.step("value.c", &catches(2), "6\n");
        // It goes, comes back and goes from an image that has the other object's copy.
        for (text, expected) in
            [(value("return other(x) + 7;"), "11\n"), (catches(3), "7\n"), (value("return other(x) + 8;"), "12\n")]
        {
            let stats = session.step("value.c", &text, expected);
            patched(&stats);
            assert_eq!(asked(&dir.join("out")), asked(&dir.join("fresh")), "{more:?}\n{stats}");
        }
    }
}

/// A library taken only as needed goes with the last import it defines:
/// the image would still load it, so the link runs in full. What a patch
/// added does not keep the library in place of what the link had.
#[test]
fn a_librarys_last_import_takes_the_library_with_it() {
    skip_unless!(available("gcc") && available("readelf"), "skipping: gcc or readelf not available");
    let temp = gnu_dir();
    let dir = temp.path();
    let flags = ["-fPIE", "-pie", "-fno-builtin", "-Wl,--as-needed", "-lm"];
    let session = Session { dir, driver: "gcc", flags: &flags, objects: &["main.o", "value.o"] };
    std::fs::write(dir.join("main.c"), MAIN).unwrap();
    assert!(Command::new("gcc").current_dir(dir).args(["-c", "main.c", "-fPIE"]).status().unwrap().success());
    let step = |value: &str, expected: &str| {
        let text = format!("#include <math.h>\nint value(int x) {{ return (int)({value}); }}\n");
        let stats = session.step("value.c", &text, expected);
        assert_eq!(asked(&dir.join("out")), asked(&dir.join("fresh")), "{value}\n{stats}");
        stats
    };
    step("sqrt(x + 6) + cbrt(x + 5)", "5\n");
    step("sqrt(x + 6) + cbrt(x + 24)", "6\n");
    patched(&step("sqrt(x + 22) + fmax(x, 4)", "9\n"));
    patched(&step("sqrt(x + 13) + fmax(x, 5)", "9\n"));
    let stats = step("fmax(x, 6)", "6\n");
    assert!(stats.contains("the last import a shared library was linked for goes"), "{stats}");
    let stats = step("x + 4", "7\n");
    assert!(stats.contains("the last import a shared library was linked for goes"), "{stats}");
}

/// The object that called a function defines it weakly too, and that copy lost. Once the call goes, a full link collects
/// the other object's function, and with it the last reference to a library.
#[test]
fn a_library_goes_with_a_function_that_won_over_the_edited_objects_own() {
    skip_unless!(available("gcc") && available("readelf"), "skipping: gcc or readelf not available");
    let temp = gnu_dir();
    let dir = temp.path();
    bald_as(dir, "ld.lld");
    let flags = ["-fPIE", "-pie", "-fno-builtin", "-ffunction-sections", "-Wl,--gc-sections,--as-needed", "-lm"];
    let flags = [&flags[..], &["-fuse-ld=lld"]].concat();
    let session = Session { dir, driver: "gcc", flags: &flags, objects: &["main.o", "value.o", "other.o"] };
    let other = "double cbrt(double);\nint root(int x) { return (int)cbrt(x); }\nint other(int x) { return x; }\n";
    for (name, text) in [("main.c", MAIN), ("other.c", other)] {
        std::fs::write(dir.join(name), text).unwrap();
        let output = Command::new("gcc").current_dir(dir).args(["-O1", "-c", name]).args(&flags).status().unwrap();
        assert!(output.success());
    }
    for (value, expected) in [("root(27) + other(x)", "6\n"), ("root(64) + other(x)", "7\n"), ("other(x) + 2", "5\n")] {
        let text = format!(
            "int root(int), other(int);\n__attribute__((weak)) int root(int x) {{ return x; }}\n\
             int value(int x) {{ return {value}; }}\n"
        );
        let stats = session.step("value.c", &text, expected);
        assert_eq!(asked(&dir.join("out")), asked(&dir.join("fresh")), "{value}\n{stats}");
    }
}

/// A definition that the image exports is kept without a use in the link. That holds too after a patch laid its
/// object out again, which ends the recorded chain from a root to it. A patch used to clear such a function when the
/// last code that called it in the link went, and the library then called into padding.
#[test]
fn a_function_only_a_library_calls_outlives_its_last_use_in_the_link() {
    skip_unless!(available("gcc"), "skipping: gcc not available");
    let temp = gnu_dir();
    let dir = temp.path();
    let compile = ["-O1", "-c", "-fPIE", "-ffunction-sections"];
    let write = |name: &str, text: &str, args: &[&str]| {
        std::fs::write(dir.join(name), text).unwrap();
        assert!(Command::new("gcc").current_dir(dir).args(args).arg(name).status().unwrap().success());
    };
    let kept = |version: u32, room: &str| {
        format!("#include <stdlib.h>\nint inner(int);\nint kept(int x) {{ {room} return inner(x) + {version}; }}\n")
    };
    let value = |uses: &str| format!("int chain(int), outside(int);\nint value(int x) {{ return {uses}; }}\n");
    let library = "int kept(int) __attribute__((weak));\nint outside(int x) { return kept(x); }\n";
    write("outside.c", library, &["-O1", "-shared", "-fPIC", "-o", "liboutside.so"]);
    write("main.c", MAIN, &compile);
    write("chain.c", "int kept(int);\nint chain(int x) { return kept(x) + 1; }\n", &compile);
    write("inner.c", "int inner(int x) { return x + 1; }\n", &compile);
    write("value.c", &value("chain(x) + outside(x)"), &compile);
    let flags = ["-fPIE", "-pie", "-ffunction-sections", "-Wl,--gc-sections", "liboutside.so", "-Wl,-rpath,$ORIGIN"];
    let objects = &["main.o", "value.o", "chain.o", "kept.o", "inner.o"];
    let session = Session { dir, driver: "gcc", flags: &flags, objects };
    session.step("kept.c", &kept(10, ""), "29\n");
    // The function moves with its object, and then loses its callers.
    patched(&session.step("kept.c", &kept(20, "if (x > 90) abort(); if (x < -90) exit(3);"), "49\n"));
    patched(&session.step("value.c", &value("outside(x)"), "24\n"));
}

/// A function that the link collected refers weakly to what a library defines, and nothing else does. An edit that
/// calls the function brings the import with it. A patch used to leave the reference at zero.
#[test]
fn a_weak_import_comes_with_the_function_that_uses_it() {
    skip_unless!(available("gcc") && available("readelf"), "skipping: gcc or readelf not available");
    let temp = gnu_dir();
    let dir = temp.path();
    let write = |name: &str, text: &str, args: &[&str]| {
        std::fs::write(dir.join(name), text).unwrap();
        assert!(Command::new("gcc").current_dir(dir).args(args).arg(name).status().unwrap().success());
    };
    let hopes = "extern int offered(int) __attribute__((weak));\nint plain(int x) { return x; }\n\
        int hopes(int x) { return offered ? offered(x) : -1; }\n";
    write(
        "offers.c",
        "int offered(int x) { return x + 10; }\nint used(int x) { return x + 1; }\n",
        &["-O1", "-shared", "-fPIC", "-o", "liboffers.so"],
    );
    write("main.c", MAIN, &["-O1", "-c", "-fPIE", "-ffunction-sections"]);
    write("hopes.c", hopes, &["-O1", "-c", "-fPIE", "-ffunction-sections"]);
    let flags = ["-fPIE", "-pie", "-ffunction-sections", "-Wl,--gc-sections", "liboffers.so", "-Wl,-rpath,$ORIGIN"];
    let session = Session { dir, driver: "gcc", flags: &flags, objects: &["main.o", "value.o", "hopes.o"] };
    let value = |uses: &str| format!("int plain(int), hopes(int), used(int);\nint value(int x) {{ return {uses}; }}\n");
    session.step("value.c", &value("plain(x) + used(x)"), "7\n");
    session.step("value.c", &value("plain(x) + used(x) + 1"), "8\n");
    let stats = session.step("value.c", &value("plain(x) + used(x) + hopes(x)"), "20\n");
    assert_eq!(asked(&dir.join("out")), asked(&dir.join("fresh")), "{stats}");
}

/// A function that nothing calls refers strongly to a name that a library defines. An edit adds the first reference
/// that stays, a weak one. A full link's import is strong, and a patch's was weak: without the name the loader then
/// starts a program that it should refuse.
#[test]
fn a_new_weak_import_is_strong_where_unused_code_refers_to_it_so() {
    skip_unless!(available("gcc") && available("readelf"), "skipping: gcc or readelf not available");
    let temp = gnu_dir();
    let dir = temp.path();
    let write = |name: &str, text: &str, args: &[&str]| {
        std::fs::write(dir.join(name), text).unwrap();
        assert!(Command::new("gcc").current_dir(dir).args(args).arg(name).status().unwrap().success());
    };
    let offers = "int offered(int x) { return x + 10; }\nint used(int x) { return x + 1; }\n";
    write("offers.c", offers, &["-O1", "-shared", "-fPIC", "-o", "liboffers.so"]);
    write("main.c", MAIN, &["-O1", "-c", "-fPIE", "-ffunction-sections"]);
    let spare = "int offered(int);\nint spare(int x) { return offered(x); }\n";
    write("spare.c", spare, &["-O1", "-c", "-fPIE", "-ffunction-sections"]);
    let flags = ["-fPIE", "-pie", "-ffunction-sections", "-Wl,--gc-sections", "liboffers.so", "-Wl,-rpath,$ORIGIN"];
    let session = Session { dir, driver: "gcc", flags: &flags, objects: &["main.o", "value.o", "spare.o"] };
    let value = |uses: &str| {
        format!(
            "int used(int);\nextern int offered(int) __attribute__((weak));\nint value(int x) {{ return {uses}; }}\n"
        )
    };
    session.step("value.c", &value("used(x)"), "4\n");
    patched(&session.step("value.c", &value("used(x) + 1"), "5\n"));
    let stats = session.step("value.c", &value("used(x) + (offered ? offered(x) : 0)"), "17\n");
    let bound = |image: &str| tool("nm", &["-D", "--undefined-only", dir.join(image).to_str().unwrap()]);
    let offered = |image: &str| bound(image).lines().find(|line| line.ends_with(" offered")).map(str::to_owned);
    assert_eq!(offered("out"), offered("fresh"), "{stats}");
    assert!(offered("out").unwrap().contains(" U "), "{stats}");
}

/// Two objects define a name, and the second one refers to it: that leads to the first copy, which alone uses the
/// import. The edit takes away the use that kept the copy so far, and the last other one of the import.
#[test]
fn an_import_stays_for_a_copy_that_only_an_object_with_a_copy_of_its_own_uses() {
    skip_unless!(available("gcc") && available("readelf"), "skipping: gcc or readelf not available");
    let weak = |body: &str| format!("__attribute__((weak, noinline)) int asks(void) {{ return {body}; }}\n");
    let unique = |word: &str| {
        format!(
            "__asm__(\".section .data.rel.table,\\\"awG\\\",@progbits,table,comdat\\n.globl table\\n\"\n\
            \".type table,@gnu_unique_object\\n.size table,8\\n.balign 8\\ntable: .quad {word}\\n.text\");\n\
            extern int (*table)(void);\n"
        )
    };
    let copies = [
        ("int asks(void);", weak("getpid() > 0"), weak("5"), "asks()"),
        ("extern int (*table)(void);", unique("getpid"), unique("0"), "(table() > 0)"),
    ];
    for (says, first, second, call) in copies {
        let temp = gnu_dir();
        let dir = temp.path();
        let write = |name: &str, text: &str| {
            std::fs::write(dir.join(name), format!("#include <unistd.h>\n{text}")).unwrap();
            let args = ["-O1", "-c", "-fPIE", "-ffunction-sections", name];
            assert!(Command::new("gcc").current_dir(dir).args(args).status().unwrap().success());
        };
        write("main.c", MAIN);
        write("first.c", &first);
        write("second.c", &format!("{second}int other(void) {{ return {call}; }}\n"));
        let flags = ["-fPIE", "-pie", "-ffunction-sections", "-Wl,--gc-sections"];
        let session =
            Session { dir, driver: "gcc", flags: &flags, objects: &["main.o", "value.o", "first.o", "second.o"] };
        let value = |uses: &str| {
            format!("#include <unistd.h>\n{says}\nint other(void);\nint value(int x) {{ return {uses}; }}\n")
        };
        session.step("value.c", &value(&format!("x + other() + {call} + (getpid() > 0)")), "6\n");
        let stats = session.step("value.c", &value("x + other()"), "4\n");
        patched(&stats);
        assert_eq!(asked(&dir.join("out")), asked(&dir.join("fresh")), "{stats}");
    }
}
