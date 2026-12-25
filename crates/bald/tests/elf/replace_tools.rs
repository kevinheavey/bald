//! What other tools make of an image that a patch laid out again, which
//! running it does not show.
use super::{available, checked_log, expect_route, incremental_driver};
use bald_test_support_base::elf_core::TestDir;
use std::path::{Path, PathBuf};
use std::process::Command;

const COMPILE: &[&str] = &["-O1", "-g", "-fPIE", "-ffunction-sections", "-fdata-sections"];
const MAIN: &str = "#include <stdio.h>\nint grows(int), other(int);\n\
    int main(int c, char **v) { printf(\"%d %d\\n\", grows(c), other(c)); return 0; }";
const OTHER: &str = "int grows(int); int other(int x) { return grows(x) + 1; }";
const OLD: &str = "outdated-constant-table";
/// Too long for the place of `OLD`.
const NEW: &str = "a-current-table-that-is-longer-than-the-outdated-one";

fn grows(body: &str, table: &str) -> String {
    format!(
        "int g; static const char table[] = \"{table}\"; \
         __attribute__((noinline)) int grows(int x) {{ {body} return x + g + table[x & 7]; }}"
    )
}

/// Link, then patch in an edit that moves `grows` to the end of the file.
fn patched() -> Option<TestDir> {
    let mut t = TestDir::x86_64()?;
    let small = grows("", OLD);
    let inputs: Vec<PathBuf> = [("main.c", MAIN), ("grows.c", &small), ("other.c", OTHER)]
        .map(|(name, source)| t.obj(name, source, COMPILE))
        .into();
    let link = |t: &TestDir| {
        let mut command = incremental_driver(t, "cc", &["-pie"], "out", "out");
        checked_log(command.env("BALD_INTERNAL_REPLACE_SPACING", "0").args(&inputs))
    };
    expect_route(link(&t), "full");
    t.obj("grows.c", &grows("for (int i = 0; i < x; i++) g += i * x; x *= 77;", NEW), COMPILE);
    expect_route(link(&t), "replace");
    Some(t)
}

/// Standard output, then standard error.
fn told(command: &str, args: &[&str], image: &Path) -> [String; 2] {
    let output = Command::new(command).args(args).arg(image).env("LC_ALL", "C").output().unwrap();
    [output.stdout, output.stderr].map(|text| String::from_utf8_lossy(&text).into_owned())
}

#[test]
fn an_emptied_debug_unit_reads_without_a_warning() {
    let Some(t) = patched() else { return };
    for args in [["--debug-dump=info"], ["--debug-dump=aranges"]] {
        let [out, err] = told("readelf", &args, &t.path("out"));
        assert!(!out.contains("Warning") && !err.contains("Warning"), "{args:?}: {err}");
    }
    if available("llvm-symbolizer") {
        let obj = format!("--obj={}", t.path("out").display());
        let output = Command::new("llvm-symbolizer").args([&obj, "0x1000"]).output().unwrap();
        assert_eq!(String::from_utf8_lossy(&output.stderr), "");
    }
}

/// A backtrace taken at the jump left at a function's old address, and a
/// disassembly of a call to it, name the function and not a neighbour.
#[test]
fn the_jump_to_a_moved_function_has_a_name() {
    let Some(t) = patched() else { return };
    let [symbols, _] = told("nm", &[], &t.path("out"));
    let address = |name: &str| symbols.lines().find_map(|line| line.strip_suffix(name)?.split(' ').next());
    let jump = address(" t _ZThn0_5grows").unwrap_or_else(|| panic!("{symbols}"));
    assert_ne!(Some(jump), address(" T grows"));
    let [code, _] = told("objdump", &["-d", "--no-show-raw-insn"], &t.path("out"));
    assert!(code.contains("<_ZThn0_5grows>\n"), "{code}");
}

#[test]
fn constants_an_edit_drops_leave_the_file() {
    let Some(t) = patched() else { return };
    let image = std::fs::read(t.path("out")).unwrap();
    assert!(!image.windows(OLD.len()).any(|bytes| bytes == OLD.as_bytes()));
}

/// `dwz` moves what follows the debug sections. It has to see that a patch
/// put loaded sections there, and leave the file as it is.
#[test]
fn dwz_does_not_break_a_patched_image() {
    let Some(t) = patched() else { return };
    let [headers, _] = told("readelf", &["-SW"], &t.path("out"));
    let text = headers.lines().find(|line| line.contains(" .bald.text ")).unwrap();
    assert_eq!(text.split_whitespace().last(), Some("4096"), "{text}");
    if available("dwz") {
        let image = t.path("out");
        let before = Command::new(&image).output().unwrap();
        Command::new("dwz").arg(&image).output().unwrap();
        let after = Command::new(&image).output().unwrap();
        assert!(after.status.success());
        assert_eq!(before.stdout, after.stdout);
    }
}

/// Where a debugger is after `step` at `other`'s call to `grows`, in an
/// object that no patch has changed.
fn stepped(t: &TestDir) {
    let image = t.path("out");
    if available("gdb") {
        let args = ["-nx", "-batch", "-ex", "break other", "-ex", "run", "-ex", "step", "-ex", "backtrace 1"];
        let [out, err] = told("gdb", &args, &image);
        assert!(out.lines().any(|line| line.starts_with("#0  grows (")), "{out}{err}");
    }
    if available("lldb") {
        let args = ["--no-lldbinit", "-b", "-o", "b other", "-o", "run", "-o", "step", "-o", "frame info"];
        let [out, err] = told("lldb", &args, &image);
        assert!(out.lines().any(|line| line.starts_with("frame #0") && line.contains("`grows(")), "{out}{err}");
    }
}

/// A debugger steps into a function that a patch moved from a call that
/// still goes to the jump at its old address, and so after another edit.
#[test]
fn a_debugger_steps_into_a_moved_function() {
    let Some(mut t) = patched() else { return };
    stepped(&t);
    t.obj("grows.c", &grows("for (int i = 0; i < x; i++) g += i ^ x; g *= g + 3; g ^= x << 3; x *= 78;", NEW), COMPILE);
    let inputs = ["main.o", "grows.o", "other.o"].map(|name| t.path(name));
    let mut command = incremental_driver(&t, "cc", &["-pie"], "out", "out");
    expect_route(checked_log(command.env("BALD_INTERNAL_REPLACE_SPACING", "0").args(&inputs)), "replace");
    stepped(&t);
    // The first patch's jump is not described twice.
    let [lines, err] = told("readelf", &["--debug-dump=decodedline"], &t.path("out"));
    assert_eq!(err, "");
    assert_eq!(
        told("readelf", &["--debug-dump=info"], &t.path("out"))[0].matches("DW_AT_high_pc     : 0x9\n").count(),
        1
    );
    assert!(lines.contains("<jump>"), "{lines}");
}

/// GDB finds a function by its name, and here another file has a static
/// one of the same name, which it might take instead.
#[test]
fn a_debugger_steps_into_a_moved_function_that_shares_its_name() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let hidden = "__attribute__((visibility(\"hidden\"))) int grows(int);\n";
    let other = "int later; static __attribute__((noinline)) int grows(int x) { later++; return x; }\n\
        int another(int x) { return grows(x) + grows(x + 1); }";
    let sources = [("another.c", other), ("main.c", MAIN), ("grows.c", &format!("{hidden}{}", grows("", OLD)))];
    let mut inputs: Vec<PathBuf> = sources.map(|(name, source)| t.obj(name, source, COMPILE)).into();
    inputs.push(t.obj("other.c", OTHER, COMPILE));
    let link = |t: &TestDir| {
        let mut command = incremental_driver(t, "cc", &["-pie", "-Wl,-u,another"], "out", "out");
        checked_log(command.env("BALD_INTERNAL_REPLACE_SPACING", "0").args(&inputs))
    };
    expect_route(link(&t), "full");
    // Twice, as the second patch replaces the names that the first added.
    for body in ["for (int i = 0; i < x; i++) g += i * x; x *= 77;", "for (int i = 0; i < x; i++) g ^= i * x; x *= 5;"]
    {
        t.obj("grows.c", &format!("{hidden}{}", grows(body, NEW)), COMPILE);
        expect_route(link(&t), "replace");
        let [symbols, _] = told("nm", &[], &t.path("out"));
        for name in [" t grows.moved", " t _ZThn0_11grows.moved"] {
            assert_eq!(symbols.lines().filter(|line| line.ends_with(name)).count(), 1, "{symbols}");
        }
        stepped(&t);
    }
}

/// Merged constants belong to no object's range. The names an edited object
/// had for them go with its other locals, and an unchanged object's stay,
/// even for the same constant by the same name.
#[test]
fn an_edited_objects_names_for_merged_constants_are_not_listed_twice() {
    let Some(mut t) = TestDir::x86_64() else { return };
    // Not every compiler merges arrays: name the section.
    let constant = |name: &str, values: &str| {
        format!(
            "extern const int {name}[2] __attribute__((visibility(\"hidden\")));\n\
             __asm__(\".pushsection .rodata.cst8,\\\"aM\\\",@progbits,8\\n.p2align 3\\n\"\n\
             \"{name}: .long {values}\\n.popsection\");\n"
        )
    };
    let same = constant("same", "7, 8");
    let source = |body: &str| {
        let own = constant("own", "4, 9");
        format!("{own}{same}int edited(int x) {{ {body} return own[x & 1] + same[x & 1]; }}")
    };
    let kept = format!(
        "{same}int edited(int); int main(int c, char **v) {{ return edited(c) - 17; }}\n\
         __attribute__((used)) int kept(int x) {{ return same[x & 1]; }}"
    );
    let inputs: Vec<PathBuf> =
        [("kept.c", kept.as_str()), ("edited.c", &source(""))].map(|(name, text)| t.obj(name, text, COMPILE)).into();
    let link = |t: &TestDir| {
        let mut command = incremental_driver(t, "cc", &["-pie"], "out", "out");
        checked_log(command.env("BALD_INTERNAL_REPLACE_SPACING", "0").args(&inputs))
    };
    expect_route(link(&t), "full");
    let names = |t: &TestDir| {
        let [symbols, _] = told("nm", &[], &t.path("out"));
        let count = |name: &str| symbols.lines().filter(|line| line.contains(name)).count();
        [count(" r own"), count(" r same")]
    };
    assert_eq!(names(&t), [1, 2]);
    for body in ["if (x == 9) return 2;", "if (x == 8) return x * 3;"] {
        t.obj("edited.c", &source(body), COMPILE);
        expect_route(link(&t), "replace");
        assert_eq!(names(&t), [1, 2]);
        assert!(Command::new(t.path("out")).status().unwrap().success());
    }
}

/// What an empty section names, such as a value of no size, has an address
/// in no object's range. Patch after patch it is listed once, beside an
/// unchanged object's of the same name.
#[test]
fn an_edited_objects_names_for_empty_sections_do_not_pile_up() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let empty = "extern const char nothing[] __attribute__((visibility(\"hidden\")));\n\
        __asm__(\".pushsection .rodata.nothing,\\\"a\\\",@progbits\\nnothing:\\n.popsection\");\n";
    let source = |body: &str| format!("{empty}int edited(int x) {{ {body} return nothing ? x : 0; }}");
    let kept = format!(
        "{empty}int edited(int); int main(int c, char **v) {{ return edited(c) - 1; }}\n\
         __attribute__((used)) const void *kept(void) {{ return nothing; }}"
    );
    let inputs: Vec<PathBuf> =
        [("kept.c", kept.as_str()), ("edited.c", &source(""))].map(|(name, text)| t.obj(name, text, COMPILE)).into();
    let link = |t: &TestDir| {
        let mut command = incremental_driver(t, "cc", &["-pie"], "out", "out");
        checked_log(command.env("BALD_INTERNAL_REPLACE_SPACING", "0").args(&inputs))
    };
    expect_route(link(&t), "full");
    for edit in 0..5 {
        let [symbols, _] = told("nm", &[], &t.path("out"));
        assert_eq!(
            symbols.lines().filter(|line| line.ends_with(" r nothing")).count(),
            2,
            "after {edit} edits: {symbols}"
        );
        t.obj("edited.c", &source(&format!("if (x == {edit} + 9) return x * {edit} + 2;").repeat(edit + 1)), COMPILE);
        expect_route(link(&t), "replace");
        assert!(Command::new(t.path("out")).status().unwrap().success());
    }
}

/// `strip` numbers the sections that it keeps again, except in the table of
/// the loader's symbols. A patch's sections come before those that go, or a
/// program linked with the library would find its symbols in no section.
#[test]
fn a_patched_library_keeps_its_exports_when_stripped() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let source = |more: &str| {
        format!(
            "extern int printf(const char *, ...);\nint shown[4] = {{ 41, 42 }};\n{more}\nint use(void) {{ return printf(\"%d\\n\", shown[1]); }}\n"
        )
    };
    let flags = ["-O0", "-g", "-fPIC"];
    let inputs = [t.obj("lib.c", &source(""), &flags)];
    let link = |t: &TestDir| {
        let mut command = incremental_driver(t, "cc", &["-shared"], "libuse.so", "libuse.so");
        checked_log(command.env("BALD_INTERNAL_REPLACE_SPACING", "0").args(&inputs))
    };
    expect_route(link(&t), "full");
    let more = "int more[4] = { 1, 2, 3 }; int added(int x) { more[x] = x; return more[x] * x + shown[x]; }";
    t.obj("lib.c", &source(more), &flags);
    expect_route(link(&t), "replace");
    // It copies `shown` into itself.
    let user = "extern int shown[4], use(void); int main(void) { shown[1]++; return use() != 3; }";
    let main = t.obj("main.c", user, &["-O1", "-fno-pic"]);
    let strips = ["strip", "llvm-strip", "eu-strip"];
    for strip in strips.into_iter().filter(|strip| available(strip)) {
        let stripped = t.path("libstripped.so");
        assert!(Command::new(strip).arg("-o").arg(&stripped).arg(t.path("libuse.so")).status().unwrap().success());
        let [symbols, err] = told("readelf", &["--dyn-syms", "-W"], &stripped);
        assert!(!symbols.contains("BAD") && !err.contains("arning"), "{strip}: {symbols}{err}");
        let exe = t.path("main");
        let mut command = Command::new("cc");
        command.args(["-no-pie", "-fuse-ld=bfd", "-o"]).arg(&exe).arg(&main).arg(&stripped);
        assert!(command.arg(format!("-Wl,-rpath,{}", t.path("").display())).status().unwrap().success());
        let output = Command::new(&exe).output().unwrap();
        assert_eq!((output.status.code(), output.stdout.as_slice()), (Some(0), b"43\n".as_slice()), "{strip}");
    }
}

/// What a patch leaves of old debug information does not stop the tools that
/// packages of programs are made with.
#[test]
fn emptied_debug_units_do_not_stop_other_tools() {
    let Some(mut t) = patched() else { return };
    // A second object with units that a patch empties.
    t.obj("other.c", "int grows(int); int other(int x) { return grows(x) * grows(x + 1) + x * x * 7 + 1; }", COMPILE);
    let inputs = ["main.o", "grows.o", "other.o"].map(|name| t.path(name));
    let mut command = incremental_driver(&t, "cc", &["-pie"], "out", "out");
    expect_route(checked_log(command.env("BALD_INTERNAL_REPLACE_SPACING", "0").args(&inputs)), "replace");
    if available("abidw") {
        let output = Command::new("abidw").arg(t.path("out")).output().unwrap();
        assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
        assert!(String::from_utf8_lossy(&output.stdout).contains("name='grows'"));
    }
    if available("debugedit") {
        std::fs::copy(t.path("out"), t.path("edited")).unwrap();
        let output =
            Command::new("debugedit").args(["-b", "/no", "-d", "/where"]).arg(t.path("edited")).output().unwrap();
        assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
    }
}
