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
    let mut t = TestDir::x86_64_quiet()?;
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
    let jump = address(" t grows@plt").unwrap_or_else(|| panic!("{symbols}"));
    assert_ne!(Some(jump), address(" T grows"));
    let [code, _] = told("objdump", &["-d", "--no-show-raw-insn"], &t.path("out"));
    assert!(code.contains("<grows@plt>\n"), "{code}");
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
