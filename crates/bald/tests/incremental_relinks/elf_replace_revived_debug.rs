#![cfg(target_os = "linux")]
use crate::support::{checked, scratch, write};
use bald_test_support_base::elf_tools::available;
use std::path::Path;
use std::process::Command;

const ENTRY: &str = "int f1(int); int f2(int);\n\
    void _start(void) { int r = CALLS; \
    __asm__ volatile(\"syscall\" :: \"a\"(60), \"D\"(r & 255)); __builtin_unreachable(); }\n";

/// The source line a debugger gives for function `name` of `image`.
fn line_of(dir: &Path, image: &str, name: &str) -> String {
    let symbols = Command::new("llvm-nm").arg(image).current_dir(dir).output().unwrap();
    let symbols = String::from_utf8(symbols.stdout).unwrap();
    let address = symbols
        .lines()
        .find_map(|line| line.strip_suffix(&format!(" T {name}")))
        .unwrap_or_else(|| panic!("{image} has no {name}:\n{symbols}"));
    let line = Command::new("llvm-addr2line").args(["-e", image, &format!("0x{address}")]).current_dir(dir).output();
    let line = String::from_utf8(line.unwrap().stdout).unwrap();
    line.trim().rsplit('/').next().unwrap().to_owned()
}

/// A collecting full link drops `f1`, which nothing calls, and its debug
/// description with it: what refers to it there refers to no address. Once
/// the edit calls `f1`, re-place adds it from the unchanged `u0.o`, and a
/// debugger must find its source there as in a full link, not lose it.
#[test]
fn replace_describes_a_section_it_adds_to_an_unchanged_object() {
    bald_test_support_host_tools::skip_unless!(
        available("gcc") && available("llvm-nm") && available("llvm-addr2line"),
        "skipping: gcc or LLVM tools not available"
    );
    let temp = scratch(&["ld"]);
    let dir = temp.path();
    write(dir, "u0.c", "int f1(int x) {\n  return x * 3;\n}\nint f2(int x) {\n  return x + 1;\n}\n");
    let compile = |file: &str| checked(dir, "gcc", "0", &["-O1", "-g", "-ffunction-sections", "-c", file]);
    compile("u0.c");
    write(dir, "entry.c", &ENTRY.replace("CALLS", "f2(1)"));
    compile("entry.c");
    let link = |out: &str, cache: &str, extra: &[&str]| {
        let options = ["--incremental", "--no-fork", "-static", "-e", "_start", "--gc-sections", "-o", out];
        checked(dir, "./ld", cache, &[&options[..], &["entry.o", "u0.o"], extra].concat())
    };
    let cache = dir.join("cache");
    let cache = cache.to_str().unwrap();
    link("out", cache, &[]);
    write(dir, "entry.c", &ENTRY.replace("CALLS", "f2(1) + f1(2)"));
    compile("entry.c");
    let stats = link("out", cache, &["--stats"]);
    assert!(stats.contains("1 added from unchanged inputs"), "{stats}");
    link("fresh", "0", &[]);
    // GCC can attribute the entry address to the declaration or the first statement.
    for (name, lines) in [("f1", ["u0.c:1", "u0.c:2"]), ("f2", ["u0.c:4", "u0.c:5"])] {
        let fresh = line_of(dir, "fresh", name);
        assert!(lines.contains(&fresh.as_str()), "unexpected location for {name}: {fresh}");
        assert_eq!(line_of(dir, "out", name), fresh, "{name} after:\n{stats}");
    }
}

/// LLD describes folded code once, in the object whose copy is kept. An edit that takes that copy away leaves the code
/// to the functions folded into it, whose unchanged object calls them dead: only a full link can describe them.
#[test]
fn folded_code_stays_described_when_an_edit_takes_the_copy_that_was_kept() {
    bald_test_support_host_tools::skip_unless!(
        available("gcc") && available("llvm-nm") && available("llvm-addr2line"),
        "skipping: gcc or LLVM tools not available"
    );
    let kept = "int kept(int x) {\n  return x * 77 + 5;\n}\n";
    let [other, longer] = ["x + 1", "x * 6 + 1"].map(|value| format!("int other(int x) {{\n  return {value};\n}}\n"));
    let whole = format!("{kept}{other}");
    let grown = format!("{kept}{longer}");
    let changed = whole.replace("77", "78");
    for version in ["-gdwarf-4", "-gdwarf-5"] {
        // Whether each edit is patched, too.
        let removed = [(&whole, false), (&grown, true), (&other, false)];
        let replaced = [(&whole, false), (&changed, false)];
        for edits in [&removed[..], &replaced] {
            let temp = scratch(&["ld.lld"]);
            let dir = temp.path();
            let compile = |file: &str, text: &str| {
                write(dir, file, text);
                checked(dir, "gcc", "0", &["-O1", version, "-ffunction-sections", "-c", file]);
            };
            compile("entry.c", &ENTRY.replace("CALLS", "f2(1)"));
            compile("calls.c", "int f1(int), other(int);\nint f2(int x) {\n  return f1(x) + other(x);\n}\n");
            compile("twin.c", "int f1(int x) {\n  return x * 77 + 5;\n}\n");
            let link = |out: &str, cache: &str| {
                let options = ["--incremental", "--no-fork", "--stats", "-e", "_start", "--icf=all", "-o", out];
                checked(dir, "./ld.lld", cache, &[&options[..], &["entry.o", "calls.o", "edited.o", "twin.o"]].concat())
            };
            let cache = dir.join("cache");
            for &(text, patched) in edits {
                compile("edited.c", text);
                let stats = link("out", cache.to_str().unwrap());
                link("fresh", "0");
                for name in ["f1", "other"] {
                    let fresh = line_of(dir, "fresh", name);
                    assert!(fresh.contains(".c:"), "{version}: {name} is at {fresh} in a full link");
                    assert_eq!(line_of(dir, "out", name), fresh, "{version}: {name} after {text}\n{stats}");
                }
                assert_eq!(stats.contains("replace-link:"), patched, "{version} {text}\n{stats}");
            }
        }
    }
}
