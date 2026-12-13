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
