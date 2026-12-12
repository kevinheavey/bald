#![cfg(target_os = "linux")]
use crate::support::{checked, scratch, write};
use bald_test_support_base::elf_tools::available;
use std::process::Command;

const ENTRY: &str = "int f4(int); int f9(int);\n\
    void _start(void) { int r = f4(1) CALLS; \
    __asm__ volatile(\"syscall\" :: \"a\"(60), \"D\"(r & 255)); __builtin_unreachable(); }\n";

/// A full link that collects unused sections notes one chain from a root to
/// each section it keeps. `f12` is first reached through `f9` and `f11`,
/// and `f4`, in an object that does not change, calls it too. When the edit
/// drops the only call to `f9`, the noted chain breaks, but `f4` still keeps
/// `f12`: the re-placed image must keep it and the call to it, as a full link
/// does, rather than leave the call aimed at the gap where `f12` was.
#[test]
fn replace_keeps_a_section_an_unchanged_object_still_uses_after_its_noted_chain_breaks() {
    bald_test_support_host_tools::skip_unless!(available("gcc"), "skipping: gcc not available");
    let temp = scratch(&["ld"]);
    let dir = temp.path();
    write(dir, "a.c", "int f12(int);\nint f4(int x) { return f12(x) + 1; }\n");
    write(
        dir,
        "b.c",
        "int f12(int);\nint f11(int x) { return f12(x) * 2; }\nint f9(int x) { return f11(x) + 3; }\n\
         int f12(int x) { return x + 5; }\n",
    );
    // Unoptimized, as a debug build is, so that every call stays a call.
    let compile = |files: &[&str]| checked(dir, "gcc", "0", &[&["-O0", "-ffunction-sections", "-c"], files].concat());
    write(dir, "entry.c", &ENTRY.replace("CALLS", "+ f9(2)"));
    compile(&["a.c", "b.c", "entry.c"]);
    let link = |out: &str, cache: &str, extra: &[&str]| {
        let objects = ["a.o", "b.o", "entry.o"];
        let options = ["--incremental", "--no-fork", "-static", "-e", "_start", "--gc-sections", "-o", out];
        checked(dir, "./ld", cache, &[&options[..], &objects, extra].concat())
    };
    let cache = dir.join("cache");
    let cache = cache.to_str().unwrap();
    link("out", cache, &[]);
    write(dir, "entry.c", &ENTRY.replace("CALLS", ""));
    compile(&["entry.c"]);
    let stats = link("out", cache, &["--stats"]);
    link("fresh", "0", &[]);
    let status = |image: &str| Command::new(dir.join(image)).current_dir(dir).status().unwrap();
    let fresh = status("fresh");
    assert_eq!(fresh.code(), Some(7), "fresh: {fresh:?}");
    let relinked = status("out");
    assert_eq!(relinked.code(), fresh.code(), "relinked image {relinked:?} after:\n{stats}");
}
