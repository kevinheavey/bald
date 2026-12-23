#![cfg(target_os = "linux")]
use crate::support::{checked, scratch, write};
use bald_test_support_base::elf_tools::available;
use std::process::Command;

/// `b.c`'s weak variables lose to `a.c`'s but keep their places. A debugger
/// stopped in `b.c` must read the variables the program uses, after a patch
/// lays `b.o` out again as after a full link: also the one `b.c` never uses.
#[test]
fn replace_describes_the_variable_that_overrides_a_weak_one() {
    bald_test_support_host_tools::skip_unless!(
        available("gcc") && available("llvm-dwarfdump"),
        "skipping: gcc or LLVM tools not available"
    );
    let temp = scratch(&["ld"]);
    let dir = temp.path();
    let compile = |file: &str, source: &str| {
        write(dir, file, source);
        checked(dir, "gcc", "0", &["-O1", "-g", "-fno-pic", "-c", file]);
    };
    let weak = "__attribute__((weak)) int used = 1, idle = 2;\n\
                __attribute__((weak)) _Thread_local int thread = 3;\n\
                int f(int x) { used += x; thread += x; return EDIT; }\n";
    compile(
        "a.c",
        "int used = 4, idle = 5; _Thread_local int thread = 6;\nint g(int x) { return used += thread + x; }\n",
    );
    compile("b.c", &weak.replace("EDIT", "x"));
    compile("m.c", "int f(int), g(int); int _start(void) { return f(1) + g(2); }\n");
    let cache = dir.join("cache");
    let link = |out: &str, cache: &str| {
        // (No table to patch: the loader would protect `thread`'s first value.)
        let options = ["--incremental", "--no-fork", "--stats", "-static", "-z", "norelro", "-o", out];
        checked(dir, "./ld", cache, &[&options[..], &["a.o", "b.o", "m.o"]].concat())
    };
    link("out", cache.to_str().unwrap());
    compile("b.c", &weak.replace("EDIT", "x * 7 + used * thread"));
    let stats = link("out", cache.to_str().unwrap());
    assert!(stats.contains("replace-link"), "{stats}");
    link("fresh", "0");
    // Each unit's location of the variable `name`.
    let locations = |image: &str, name: &str| -> Vec<String> {
        let dump = Command::new("llvm-dwarfdump").args([&format!("--name={name}"), image]).current_dir(dir).output();
        let dump = String::from_utf8(dump.unwrap().stdout).unwrap();
        dump.lines().filter(|line| line.contains("DW_AT_location")).map(|line| line.trim().to_owned()).collect()
    };
    for name in ["used", "idle", "thread"] {
        for image in ["out", "fresh"] {
            let found = locations(image, name);
            assert_eq!(found.len(), 2, "{name} in {image}: {found:?}");
            assert_eq!(found[0], found[1], "{name} in {image} after:\n{stats}");
        }
    }
}
