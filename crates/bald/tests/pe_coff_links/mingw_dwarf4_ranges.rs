//! DWARF 4 range lists of GNU-style links.

use bald_test_support_base::bald_as;
use bald_test_support_pe::pe::{P, run};
use std::process::Command;

/// A discarded function's range must not read as the zeros that end a list:
/// the functions listed after it would lose their lines. GNU ld writes ones.
#[test]
fn ranges_continue_past_a_discarded_function() {
    let Some(t) = P::requiring(&["llvm-dwarfdump"], "clang, llvm-readobj or llvm-dwarfdump missing") else {
        return;
    };
    let shared = "template<int N> __attribute__((noinline)) int f(int a) { return a * N + 1; }\n";
    for (target, linker, entry) in [
        ("x86_64-w64-windows-gnu", "x86_64-w64-mingw32-ld", "start"),
        ("i686-w64-windows-gnu", "i686-w64-mingw32-ld", "_start"),
    ] {
        let compile =
            |name: &str, body: &str| t.cc_flags(target, name, &format!("{shared}{body}"), &["-O1", "-gdwarf-4"]);
        let first = compile("first.cpp", "int other(int); extern \"C\" int start() { return f<3>(1) + other(2); }\n");
        let second = compile("second.cpp", "int other(int a) { return f<3>(a) + f<4>(a); }\n");
        let image = t.path("ranges.exe");
        run(Command::new(bald_as(t.dir.path(), linker))
            .args(["--no-fork", "-e", entry, "-o"])
            .arg(&image)
            .args([&first, &second]));
        let dump = run(Command::new("llvm-dwarfdump").arg("--debug-ranges").arg(&image));
        // Per list, the ranges before its end: the second object's has the
        // caller, the discarded copy and the function only it defines.
        let lists: Vec<Vec<&str>> = dump
            .split("<End of list>")
            .map(|list| {
                list.lines()
                    .filter_map(|line| line.split_once(' ').map(|(_, range)| range.trim()))
                    .filter(|range| range.split(' ').all(|word| u64::from_str_radix(word, 16).is_ok()))
                    .collect()
            })
            .collect();
        assert!(lists.iter().any(|list| list.len() == 3), "{target}: {dump}");
    }
}
