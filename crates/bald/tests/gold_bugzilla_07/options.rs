//! Threading options: `--threads`, `--thread-count` and
//! `--preread-archive-symbols`.

use super::*;

/// Gold PR 16446: Chromium's link with `--threads --thread-count=4
/// --preread-archive-symbols` and a `--start-group` of archives hit an
/// internal error in `find_runnable_or_wait`. The link must finish
/// promptly and the program run.
#[test]
#[ignore = "Bald shares gold PR 16446: the link fails (`--threads` takes the next argument `--thread-count=4` as its count)"]
fn pr_16446_threads_preread_archive_symbols_with_group() {
    let Some(f) = Fixture::native(&["gcc"]) else { return };
    f.cc("gcc", "a.c", "int b(int);\nint a(int x) { return x ? b(x - 1) : 0; }\n", &["-O1"]);
    f.cc("gcc", "b.c", "int a(int);\nint c(int);\nint b(int x) { return x ? a(x - 1) + c(x) : 1; }\n", &["-O1"]);
    f.cc("gcc", "c.c", "int a(int);\nint c(int x) { return x > 5 ? a(x - 5) : 2; }\n", &["-O1"]);
    f.cc("gcc", "main.c", "int a(int);\nint main(void) { return a(10); }\n", &["-O1"]);
    for name in ["a", "b", "c"] {
        f.archive(&format!("lib{name}.a"), &[&f.path(&format!("{name}.o"))]);
    }
    f.driver_link_ok(
        "gcc",
        &[
            "main.o",
            "-Wl,--threads,--thread-count=4,--preread-archive-symbols",
            "-Wl,--start-group",
            "liba.a",
            "libb.a",
            "libc.a",
            "-Wl,--end-group",
            "-o",
            "main",
        ],
    );
    assert!(f.exec("main").status.code().is_some());
}

/// Gold PR 17538: `g++ -Xlinker --threads` made gold crash at random
/// (double free, "file too short") on a trivial C++ program. With
/// `--threads` the link must succeed every time and the program run.
#[test]
#[ignore = "Bald shares gold PR 17538: `-Xlinker --threads` fails (`--threads` takes the next input file as its count)"]
fn pr_17538_threads_links_reliably() {
    let Some(f) = Fixture::native(&["g++"]) else { return };
    let src = "#include <cstdio>\n#include <vector>\nint main()\n{\n  std::vector<int> v = {1, 2};\n  \
               for (auto a : v)\n    printf(\"%d\\n\", a);\n  return 0;\n}\n";
    f.cc("g++", "test2.cpp", src, &["-std=c++11"]);
    for _ in 0..3 {
        f.driver_link_ok("g++", &["-Xlinker", "--threads", "test2.o", "-o", "test2"]);
        let run = f.exec("test2");
        assert_eq!(stdout(&run), "1\n2\n");
    }
}
