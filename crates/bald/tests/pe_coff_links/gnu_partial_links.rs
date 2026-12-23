//! GNU `ld -r` output as an input of GNU-style links.

use bald_test_support_base::bald_as;
use bald_test_support_drivers::write_fixture;
use bald_test_support_pe::pe::{P, assert_runs_42, mingw_tool, readobj, run};
use std::process::Command;

/// Partial links of GCC's C++ keep the section symbols of the COMDAT copies
/// they drop, in no section, and merge the DWARF frames of COMDAT functions
/// into one `.debug_frame` that still says it is a COMDAT.
#[test]
fn partial_links_of_cxx_objects_with_debug_information() {
    let tools = ["x86_64-w64-mingw32-g++", "x86_64-w64-mingw32-ld", "i686-w64-mingw32-g++", "i686-w64-mingw32-ld"];
    let Some(t) = P::requiring(&tools, "the MinGW GCCs are missing") else {
        return;
    };
    let shared = "template<int N> __attribute__((noinline)) int f(int a) { return a * N + 1; }\n";
    write_fixture(
        t.path("first.cpp"),
        format!("{shared}int other(int); extern \"C\" int start() {{ return f<3>(1) + other(5); }}\n"),
    );
    write_fixture(t.path("second.cpp"), format!("{shared}int other(int a) {{ return f<3>(a) + f<4>(a) + 1; }}\n"));
    for (arch, entry) in [("x86_64", "start"), ("i686", "_start")] {
        run(Command::new(format!("{arch}-w64-mingw32-g++")).current_dir(t.dir.path()).args([
            "-c",
            "-g",
            "-O1",
            "first.cpp",
            "second.cpp",
        ]));
        let gnu = mingw_tool(arch, "ld");
        run(Command::new(&gnu).current_dir(t.dir.path()).args(["-r", "-o", "both.o", "first.o", "second.o"]));
        // The dropped copy's section symbol, in no section.
        let symbols = readobj(&["--symbols"], &t.path("both.o"));
        assert!(
            symbols.split("Symbol {").any(|symbol| {
                symbol.contains("Name: .text$_Z1fILi3EEii")
                    && symbol.contains("IMAGE_SYM_UNDEFINED")
                    && symbol.contains("StorageClass: Static")
            }),
            "{arch}: {symbols}"
        );
        for options in [&[][..], &["--gc-sections"], &["-S"]] {
            let image = t.path("whole.exe");
            run(Command::new(bald_as(t.dir.path(), &format!("{arch}-w64-mingw32-ld")))
                .current_dir(t.dir.path())
                .args(["--no-fork", "-e", entry, "both.o", "-o"])
                .arg(&image)
                .args(options));
            assert_runs_42(&image);
        }
    }
}
