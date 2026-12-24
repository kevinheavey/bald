//! Edits of programs that a compiler driver links with Bald's own defaults and none of Bald's options, as
//! `README.md` sets it up: the third link of each has to be a patch, or to keep the output.
#![cfg(all(target_os = "linux", target_arch = "x86_64"))]

use bald_test_support_base::elf_core::{TestDir, output_ok};
use bald_test_support_base::tool_runs;
use bald_test_support_elf::elf_harness::driver;
use std::process::Command;

const MAIN: &str = "#include <stdio.h>\nint edited(int); int other(int);\n\
    int main(void) { printf(\"%d\\n\", edited(3) + other(4)); return 0; }\n";

/// A function that grows with `size`, among others that stay.
fn edited(size: usize) -> String {
    format!(
        "static int calls;\nint edited(int x) {{ {} return x; }}\nint kept(int x) {{ return x + calls; }}\n",
        "x = x * 7 + (x >> 3) + calls++;\n".repeat(size)
    )
}

/// Link `inputs` with `compiler` and no option of Bald's but `--stats`, which changes no output.
fn link(t: &TestDir, compiler: &str, output: &str, args: &[&str]) -> String {
    let mut command = driver(t, compiler);
    for variable in ["BALD_INTERNAL_REPLACE_SPACING", "BALD_INTERNAL_TEST_DEFAULT_INCREMENTAL", "BALD_INCREMENTAL"] {
        command.env_remove(variable);
    }
    command.env_remove("BALD_CACHE").current_dir(t.dir.path()).args(["-Wl,--no-fork,--stats", "-o", output]).args(args);
    if output == "fresh" {
        command.env("BALD_CACHE", "0");
    }
    String::from_utf8(output_ok(&mut command, "link").stderr).unwrap()
}

fn runs_alike(t: &TestDir, log: &str) {
    let run = |name: &str| output_ok(Command::new(t.path(name)).current_dir(t.dir.path()), name).stdout;
    assert_eq!(run("app"), run("fresh"), "{log}");
}

/// Build a program with `flags`, edit it three times, and expect patches from the second edit on.
fn patches(compiler: &str, flags: &[&str]) -> Option<TestDir> {
    if !tool_runs(compiler) {
        return None;
    }
    let t = TestDir::new();
    let compile = |name: &str, source: &str| {
        let source = t.write(name, source);
        let mut command = Command::new(compiler);
        command.current_dir(t.dir.path()).arg("-c").args(flags).arg(source);
        output_ok(&mut command, "compile");
    };
    compile("main.c", MAIN);
    compile("other.c", "int other(int x) { return x - 1; }\n");
    let args = [flags, &["main.o", "edited.o", "other.o"]].concat();
    for (round, size) in [1, 3, 9, 20, 2].into_iter().enumerate() {
        compile("edited.c", &edited(size));
        let log = link(&t, compiler, "app", &args);
        link(&t, compiler, "fresh", &args);
        runs_alike(&t, &log);
        if round >= 2 {
            assert!(log.contains("bald: replace-link") || log.contains("bald: patch-link"), "{size}: {log}");
        }
    }
    Some(t)
}

#[test]
fn debug_builds_are_patched() {
    for compiler in ["cc", "clang"] {
        patches(compiler, &["-g"]);
    }
}

/// The units of an edited object that name a `.dwo` file are emptied, and name none afterwards.
#[test]
fn builds_with_split_dwarf_are_patched() {
    for (compiler, version) in
        [("cc", "-gdwarf-5"), ("clang", "-gdwarf-5"), ("cc", "-gdwarf-4"), ("clang", "-gdwarf-4")]
    {
        let Some(t) = patches(compiler, &["-g", version, "-gsplit-dwarf"]) else { continue };
        if !tool_runs("llvm-dwarfdump") {
            continue;
        }
        let dump = |name: &str, option: &str| {
            let mut command = Command::new("llvm-dwarfdump");
            command.current_dir(t.dir.path()).args([option, name]);
            String::from_utf8(output_ok(&mut command, "llvm-dwarfdump").stdout).unwrap()
        };
        let files = |name: &str| {
            let units = dump(name, "--debug-info");
            let mut files: Vec<_> =
                units.lines().filter(|line| line.contains("dwo_name")).map(|line| line.trim().to_owned()).collect();
            files.sort();
            files
        };
        assert_eq!(files("app"), files("fresh"), "{compiler} {version}");
        assert_eq!(files("app").len(), 3, "{compiler} {version}");
        dump("app", "--verify");
    }
}

/// A shared library's own debug information is no part of its interface, compressed or not.
#[test]
fn an_edit_of_a_library_with_compressed_debug_information_keeps_the_program() {
    for compiler in ["cc", "clang"] {
        if !tool_runs(compiler) {
            continue;
        }
        let t = TestDir::new();
        let compile = |name: &str, source: &str| {
            let source = t.write(name, source);
            let mut command = Command::new(compiler);
            command.current_dir(t.dir.path()).args(["-c", "-g", "-gz", "-fPIC"]).arg(source);
            output_ok(&mut command, "compile");
        };
        compile("main.c", MAIN);
        compile("other.c", "int other(int x) { return x - 1; }\n");
        for (round, size) in [1, 3, 9].into_iter().enumerate() {
            compile("edited.c", &edited(size));
            link(&t, compiler, "libedited.so", &["-g", "-gz", "-shared", "edited.o"]);
            let args = ["-g", "-gz", "main.o", "other.o", "-L.", "-ledited", "-Wl,-rpath,$ORIGIN"];
            let log = link(&t, compiler, "app", &args);
            link(&t, compiler, "fresh", &args);
            runs_alike(&t, &log);
            assert_eq!(log.contains("bald: null-link"), round == 2, "{size}: {log}");
        }
    }
}
