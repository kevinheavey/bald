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
    for variable in ["BALD_INTERNAL_TEST_DEFAULT_INCREMENTAL", "BALD_INCREMENTAL"] {
        command.env_remove(variable);
    }
    // A patch that a busy machine held up is no reason to link the next edit in full here.
    command.env("BALD_INTERNAL_REPLACE_SPACING", "0");
    command.env_remove("BALD_CACHE").current_dir(t.dir.path()).args(["-Wl,--no-fork,--stats", "-o", output]).args(args);
    if output == "fresh" {
        command.env("BALD_CACHE", "0");
    }
    String::from_utf8(output_ok(&mut command, "link").stderr).unwrap()
}

fn runs_alike(t: &TestDir, log: &str) {
    // ThreadSanitizer refuses some of the addresses that Linux gives a program at random.
    let fixed = std::fs::read(t.path("fresh")).unwrap().windows(11).any(|name| name == b"__tsan_init");
    let run = |name: &str| {
        let mut command = Command::new(if fixed { "setarch".into() } else { t.path(name) });
        if fixed {
            command.arg("-R").arg(t.path(name));
        }
        output_ok(command.current_dir(t.dir.path()), name).stdout
    };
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

/// GCC tells the linker of its `-O`. With debug information such a build is edited too (CMake's RelWithDebInfo).
#[test]
fn optimized_gcc_builds_with_debug_information_are_patched() {
    for level in ["-O2", "-Os", "-O3", "-Ofast"] {
        patches("gcc", &["-g", level]);
    }
}

/// What a GCC driver's optimized link of an output writes first, and what it writes from then on.
#[test]
fn optimized_gcc_links_leave_room_only_where_a_relink_uses_it() {
    if !tool_runs("gcc") {
        eprintln!("skipping: no GCC");
        return;
    }
    let t = TestDir::new();
    let compile = |name: &str, flags: &[&str]| {
        let source = t.write("one.c", "int main(void) { return 0; }\n");
        let mut command = Command::new("gcc");
        output_ok(command.current_dir(t.dir.path()).args(["-O2", "-c", "-o", name]).args(flags).arg(source), "compile");
    };
    compile("debug.o", &["-g"]);
    compile("plain.o", &[]);
    let read = |name: &str| std::fs::read(t.path(name)).unwrap();
    // The first link, and one without a cache, are what `--no-incremental` writes.
    link(&t, "gcc", "small", &["-O2", "-g", "debug.o", "-Wl,--no-incremental"]);
    link(&t, "gcc", "fresh", &["-O2", "-g", "debug.o"]);
    link(&t, "gcc", "app", &["-O2", "-g", "debug.o"]);
    assert!(read("app") == read("small") && read("fresh") == read("small"));
    // Nor does a static one get the table of unwind records that a patch needs, which GCC does not ask for.
    link(&t, "gcc", "static-small", &["-O2", "-g", "-static", "debug.o", "-Wl,--no-incremental"]);
    link(&t, "gcc", "static", &["-O2", "-g", "-static", "debug.o"]);
    assert!(read("static") == read("static-small"));
    let relinked = |name: &str, args: &[&str]| {
        let small = format!("{name}-small");
        link(&t, "gcc", &small, &[args, &["-Wl,--no-incremental"]].concat());
        for _ in 0..2 {
            link(&t, "gcc", name, args);
        }
        read(name).len() > read(&small).len()
    };
    assert!(relinked("debug", &["-O2", "-g", "debug.o"]));
    // The objects decide, not a `-g` that only the link has.
    assert!(relinked("objects", &["-O2", "debug.o"]));
    assert!(!relinked("none", &["-O2", "-g", "plain.o"]));
    assert!(!relinked("stripped", &["-O2", "-g", "-s", "debug.o"]));
    assert!(!relinked("linker", &["-O2", "-g", "-Wl,-O1", "debug.o"]));
    // Neither `-flto` given to the link nor code for it in an object, which GCC compiles all the same.
    compile("fat.o", &["-g", "-flto", "-ffat-lto-objects"]);
    assert!(!relinked("lto", &["-O2", "-g", "-flto", "-fno-use-linker-plugin", "debug.o"]));
    // The code may be in archives alone.
    let source = t.write("two.c", "int two(void) { return 2; }\n");
    let mut gcc = Command::new("gcc");
    output_ok(gcc.current_dir(t.dir.path()).args(["-O2", "-g", "-flto", "-c"]).arg(source), "compile");
    output_ok(Command::new("gcc-ar").current_dir(t.dir.path()).args(["rcs", "libtwo.a", "two.o"]), "archive");
    assert!(!relinked("archived", &["-O2", "-g", "debug.o", "-Wl,-u,two", "libtwo.a"]));
    assert!(!relinked("searched", &["-O2", "-g", "debug.o", "-Wl,-u,two", "-L.", "-ltwo"]));
    // `collect2` runs the linker twice here, so even the first build is the output's second link.
    assert!(!relinked("fat", &["-O2", "-g", "-fno-use-linker-plugin", "fat.o"]));
}

/// The file's length, and what it takes on the disk.
fn sizes(t: &TestDir, name: &str) -> (u64, u64) {
    use std::os::unix::fs::MetadataExt as _;
    let data = std::fs::metadata(t.path(name)).unwrap();
    (data.len(), data.blocks() * 512)
}

/// These builds give every object an initializer with a priority.
#[test]
fn builds_with_sanitizers_or_coverage_are_patched() {
    let shared: &[&[&str]] = &[&["-fsanitize=thread"], &["--coverage"], &["-fsanitize=undefined"]];
    for (compiler, more) in [("gcc", &["-fsanitize=address"][..]), ("clang", &["-fsanitize=memory"])] {
        for flags in shared.iter().copied().chain([more]) {
            // A sanitizer's runtime library need not be there, nor run here.
            let t = TestDir::new();
            let probe = t.write("probe.c", "int main(void) { return 0; }\n");
            let built = tool_runs(compiler)
                && Command::new(compiler).args(flags).arg(probe).arg("-o").arg(t.path("probe")).output().is_ok_and(
                    |output| {
                        output.status.success()
                            && Command::new(t.path("probe"))
                                .current_dir(t.dir.path())
                                .output()
                                .is_ok_and(|run| run.status.success())
                    },
                );
            if built {
                patches(compiler, &[&["-g", "-O1"], flags].concat());
            } else {
                eprintln!("skipping: {compiler} {flags:?}");
            }
        }
    }
}

/// Clang's AddressSanitizer and source-based coverage give each object a definition that no patch places again.
#[test]
fn builds_that_no_patch_can_place_again_leave_no_room() {
    if !tool_runs("clang") {
        eprintln!("skipping: no clang");
        return;
    }
    let source = "#include <stdio.h>\nint data[4]; int main(void) { printf(\"%d\\n\", data[1]); return 0; }\n";
    for flags in [
        &["-g"][..],
        &["-g", "-fcommon"],
        &["-g", "-fprofile-instr-generate", "-fcoverage-mapping"],
        &["-g", "-fsanitize=address"],
    ] {
        let t = TestDir::new();
        let source = t.write("main.c", source);
        output_ok(Command::new("clang").current_dir(t.dir.path()).arg("-c").args(flags).arg(source), "compile");
        // The runtime library may not be there. What the linker writes does not depend on it.
        let args: Vec<_> = flags.iter().copied().filter(|flag| !flag.starts_with("-fsan")).chain(["main.o"]).collect();
        let args = [&args[..], &["-Wl,--unresolved-symbols=ignore-all"]].concat();
        for _ in 0..2 {
            link(&t, "clang", "app", &args);
        }
        link(&t, "clang", "small", &[&args[..], &["-Wl,--no-incremental"]].concat());
        let (app, small) = (sizes(&t, "app").0, sizes(&t, "small").0);
        assert_eq!(app > small, flags.len() == 1, "{flags:?}: {app} {small}");
    }
}

/// A small program gets little room, and many edits are patched in it.
#[test]
fn the_room_for_patches_is_in_proportion_to_a_small_program() {
    if !tool_runs("clang") {
        eprintln!("skipping: no clang");
        return;
    }
    let t = TestDir::new();
    let compile = |name: &str, source: &str| {
        let source = t.write(name, source);
        output_ok(Command::new("clang").current_dir(t.dir.path()).args(["-c", "-g"]).arg(source), "compile");
    };
    compile("main.c", MAIN);
    compile("other.c", "int other(int x) { return x - 1; }\n");
    let args = ["-g", "main.o", "edited.o", "other.o"];
    for round in 0..16 {
        compile("edited.c", &edited(1 + round * 5 % 23));
        let log = link(&t, "clang", "app", &args);
        link(&t, "clang", "fresh", &args);
        runs_alike(&t, &log);
        let (length, stored) = sizes(&t, "app");
        // It used to be a megabyte with the room, and five after a patch.
        let (most, on_disk) = if round < 2 { (200 << 10, 200 << 10) } else { (1536 << 10, 512 << 10) };
        assert!(length <= most && stored <= on_disk, "{round}: {length} {stored}");
        if round >= 2 {
            assert!(log.contains("bald: replace-link") || log.contains("bald: patch-link"), "{round}: {log}");
        }
    }
}
