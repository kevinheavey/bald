#![cfg(all(target_os = "linux", target_arch = "x86_64"))]
use super::project_matrix::{Case, GNU_LD, Probe};
use bald_test_support_base::bald_bfd_executable;
use bald_test_support_drivers::uncached_in;
use bald_test_support_host_tools::{skip_unless, works};
use std::path::{Path, PathBuf};
use std::process::Command;

/// Rule (GNU ld 2.44 with LLVMgold): once the plugin has added its objects
/// at the position of the first claimed file, GNU ld reloads the inputs
/// after that file, so `--as-needed` libraries there are judged again
/// against the generated objects. `clang -flto=thin main.o -Wl,--as-needed
/// -lS -lA` with IR `main.o` calling `api`, `libS.so` defining `hook` (and a
/// constructor printing `libS loaded`), and `libA.a` = IR `caller.o`
/// (`api` calls `hook`) and IR `hooks.o` (a weak `hook`). ThinLTO keeps
/// `hooks.o`'s weak `hook` global and `caller.o`'s object refers to it
/// undefined, so on the reload `libS.so` defines a name a regular object
/// references and the program's weak definition must be exported: GNU ld
/// records `libS.so` in `DT_NEEDED`, exports `hook` (WEAK), and the program
/// prints `libS loaded` then `api 4`. With full `-flto` (one generated
/// object, `hook` internalized), a strong `hook`, a native `main.o` (the
/// first claimed file is then after `libS.so`) or `-lS` after `-lA`, GNU ld
/// leaves `libS.so` out and bald agrees; LLD 23 leaves it out as well.
#[test]
fn gnu_thinlto_reload_needs_an_as_needed_library_defining_a_weak_ir_default() {
    skip_unless!(
        works("clang", &["--version"]) && works("llvm-ar", &["--version"]),
        "skipping: clang or llvm-ar unavailable"
    );
    let case = Case::stage(Path::new(GNU_LD));
    case.dir.write(
        "s.c",
        "#include <stdio.h>\n\
         __attribute__((constructor)) static void s_init(void) { puts(\"libS loaded\"); }\n\
         int hook(int v) { return v + 100; }\n",
    );
    case.dir.write("caller.c", "int hook(int);\nint api(int v) { return hook(v) * 2; }\n");
    case.dir.write("hooks.c", "__attribute__((weak)) int hook(int v) { return v + 1; }\n");
    case.dir.write(
        "main.c",
        "#include <stdio.h>\nint api(int);\nint main(void) { printf(\"api %d\\n\", api(1)); return 0; }\n",
    );
    skip_unless!(
        case.run("clang", &["-O2", "-fPIC", "-shared", "s.c", "-o", "libS.so"])
            && case.run("clang", &["-O2", "-flto=thin", "-c", "main.c", "caller.c", "hooks.c"])
            && case.run("llvm-ar", &["rcs", "libA.a", "caller.o", "hooks.o"])
    );
    // Skip when clang's GNU-ld driver cannot load LLVMgold here.
    case.dir.write("probe.c", "int main(void) { return 0; }\n");
    skip_unless!(case.run("clang", &["-fuse-ld=bfd", "-flto=thin", "probe.c", "-o", "probe"]));
    let args = ["-O2", "-flto=thin", "main.o", "-Wl,--as-needed", "-lS", "-lA"];
    let expected = "libS loaded\napi 4\nneeded: libS.so libc.so.6\n";
    let bald = case.reference_then_bald(Probe::ThinLto, "app", &args, expected);
    assert_eq!(bald, expected, "the post-plugin reload needs libS.so for the generated objects' `hook`");
}

/// `gcc -B<linker>/ <args>` in `dir`, then runs the program: its output, or
/// `link failed: <diagnostics>`.
fn gcc_link_and_run(dir: &Path, linker: &str, out: &str, args: &[&str]) -> String {
    let link = uncached_in("gcc", dir)
        .arg(format!("-B{}/{linker}/", dir.display()))
        .args(args)
        .arg("-o")
        .arg(out)
        .output()
        .unwrap();
    if !link.status.success() {
        return format!("link failed: {}", String::from_utf8_lossy(&link.stderr));
    }
    let run = Command::new(dir.join(out)).current_dir(dir).output().unwrap();
    String::from_utf8_lossy(&run.stdout).into_owned()
}

/// Rule (GNU ld 2.44): an archive is searched only at its position, so
/// `gcc -ffunction-sections main.o -lA -lB -Wl,--gc-sections` with
/// `main.o` calling `g`, `libB.a(b.o)` defining `g` and an unused `h` that
/// calls `f`, and `libA.a(a.o)` defining `f` with a constructor printing
/// `ctor a`: `a.o` is never loaded, `f` stays undefined, and since `h`'s
/// section is garbage-collected no relocation reports it; the program
/// prints `g 4` only. (Without `--gc-sections` GNU ld reports `f`
/// undefined.)
#[test]
fn gnu_backward_archive_reference_only_from_garbage_collected_code_extracts_nothing() {
    skip_unless!(works("gcc", &["--version"]) && works("ar", &["--version"]), "skipping: gcc or ar unavailable");
    let tmp = tempfile::tempdir().expect("temp dir");
    let dir = tmp.path();
    for (name, linker) in [("bald", bald_bfd_executable()), ("gnu", PathBuf::from(GNU_LD))] {
        std::fs::create_dir(dir.join(name)).unwrap();
        bald_test_support_lld::stage_elf_linker(&linker, dir.join(name).join("ld")).unwrap();
    }
    let sources = [
        (
            "a.c",
            "#include <stdio.h>\nint f(int x) { return x + 1; }\n\
             __attribute__((constructor)) static void ca(void) { puts(\"ctor a\"); }\n",
        ),
        ("b.c", "int f(int);\nint g(int x) { return x * 2; }\nint h(int x) { return f(x) * 3; }\n"),
        ("main.c", "#include <stdio.h>\nint g(int);\nint main(void) { printf(\"g %d\\n\", g(2)); return 0; }\n"),
    ];
    for (name, text) in sources {
        std::fs::write(dir.join(name), text).unwrap();
    }
    let steps: [&[&str]; 3] = [
        &["gcc", "-O2", "-ffunction-sections", "-c", "a.c", "b.c", "main.c"],
        &["ar", "rcs", "libA.a", "a.o"],
        &["ar", "rcs", "libB.a", "b.o"],
    ];
    for step in steps {
        let out = Command::new(step[0]).args(&step[1..]).current_dir(dir).output().unwrap();
        assert!(out.status.success(), "{step:?}: {}", String::from_utf8_lossy(&out.stderr));
    }
    let args = ["main.o", "-L.", "-lA", "-lB", "-Wl,--gc-sections"];
    let expected = "g 4\n";
    if Path::new(GNU_LD).is_file() {
        let reference = gcc_link_and_run(dir, "gnu", "app.gnu", &args);
        assert_eq!(reference, expected, "GNU ld 2.44 reference changed");
    }
    let bald = gcc_link_and_run(dir, "bald", "app.bald", &args);
    assert_eq!(bald, expected, "libA.a was searched before anything referenced f, and h is garbage");
}
