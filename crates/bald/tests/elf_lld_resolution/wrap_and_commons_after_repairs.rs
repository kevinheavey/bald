#![cfg(all(target_os = "linux", target_arch = "x86_64"))]
use bald_test_support_drivers::{CheckedCommand, ScratchDir, link_with_origin};
use std::path::Path;
use std::process::Command;

use crate::support::{compile, shared};
use bald_test_support_base::bald_as;
use bald_test_support_lld::{Flavor, reference_lld_path};

/// Link a PIE with clang through `linker` and run it: `Ok(stdout)` or
/// `Err(link diagnostics)`.
fn link_and_run(dir: &Path, linker: &Path, args: &[&str], out: &str) -> Result<String, String> {
    let ran = link_with_origin(dir, linker, &["-pie", "-L."], args, out)?.output().expect("run program");
    if !ran.status.success() {
        return Err(format!("program failed: {}", String::from_utf8_lossy(&ran.stderr)));
    }
    Ok(String::from_utf8_lossy(&ran.stdout).into_owned())
}

/// LLD 23 redirects the bitcode program's reference to `fn1` to `__wrap_fn1`
/// (`addWrappedSymbols`), and a shared definition satisfies it: `main.o
/// libmock.so --wrap=fn1` links and prints `3000`, full or thin LTO, also when
/// another shared library defines `fn1` itself.
///
/// The surviving-IR-reference check charges the unwrapped original name
/// although every reference was redirected to the shared `__wrap_fn1`.
#[test]
fn lld_lto_wrapped_reference_binds_to_a_wrapper_in_a_shared_library() {
    let Some(dir) = ScratchDir::with_tools(&["clang"]) else { return };
    shared(&dir, "mock", "int __wrap_fn1(void) { return 3000; }\n");
    let main = "#include <stdio.h>\nint fn1(void);\nint main(void) { printf(\"%d\\n\", fn1()); return 0; }\n";
    compile(&dir, "main", main, &["-flto"]);
    let args = ["-flto", "main.o", "-lmock", "-Wl,--wrap=fn1"];
    let reference = link_and_run(&dir, &reference_lld_path(Flavor::LdLld), &args, "ref.out");
    assert_eq!(reference.as_deref(), Ok("3000\n"), "reference LLD");
    let bald = link_and_run(&dir, &bald_as(&dir, "ld.lld"), &args, "bald.out");
    assert_eq!(bald.as_deref(), Ok("3000\n"), "bald must bind the wrapped call to the shared wrapper");
}

/// LLD 23 redirects every reference to `fn1` to `__wrap_fn1`, weak ones
/// included, and marks the wrapper used by a regular object so LTO keeps it.
/// For `main.o f.o --wrap=fn1` (`main.o`, bitcode, declares `fn1` weak, calls
/// `fn1 ? fn1() : -2` and defines `__wrap_fn1` returning 5; `f.o` defines
/// `fn1`) the program prints `5`, full or thin LTO; without `f.o` it prints `5`
/// too.
#[test]
fn lld_lto_weak_wrapped_reference_keeps_its_same_module_wrapper() {
    let Some(dir) = ScratchDir::with_tools(&["clang"]) else { return };
    let main = "#include <stdio.h>\nextern int fn1(void) __attribute__((weak));\n\
                int __wrap_fn1(void) { return 5; }\n\
                int main(void) { printf(\"%d\\n\", fn1 ? fn1() : -2); return 0; }\n";
    compile(&dir, "main", main, &["-flto"]);
    compile(&dir, "f", "int fn1(void) { return 7; }\n", &[]);
    let args = ["-flto", "main.o", "f.o", "-Wl,--wrap=fn1"];
    let reference = link_and_run(&dir, &reference_lld_path(Flavor::LdLld), &args, "ref.out");
    assert_eq!(reference.as_deref(), Ok("5\n"), "reference LLD");
    let bald = link_and_run(&dir, &bald_as(&dir, "ld.lld"), &args, "bald.out");
    assert_eq!(bald.as_deref(), Ok("5\n"), "bald must keep the wrapper the weak reference was redirected to");
}

/// In LLD 23 the program's weak reference binds to `libw.so`'s weak `fn1`, and
/// the `-u` root then makes the reference strong (`Symbol::resolve(Undefined)`
/// keeps the strongest reference binding on the `SharedSymbol`): the used,
/// non-weak shared symbol makes the library needed. `main.o --as-needed -lw -u
/// fn1` writes `NEEDED libw.so`, a strong `fn1` import, and prints `9 1`.
#[test]
fn lld_forced_root_over_a_weak_reference_keeps_an_as_needed_weak_definition_library() {
    let Some(dir) = ScratchDir::with_tools(&["clang", "readelf"]) else { return };
    shared(&dir, "w", "__attribute__((weak)) int fn1(void) { return 9; }\nint other(void) { return 1; }\n");
    let main = "#include <stdio.h>\nint fn1(void) __attribute__((weak));\n\
                extern int other(void) __attribute__((weak));\n\
                int main(void) { printf(\"%d %d\\n\", fn1 ? fn1() : -1, other ? other() : -1); return 0; }\n";
    compile(&dir, "main", main, &[]);
    let args = ["main.o", "-Wl,--as-needed", "-lw", "-Wl,-u,fn1"];
    let reference = link_and_run(&dir, &reference_lld_path(Flavor::LdLld), &args, "ref.out");
    assert_eq!(reference.as_deref(), Ok("9 1\n"), "reference LLD");
    let bald = link_and_run(&dir, &bald_as(&dir, "ld.lld"), &args, "bald.out");
    assert_eq!(bald.as_deref(), Ok("9 1\n"), "bald must keep libw.so for the forced strong reference");
}

/// `.dynsym` names (with version suffixes) of `path` that start with `prefix`.
fn dynamic_names(path: &Path, prefix: &str) -> Vec<String> {
    let out = Command::new("llvm-readelf").arg("--dyn-syms").arg(path).checked_output();
    String::from_utf8_lossy(&out.stdout)
        .lines()
        .filter_map(|line| line.split_whitespace().nth(7))
        .filter(|name| name.starts_with(prefix))
        .map(str::to_owned)
        .collect()
}

/// LLD 23 runs `excludeLibs` once before LTO and again after it; the second
/// pass only sees files from archives, so a symbol the LTO object now
/// defines keeps the version that `scanVersionScript` assigned in between.
/// For an excluded *bitcode* member a version-script `global:` match plus
/// any export request therefore exports the definition: `main.o liba.a
/// --exclude-libs=ALL -E --version-script=v.map` exports `g2` with
/// `v.map` = `{ global: *; };`. That is LLD #91460: a native member stays
/// unexported, and so does a bitcode one in Bald.
#[test]
fn lld_lto_excluded_member_stays_unexported_despite_an_anonymous_version_script_and_export_dynamic() {
    let Some(dir) = ScratchDir::with_tools(&["clang", "llvm-ar", "llvm-readelf"]) else { return };
    compile(&dir, "a", "int g2(void) { return 2; }\n", &["-flto"]);
    compile(&dir, "main", "int g2(void);\nint main(void) { return g2() - 2; }\n", &[]);
    Command::new("llvm-ar").current_dir(&dir).args(["rcs", "liba.a", "a.o"]).checked_output();
    std::fs::write(dir.join("v.map"), "{ global: *; };\n").unwrap();
    let args = ["-flto", "main.o", "liba.a", "-Wl,--exclude-libs=ALL", "-Wl,-E", "-Wl,--version-script=v.map"];
    let reference = link_and_run(&dir, &reference_lld_path(Flavor::LdLld), &args, "ref.out");
    assert_eq!(reference.as_deref(), Ok(""), "reference LLD");
    assert_eq!(dynamic_names(&dir.join("ref.out"), "g2"), ["g2"], "LLD 23 exports the LTO-defined g2");
    let bald = link_and_run(&dir, &bald_as(&dir, "ld.lld"), &args, "bald.out");
    assert_eq!(bald.as_deref(), Ok(""), "bald link");
    assert_eq!(dynamic_names(&dir.join("bald.out"), "g2"), Vec::<String>::new(), "--exclude-libs hides g2");
}

/// Links with 8,192 archive members load them on another path, which forgot
/// the symbols `--exclude-libs` hid in the bitcode members.
#[test]
fn lto_excluded_member_of_a_large_archive_stays_unexported() {
    let Some(dir) = ScratchDir::with_tools(&["clang", "llvm-ar", "llvm-readelf"]) else { return };
    compile(&dir, "a", "int g2(void) { return 2; }\n", &["-flto"]);
    compile(&dir, "unused", "int unused(void) { return 3; }\n", &[]);
    compile(&dir, "main", "int g2(void);\nint main(void) { return g2() - 2; }\n", &[]);
    std::fs::write(dir.join("members"), "unused.o\n".repeat(8_192)).unwrap();
    Command::new("llvm-ar").current_dir(&dir).args(["qcs", "liba.a", "a.o", "@members"]).checked_output();
    let args = ["-flto", "main.o", "liba.a", "-Wl,--exclude-libs=ALL", "-Wl,-E"];
    for (linker, out) in [(reference_lld_path(Flavor::LdLld), "ref.out"), (bald_as(&dir, "ld.lld"), "bald.out")] {
        assert_eq!(link_and_run(&dir, &linker, &args, out).as_deref(), Ok(""), "{out}");
        assert_eq!(dynamic_names(&dir.join(out), "g2"), Vec::<String>::new(), "--exclude-libs hides g2 in {out}");
    }
}
