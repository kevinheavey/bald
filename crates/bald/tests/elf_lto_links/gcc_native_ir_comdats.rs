#![cfg(target_os = "linux")]
use crate::support::{cc, paired_linkers, run_ok as ok};
use bald_test_support_base::bald_as;
use bald_test_support_drivers::{CheckedCommand, command_in, uncached_in};
use bald_test_support_host_tools::skip_unless;
use std::path::{Path, PathBuf};
use std::process::Command;

fn gnu_ld() -> PathBuf {
    // The oracle is pinned to GNU 2.44, but its installation prefix is not.
    // Honor the same reference override as the other GNU integration tests.
    let configured = std::env::var_os("BALD_REFERENCE_GNU_LD").map(PathBuf::from);
    let fallback = PathBuf::from("/opt/bald-test/binutils-2.44/bin/ld");
    configured
        .into_iter()
        .chain([fallback.clone(), PathBuf::from("/usr/bin/ld")])
        .find(|program| {
            Command::new(program).arg("--version").output().is_ok_and(|output| {
                output.status.success()
                    && String::from_utf8_lossy(&output.stdout).lines().next().is_some_and(|line| {
                        line.starts_with("GNU ld ") && line.split_whitespace().last() == Some("2.44")
                    })
            })
        })
        .unwrap_or(fallback)
}

/// GNU ld reads the `--as-needed` library while the IR's reference to its
/// default-version definition `use@@V1` is pending, so the library's own
/// undefined reference to `idn` is visible to the plugin: GNU ld 2.44 answers
/// `PREVAILING_DEF_IRONLY_EXP idn` for the IR `main.o`, GCC keeps and exports
/// `idn`, the library becomes needed after LTO and the program prints `idn
/// lib`. That rule decides DT_NEEDED, but the library's references still take
/// part in the plugin's resolution.
#[test]
fn gnu_deferred_versioned_as_needed_library_reference_exports_the_ir_definition() {
    skip_unless!(gnu_ld().is_file(), "skipping: GNU ld 2.44 missing");
    let dir = paired_linkers(&gnu_ld());
    skip_unless!(
        cc(&dir, "l", &["-fPIC"], "extern void idn(const char *);\nvoid use(void) { idn(\"lib\"); }\n")
            && cc(
                &dir,
                "main",
                &["-flto"],
                "#include <stdio.h>\nvoid use(void);\n\
             void idn(const char *s) { printf(\"idn %s\\n\", s); }\n\
             int main(void) { use(); return 0; }\n",
            ),
        "skipping: gcc -flto unavailable"
    );
    std::fs::write(dir.join("v.map"), "V1 { global: use; local: *; };\n").unwrap();
    // The library comes from GNU ld for both final links.
    ok(
        command_in("gcc", &dir).arg(format!("-B{}", dir.join("ref").display())).args([
            "-shared",
            "l.o",
            "-Wl,--version-script=v.map",
            "-Wl,-soname,libl.so",
            "-o",
            "libl.so",
        ]),
        "shared library",
    );
    let mut outputs = Vec::new();
    for linker in ["ref", "bald"] {
        uncached_in("gcc", &dir)
            .arg(format!("-B{}", dir.join(linker).display()))
            .args(["-O1", "-flto", "main.o", "-Wl,--as-needed", "libl.so", "-Wl,-rpath,$ORIGIN"])
            .args(["-o", &format!("{linker}.out")])
            .checked_output();
        let run = ok(&mut Command::new(dir.join(format!("{linker}.out"))), "program");
        outputs.push(String::from_utf8_lossy(&run.stdout).into_owned());
    }
    assert_eq!(outputs[0], "idn lib\n", "GNU ld 2.44 reference output");
    assert_eq!(outputs[1], outputs[0], "bald output");
}

/// For an IR definition whose name an `--as-needed` shared library also
/// defines, GNU ld 2.44 answers `PREVAILING_DEF_IRONLY_EXP`, so GCC may
/// localize an omittable COMDAT copy and the library keeps calling its own:
/// with `libL.so` (`L_1 { global: *; };`) defining the inline `which()` and
/// `g()` returning `which()`, and IR `m.o` defining its own `which()` and
/// printing `which()` and `g()`, GNU ld 2.44 prints `prog lib` and exports no
/// `which`.
#[test]
fn gnu_ir_comdat_also_defined_by_an_as_needed_library_is_not_forced_global() {
    skip_unless!(gnu_ld().is_file(), "skipping: GNU ld 2.44 missing");
    let dir = paired_linkers(&gnu_ld());
    let header = "inline __attribute__((noinline)) const char *which() { return SIDE; }\n";
    std::fs::write(dir.join("h.hpp"), header).unwrap();
    std::fs::write(dir.join("l.cpp"), "#include \"h.hpp\"\nconst char *g() { return which(); }\n").unwrap();
    std::fs::write(
        dir.join("m.cpp"),
        "#include <cstdio>\n#include \"h.hpp\"\nconst char *g();\n\
         int main() { printf(\"%s %s\\n\", which(), g()); }\n",
    )
    .unwrap();
    std::fs::write(dir.join("l.map"), "L_1 { global: *; };\n").unwrap();
    let compiled = [("l.cpp", ["-fPIC", "-DSIDE=\"lib\""]), ("m.cpp", ["-flto", "-DSIDE=\"prog\""])].iter().all(
        |(source, flags)| {
            command_in("g++", &dir)
                .args(["-O1", "-c", source])
                .args(flags)
                .status()
                .is_ok_and(|status| status.success())
        },
    );
    skip_unless!(compiled, "skipping: g++ -flto unavailable");
    ok(
        command_in("g++", &dir).arg(format!("-B{}", dir.join("ref").display())).args([
            "-shared",
            "l.o",
            "-Wl,--version-script=l.map",
            "-Wl,-soname,libL.so",
            "-o",
            "libL.so",
        ]),
        "shared library",
    );
    let mut results = Vec::new();
    for linker in ["ref", "bald"] {
        let out = format!("{linker}.out");
        ok(
            command_in("g++", &dir).arg(format!("-B{}", dir.join(linker).display())).args([
                "-O1",
                "-flto",
                "m.o",
                "-L.",
                "-Wl,--as-needed",
                "-lL",
                "-Wl,-rpath,$ORIGIN",
                "-o",
                &out,
            ]),
            &format!("{linker} link"),
        );
        let run = ok(&mut Command::new(dir.join(&out)), "program");
        let nm = ok(Command::new("nm").args(["-D", "--defined-only", &out]).current_dir(&dir), "nm -D");
        let exported = String::from_utf8_lossy(&nm.stdout).lines().any(|line| line.ends_with(" _Z5whichv"));
        results.push((String::from_utf8_lossy(&run.stdout).into_owned(), exported));
    }
    assert_eq!(results[0], ("prog lib\n".to_owned(), false), "GNU ld 2.44 reference");
    assert_eq!(results[1], results[0], "bald: (output, exports _Z5whichv)");
}

/// GCC may emit a virtual thunk without the function it belongs to: here
/// `a.o`'s group `B::f` holds only the thunk, because `main` speculatively
/// calls it, while `b.o`'s also holds `B::f`. The first group wins, and GNU ld
/// 2.44 then answers `UNDEF` for `b.o`'s `B::f`, so GCC still emits it. Bald
/// answered `PREEMPTED_REG`, GCC dropped the function and the link failed with
/// an undefined reference to `B::f(int)`.
#[test]
fn gcc_keeps_a_group_member_the_winning_group_lacks() {
    skip_unless!(gnu_ld().is_file(), "skipping: GNU ld 2.44 missing");
    let dir = paired_linkers(&gnu_ld());
    skip_unless!(cc(&dir, "probe", &["-flto"], "int probe;\n"), "skipping: gcc -flto unavailable");
    write_thunk_sources(&dir);
    command_in("g++", &dir).args(["-O2", "-fno-inline", "-flto", "-c", "a.cc", "b.cc"]).checked_output();
    for linker in ["ref", "bald"] {
        uncached_in("g++", &dir)
            .arg(format!("-B{}", dir.join(linker).display()))
            .args(["-O2", "-fno-inline", "-flto", "a.o", "b.o", "-o", &format!("{linker}.out")])
            .checked_output();
        ok(&mut Command::new(dir.join(format!("{linker}.out"))), linker);
    }
}

/// As above with a native `b.o`: `a.o`'s group `B::f` wins, but GCC cannot
/// emit its thunk without `B::f` and drops it. `b.o`'s virtual table needs
/// both. GNU ld 2.44 reports the thunk as undefined; Bald linked a null
/// pointer in its place and the program crashed. `b.o`'s group serves.
#[test]
fn a_native_group_replaces_the_winning_ir_group_gcc_emitted_nothing_for() {
    skip_unless!(gnu_ld().is_file(), "skipping: GNU ld 2.44 missing");
    let dir = paired_linkers(&gnu_ld());
    skip_unless!(cc(&dir, "probe", &["-flto"], "int probe;\n"), "skipping: gcc -flto unavailable");
    write_thunk_sources(&dir);
    command_in("g++", &dir).args(["-O2", "-fno-inline", "-flto", "-c", "a.cc"]).checked_output();
    command_in("g++", &dir).args(["-O2", "-fno-inline", "-c", "b.cc"]).checked_output();
    command_in("ar", &dir).args(["rcs", "libb.a", "b.o"]).checked_output();
    for name in ["ld.bfd", "ld.lld"] {
        bald_as(&dir, name);
    }
    for fuse in ["-fuse-ld=bfd", "-fuse-ld=lld"] {
        for inputs in [["a.o", "b.o"], ["b.o", "a.o"], ["a.o", "libb.a"]] {
            for pie in ["-pie", "-no-pie"] {
                uncached_in("g++", &dir)
                    .arg(format!("-B{}/", dir.display()))
                    .args(["-O2", "-fno-inline", "-flto", fuse, pie, "-o", "out"])
                    .args(inputs)
                    .checked_output();
                ok(&mut Command::new(dir.join("out")), &format!("{fuse} {inputs:?} {pie}"));
            }
        }
    }
}

fn write_thunk_sources(dir: &Path) {
    let header = "struct A { int a = 0; virtual int f(int x) { return x + a; } virtual ~A() {} };\n\
                  struct B : virtual A { int b = 1; int f(int x) override { return x + b; } };\n\
                  A *make();\n";
    std::fs::write(dir.join("h.h"), header).unwrap();
    std::fs::write(dir.join("a.cc"), "#include \"h.h\"\nint main() { return make()->f(2) - 3; }\n").unwrap();
    std::fs::write(dir.join("b.cc"), "#include \"h.h\"\nA *make() { return new B; }\n").unwrap();
}

/// `ld -r` of a native and a GCC LTO object keeps the native part in
/// `.gnu_object_only`. When both define a weak `f`, GNU ld 2.44 takes the
/// native one in the final link, whatever the `-r` order was; Bald took the
/// IR's, though it gave a COMDAT group in both to the native part.
#[test]
fn the_native_part_of_a_mixed_partial_link_wins_a_weak_tie() {
    skip_unless!(gnu_ld().is_file(), "skipping: GNU ld 2.44 missing");
    let dir = paired_linkers(&gnu_ld());
    let native = "__attribute__((weak, noipa)) int f(void) { return 1; }\nint main(void) { return f() - 1; }\n";
    let ir = "__attribute__((weak, noipa)) int f(void) { return 2; }\nint g(void) { return f(); }\n";
    skip_unless!(cc(&dir, "native", &[], native) && cc(&dir, "ir", &["-flto"], ir), "skipping: gcc -flto unavailable");
    for inputs in [["native.o", "ir.o"], ["ir.o", "native.o"]] {
        for linker in ["ref", "bald"] {
            command_in(dir.join(linker).join("ld"), &dir).args(["-r", "-o", "mixed.o"]).args(inputs).checked_output();
            uncached_in("gcc", &dir)
                .arg(format!("-B{}", dir.join(linker).display()))
                .args(["-O2", "-flto", "mixed.o", "-o", "out"])
                .checked_output();
            ok(&mut Command::new(dir.join("out")), &format!("{linker} {inputs:?}"));
        }
    }
}
