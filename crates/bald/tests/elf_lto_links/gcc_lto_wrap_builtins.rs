#![cfg(all(target_os = "linux", target_arch = "x86_64"))]
//! GCC LTO with `-Wl,--wrap=` of a builtin, through Bald under the names
//! gcc runs by default (`ld`, and `ld.gold` for `-fuse-ld=gold`), which
//! take LLD semantics. Found in a fifth CLI audit; a regression test for an
//! open bug, failing until it is fixed.

use crate::support::have_gcc_lto;
use bald_test_support_base::{bald_as, bald_executable};
use bald_test_support_drivers::{CheckedCommand, command_in, scratch_dir};
use std::process::Command;

/// GCC's IR symbol table lists no builtin its code calls (`malloc`, or
/// `puts` from `printf("hello\n")`), so a `__wrap_` definition that
/// calls `__real_` must be resolved as used from outside the IR. GNU ld,
/// gold, mold and Bald as `ld.bfd` do so; Bald as `ld` or `ld.gold` told
/// the plugin the wrapper was IR-only, GCC dropped it, and the link failed
/// with "undefined symbol: malloc (strong reference from claimed IR)".
#[test]
fn gcc_lto_wraps_builtins_under_default_linker_names() {
    let dir = &scratch_dir();
    bald_test_support_host_tools::skip_unless!(have_gcc_lto(dir));
    let bin = dir.join("bin");
    std::fs::create_dir_all(&bin).unwrap();
    // `bald_as(.., "ld")` stages a GNU-mode linker; gcc's plain `ld` must be
    // Bald itself under that name.
    std::os::unix::fs::symlink(bald_executable(), bin.join("ld")).unwrap();
    bald_as(&bin, "ld.gold");
    let cases = [
        (
            "malloc",
            "#include <stdio.h>\n#include <stdlib.h>\nvoid *__real_malloc(size_t);\n\
             void *__wrap_malloc(size_t n) { puts(\"wrapped\"); return __real_malloc(n); }\n\
             int main(int c, char **v) { (void)v; return malloc(c) == 0; }\n",
        ),
        (
            "puts",
            "#include <stdio.h>\nint __real_puts(const char *);\n\
             int __wrap_puts(const char *s) { __real_puts(\"wrapped\"); return __real_puts(s); }\n\
             int main(void) { printf(\"hello\\n\"); return 0; }\n",
        ),
    ];
    for (symbol, source) in cases {
        std::fs::write(dir.join(format!("{symbol}.c")), source).unwrap();
        // gold itself fails the `puts` case.
        let fuses: &[Option<&str>] = if symbol == "puts" { &[None] } else { &[None, Some("-fuse-ld=gold")] };
        for &fuse in fuses {
            let exe = dir.join(format!("{symbol}-{}", fuse.is_some()));
            command_in("gcc", dir)
                .arg(format!("-B{}/", bin.display()))
                .args(fuse)
                .args(["-O2", "-flto", &format!("{symbol}.c"), &format!("-Wl,--wrap={symbol}"), "-o"])
                .arg(&exe)
                .checked_output();
            let run = Command::new(&exe).output().unwrap();
            assert!(String::from_utf8_lossy(&run.stdout).contains("wrapped"), "{symbol} {fuse:?}: not wrapped");
        }
    }
}

/// GNU ld gives a hidden reference to a wrapped `f` to `__wrap_f`, which it
/// then hides while exporting `f`; a hidden definition of `f` leaves
/// `__wrap_f` exported. For GCC IR Bald applied the merged visibility of `f`
/// to the wrong one of the two, unlike its own links of native objects.
#[test]
fn a_wrapped_functions_visibility_follows_references_and_definitions_separately() {
    let dir = &scratch_dir();
    bald_test_support_host_tools::skip_unless!(have_gcc_lto(dir));
    let ld = bald_as(dir, "ld.bfd");
    let hidden = "__attribute__((visibility(\"hidden\"))) ";
    std::fs::write(dir.join("wrap.c"), "int __real_f(int);\nint __wrap_f(int x) { return __real_f(x) + 1; }\n")
        .unwrap();
    for (reference, definition, exports) in [(hidden, "", ["f", "use"]), ("", hidden, ["__wrap_f", "use"])] {
        std::fs::write(dir.join("use.c"), format!("{reference}int f(int);\nint use(int x) {{ return f(x); }}\n"))
            .unwrap();
        std::fs::write(dir.join("def.c"), format!("{definition}int f(int x) {{ return x * 5; }}\n")).unwrap();
        for (use_lto, lto) in [("-fno-lto", "-fno-lto"), ("-fno-lto", "-flto"), ("-flto", "-flto")] {
            command_in("gcc", dir).args(["-O2", "-fPIC", "-c", use_lto, "use.c"]).checked_output();
            command_in("gcc", dir).args(["-O2", "-fPIC", "-c", lto, "def.c", "wrap.c"]).checked_output();
            command_in("gcc", dir)
                .arg(format!("-B{}/", ld.parent().unwrap().display()))
                .args(["-fuse-ld=bfd", "-flto", "-shared", "-Wl,--wrap=f", "use.o", "def.o", "wrap.o", "-o", "out.so"])
                .checked_output();
            let symbols = command_in("nm", dir).args(["-D", "--defined-only", "out.so"]).checked_output();
            let symbols = String::from_utf8_lossy(&symbols.stdout).into_owned();
            let mut names: Vec<_> = symbols.lines().filter_map(|line| line.rsplit(' ').next()).collect();
            names.sort_unstable();
            assert_eq!(names, exports, "{use_lto} {lto}");
        }
    }
}
