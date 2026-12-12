//! GNU ld's i386 import library names its descriptor `__head_<dll>` (the
//! leading underscore goes first) and, with `--compat-implib`, the C-level
//! `___imp_<name>` pointers.
use bald_test_support_base::bald_executable;
use bald_test_support_base::elf_core::TestDir;
use bald_test_support_drivers::CheckedCommand;
use std::process::Command;

#[test]
fn i386_import_library_symbols_follow_gnu_ld() {
    let Some(t) = TestDir::requiring(&["i686-w64-mingw32-gcc", "nm"], "i686 MinGW compiler required") else {
        return;
    };
    std::fs::write(t.path("d.c"), "int dv = 1;\nint ca(int a) { return a; }\n").unwrap();
    Command::new("i686-w64-mingw32-gcc").current_dir(t.dir.path()).args(["-c", "d.c", "-o", "d.o"]).checked_output();
    Command::new(bald_executable())
        .env("BALD_CACHE", "0")
        .current_dir(t.dir.path())
        .args(["-flavor", "ld.bfd", "-m", "i386pe", "--shared", "-e", "_ca", "d.o", "-o", "d.dll"])
        .args(["--out-implib", "libd.a", "--compat-implib"])
        .checked_output();
    let nm = Command::new("nm").arg(t.path("libd.a")).checked_output();
    let symbols = String::from_utf8_lossy(&nm.stdout);
    for name in [" __head_d_dll", " ___imp_ca", " ___imp_dv"] {
        assert!(symbols.lines().any(|line| line.ends_with(name)), "{name}:\n{symbols}");
    }
    assert!(!symbols.contains("_head__d_dll") && !symbols.contains("___imp__"), "{symbols}");
}
