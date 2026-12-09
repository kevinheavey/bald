//! Mach-O reproducers from closed Wild linker issues
//! (github.com/wild-linker/wild), linked against a libSystem text stub so
//! they run without an SDK. Each is checked against the reference ld64.lld.
#![cfg(any(target_os = "linux", windows))]
use crate::support::macho_tools;
use bald_test_support_base::bald_executable;
use bald_test_support_macho::macho::{Md, ld64, llvm_tool};
use bald_test_support_macho::tbd::Tbd;
use std::path::{Path, PathBuf};
use std::process::Command;

fn link(linker: &Path, md: &Md, arch: &str, version: &str, out: &str, inputs: &[&Path], libs: &[&str]) -> PathBuf {
    let path = md.path(out);
    let output = Command::new(linker)
        .env("BALD_CACHE", "0")
        .args(["-arch", arch, "-platform_version", "macos", version, version, "-o"])
        .arg(&path)
        .args(inputs)
        .arg("-L")
        .arg(md.path("sdk"))
        .args(libs)
        .output()
        .unwrap();
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(output.status.success() && !stderr.contains("panicked"), "{}: {stderr}", linker.display());
    path
}

fn objdump(args: &[&str], image: &Path) -> String {
    let out = llvm_tool("llvm-objdump").args(args).arg(image).output().unwrap();
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    String::from_utf8_lossy(&out.stdout).into_owned()
}

fn system(md: &Md) {
    Tbd::new("/usr/lib/libSystem.B.dylib", "_printf, dyld_stub_binder")
        .version("1319")
        .write(md.path("sdk/libSystem.tbd"));
}

/// Wild #2236 and #2185: an exported `const` array in `__const` hit "has
/// non-zero allocation, but isn't in output order", and chained fixups put
/// the `__DATA_CONST` start in `__DATA`'s slot.
#[test]
fn wild_2236_2185_exported_const_table_and_data_const_fixups() {
    if !macho_tools() {
        return;
    }
    let md = Md::new();
    system(&md);
    let source = "extern \"C\" int printf(const char *, ...);\nextern const unsigned long long lookup_table[] = {0x1111111111111111ULL, 0x2222222222222222ULL, 0x3333333333333333ULL};\nint main() { printf(\"%p: %llx\\n\", (const void *)lookup_table, lookup_table[1]); return 0; }\n";
    for arch in ["arm64", "x86_64"] {
        let object = md.compile(
            &["clang++", "-target", &format!("{arch}-apple-macos13")],
            &format!("{arch}.cpp"),
            source,
            &["-O1"],
        );
        for (linker, name) in [(bald_executable(), "bald"), (ld64(), "ref")] {
            let image = link(&linker, &md, arch, "13", &format!("{name}-{arch}"), &[&object], &["-lSystem"]);
            let headers = objdump(&["--macho", "-h"], &image);
            assert!(headers.contains("__const"), "{name} {arch}:\n{headers}");
            let fixups = objdump(&["--macho", "--dyld-info"], &image);
            assert!(
                fixups.lines().any(|line| line.starts_with("__DATA_CONST")
                    && line.contains("libSystem")
                    && line.contains("_printf")),
                "{name} {arch}:\n{fixups}"
            );
        }
    }
}

/// Wild #2126: an unused dylib ahead of libSystem shifted libSystem's
/// ordinal, so `_printf` bound to the wrong library.
#[test]
fn wild_2126_unused_dylib_keeps_later_ordinals() {
    if !macho_tools() {
        return;
    }
    let md = Md::new();
    system(&md);
    Tbd::new("/usr/lib/libc++.1.dylib", "__ZdlPv").version("1").write(md.path("sdk/libc++.tbd"));
    let object = md.compile(
        &["clang", "-target", "arm64-apple-macos13"],
        "main.c",
        "extern int printf(const char *, ...);\nint foo = 42;\nint main(void) { printf(\"hello world: %d\\n\", foo); return 0; }\n",
        &["-O1"],
    );
    for (linker, name) in [(bald_executable(), "bald"), (ld64(), "ref")] {
        let image = link(&linker, &md, "arm64", "13", name, &[&object], &["-lc++", "-lSystem"]);
        let fixups = objdump(&["--macho", "--dyld-info"], &image);
        let line = fixups.lines().find(|line| line.contains("_printf")).unwrap_or_else(|| panic!("{name}:\n{fixups}"));
        assert!(line.contains("libSystem"), "{name}: {line}");
    }
}

/// Wild #2930: a symbol in `__mod_init_func` referenced from code (as
/// Rust's `ctor` crate does) was "in a section that we didn't load". Without
/// `-init_offsets` (macOS 11) the link must keep the pointer; with it (macOS
/// 13), ld64.lld and Bald both reject the reference.
#[test]
fn wild_2930_referenced_mod_init_func_pointer() {
    if !macho_tools() {
        return;
    }
    let md = Md::new();
    system(&md);
    let source = "extern int printf(const char *, ...);\nstatic int ran;\nstatic void init(void) { ran = 1; }\n__attribute__((section(\"__DATA,__mod_init_func,mod_init_funcs\"), used)) void (*const ctor_ptr)(void) = init;\nint main(void) { printf(\"%d %p\\n\", ran, (const void *)&ctor_ptr); return 0; }\n";
    let object = md.compile(&["clang", "-target", "arm64-apple-macos11"], "ctor.c", source, &["-O1"]);
    for (linker, name) in [(bald_executable(), "bald"), (ld64(), "ref")] {
        let image = link(&linker, &md, "arm64", "11", name, &[&object], &["-lSystem"]);
        let symbols = objdump(&["--macho", "-t"], &image);
        assert!(
            symbols.lines().any(|line| line.contains("__mod_init_func") && line.ends_with("_ctor_ptr")),
            "{name}:\n{symbols}"
        );
        let init = objdump(&["--macho", "-s", "-j", "__mod_init_func"], &image);
        assert!(init.contains("_init"), "{name}:\n{init}");
    }
}
