#![cfg(target_os = "linux")]
use bald_test_support_base::elf_core::TestDir;
use bald_test_support_base::elf_tools::available;
use bald_test_support_drivers::{CheckedCommand, scratch_dir, write_fixture};
use bald_test_support_elf::elf_harness::bald_ld;
use bald_test_support_host_tools::asm_links::AsmLinks;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

fn run(command: &mut Command) -> Output {
    command.output().unwrap_or_else(|error| panic!("{command:?}: {error}"))
}

fn ok(command: &mut Command) -> Output {
    let out = run(command);
    assert!(out.status.success(), "{command:?} failed:\n{}", String::from_utf8_lossy(&out.stderr));
    out
}

fn write(dir: &Path, name: &str, text: &str) -> PathBuf {
    write_fixture(dir.join(name), text)
}

/// GNU ld lists a versioned shared-library definition under
/// both `foo(int)@@V1` and `foo(int)@V1`: `bfd_demangle` cuts the name at
/// `@`, demangles `_Z3fooi` and appends the version again.
#[test]
fn cref_demangles_versioned_aliases() {
    let Some(scratch) = TestDir::requiring(&["g++"], "no g++") else {
        return;
    };
    let dir = scratch.dir.path().to_path_buf();
    let lib = write(&dir, "lib.cpp", "int foo(int x) { return x; }\n");
    let map = write(&dir, "v.map", "V1 { global: extern \"C++\" { \"foo(int)\"; }; local: *; };\n");
    let so = dir.join("libl.so");
    ok(Command::new("g++")
        .args(["-fPIC", "-shared"])
        .arg(&lib)
        .arg(format!("-Wl,--version-script={}", map.display()))
        .output_file(&so));
    let main = write(&dir, "m.cpp", "int foo(int);\nint main() { return foo(1); }\n");
    let obj = dir.join("m.o");
    ok(Command::new("g++").arg("-c").input_output(&main, &obj));
    let out = run(bald_ld().arg("-o").arg(dir.join("a.out")).arg(&obj).arg(&so).args(["--cref", "-e", "main"]));
    let text = String::from_utf8_lossy(&out.stdout);
    assert!(text.contains("foo(int)@@V1") && text.contains("foo(int)@V1"), "cref:\n{text}");
    assert!(!text.contains("_Z3fooi@"), "cref kept mangled versioned names:\n{text}");
}

/// GNU ld sorts its `--cref` table by the names it prints, demangled or not;
/// LLD keeps the input's order. Both put a space between a symbol of 50
/// characters or more and its file.
#[test]
fn cref_rows_follow_each_reference() {
    let Some(t) = AsmLinks::ready(&["clang"], true) else { return };
    let long = "x".repeat(50);
    let source: String = ["_start", "_ZN1b1aEv", "_ZN2aa1bEv", "_Z1zv", "cc", "_Zzz", &long, &long[1..]]
        .iter()
        .map(|name| format!(".globl {name}\n{name}: ret\n"))
        .collect();
    let object = t.obj("names", &source);
    let rows = |linker: &Path, option: &str| -> Vec<String> {
        let out = t.link(linker, &[option, "--cref", &object]);
        assert!(out.status.success(), "{}: {}", linker.display(), String::from_utf8_lossy(&out.stderr));
        let table = String::from_utf8(out.stdout).unwrap();
        // GNU ld lists its own GOT symbol too.
        table.lines().filter(|line| !line.starts_with("_GLOBAL_OFFSET_TABLE_")).map(str::to_owned).collect()
    };
    for [reference, bald] in t.pairs() {
        for option in ["--demangle", "--no-demangle"] {
            let expected = rows(&reference, option);
            assert!(expected.contains(&format!("{long} {object}")), "{expected:#?}");
            assert_eq!(rows(&bald, option), expected, "{} {option}", bald.display());
        }
    }
}

/// GNU ld (`x86_64-w64-mingw32-ld`, demangling by default)
/// reports `undefined reference to `missing(int)'`; for i386 PE it also
/// drops the target's `_` leading character before demangling
/// (`bfd_demangle` skips `bfd_get_symbol_leading_char`).
#[test]
fn pe_gnu_undefined_references_are_demangled() {
    let source = "int missing(int);\nextern \"C\" int mainCRTStartup() { return missing(42); }\n";
    for (compiler, emulation, entry) in
        [("x86_64-w64-mingw32-g++", "i386pep", "mainCRTStartup"), ("i686-w64-mingw32-g++", "i386pe", "_mainCRTStartup")]
    {
        let mut compile = if available(compiler) {
            Command::new(compiler)
        } else if available("clang++") {
            let mut command = Command::new("clang++");
            command.arg(if emulation == "i386pe" {
                "--target=i686-w64-windows-gnu"
            } else {
                "--target=x86_64-w64-windows-gnu"
            });
            command
        } else {
            eprintln!("skipping: no {compiler} or clang++");
            continue;
        };
        let dir = scratch_dir();
        let cpp = write(&dir, "m.cpp", source);
        let obj = dir.join("m.o");
        ok(compile.arg("-c").arg(&cpp).arg("-o").arg(&obj));
        let out = run(bald_ld().args(["-m", emulation, "-e", entry, "-o"]).arg(dir.join("a.exe")).arg(&obj));
        assert!(!out.status.success(), "{emulation}: an undefined symbol linked");
        let text = String::from_utf8_lossy(&out.stderr);
        assert!(text.contains("missing(int)"), "{emulation}: undefined C++ symbol not demangled:\n{text}");
    }
}
