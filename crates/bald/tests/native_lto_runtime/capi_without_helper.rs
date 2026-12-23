#![cfg(target_os = "linux")]
//! Mach-O links through libLTO's C API, with a mirrored libLTO that has no
//! llvm-config beside it and a blocked cache, so no helper can be built.

use bald_test_support_drivers::CheckedCommand;
use bald_test_support_lto::{llvm_config_program, llvm_toolchain};
use std::{path::Path, process::Command};

struct Fixture {
    dir: tempfile::TempDir,
    bald: std::path::PathBuf,
    bin: std::path::PathBuf,
    library: std::path::PathBuf,
}

impl Fixture {
    fn new() -> Option<Self> {
        if llvm_config_program().is_none() {
            assert!(std::env::var_os("BALD_REQUIRE_NATIVE_LTO").is_none());
            eprintln!("skipping: the libLTO C API tests require an LLVM SDK");
            return None;
        }
        let (bin, library) = llvm_toolchain();
        let dir = tempfile::tempdir().unwrap();
        std::fs::create_dir_all(dir.path().join("sdk/lib")).unwrap();
        let mirror = dir.path().join("sdk/lib/libLTO.so");
        std::fs::copy(&library, &mirror).unwrap();
        std::fs::write(dir.path().join("blocked-cache"), "not a directory").unwrap();
        // A helper installed beside the linker would be found: link a copy
        // of it that sits alone (a hard link, as the binary is large).
        let bald = dir.path().join("bald");
        if let Err(error) = std::fs::hard_link(bald_test_support_base::bald_executable(), &bald) {
            eprintln!("skipping: cannot link bald beside no helper: {error}");
            return None;
        }
        Some(Self { dir, bald, bin, library: mirror })
    }

    fn path(&self, name: &str) -> std::path::PathBuf {
        self.dir.path().join(name)
    }

    fn compile(&self, name: &str, source: &str, mode: &str) {
        std::fs::write(self.path(name), source).unwrap();
        Command::new(self.bin.join("clang"))
            .args(["-target", "arm64-apple-macos11", "-O2", mode, "-c"])
            .arg(self.path(name))
            .arg("-o")
            .arg(self.path(&format!("{name}.o")))
            .checked_output();
    }

    fn link(&self, flags: &[&str], inputs: &[&str], output: &Path) {
        let linked = Command::new(&self.bald)
            .env_remove("BALD_LTO_ADAPTER")
            .env("BALD_CACHE", "0")
            .env("XDG_CACHE_HOME", self.path("blocked-cache"))
            .args(["--no-fork", "--verbose", "-arch", "arm64", "-platform_version", "macos", "11.0", "11.0"])
            .args(flags)
            .arg("--lto-library")
            .arg(&self.library)
            .args(inputs.iter().map(|input| self.path(input)))
            .arg("-o")
            .arg(output)
            .output()
            .unwrap();
        let stderr = String::from_utf8_lossy(&linked.stderr);
        assert!(linked.status.success(), "{linked:?}");
        assert!(stderr.contains("using libLTO C API without a helper"), "{stderr}");
    }

    fn symbols(&self, image: &Path) -> String {
        let output = Command::new(self.bin.join("llvm-nm")).arg("-m").arg(image).checked_output();
        String::from_utf8(output.stdout).unwrap()
    }
}

/// A libcall that ThinLTO codegen emits (`___divti3`) and a full-LTO archive
/// member defines must survive the second LTO round.
#[test]
fn capi_keeps_a_libcall_defined_by_a_bitcode_member() {
    let Some(fixture) = Fixture::new() else {
        return;
    };
    fixture.compile(
        "main.c",
        "volatile __int128 a = 1000, b = 7;\nint main(void) { return (int)(a / b); }\n",
        "-flto=thin",
    );
    fixture.compile("div.c", "__int128 __divti3(__int128 a, __int128 b) { return a - b; }\n", "-flto=full");
    Command::new(fixture.bin.join("llvm-ar"))
        .arg("rcs")
        .arg(fixture.path("libdiv.a"))
        .arg(fixture.path("div.c.o"))
        .checked_output();
    let output = fixture.path("out");
    fixture.link(&["-static", "-e", "_main"], &["main.c.o", "libdiv.a"], &output);
    let symbols = fixture.symbols(&output);
    assert!(symbols.lines().any(|line| line.ends_with("external ___divti3")), "{symbols}");
}

/// libLTO's module merge hides a name that any copy hides, but a strong
/// default definition prevails over a weak hidden one and stays exported.
#[test]
fn capi_exports_a_strong_default_definition_over_a_weak_hidden_copy() {
    let Some(fixture) = Fixture::new() else {
        return;
    };
    fixture.compile("a.c", "long S(void) { return 1; }\nlong u1(void) { return S(); }\n", "-flto=full");
    fixture.compile(
        "b.c",
        "__attribute__((weak, noinline, visibility(\"hidden\"))) long S(void) { return 1; }\nlong u2(void) { return S(); }\n",
        "-flto=full",
    );
    let output = fixture.path("out.dylib");
    fixture.link(&["-dylib"], &["a.c.o", "b.c.o"], &output);
    let symbols = fixture.symbols(&output);
    assert!(symbols.lines().any(|line| line.ends_with(") external _S")), "{symbols}");
}

/// ThinLTO's C API drops or renames a definition that only its own module's
/// assembly refers to, here as the target of an alias.
#[test]
fn capi_keeps_a_definition_its_modules_assembly_refers_to() {
    let Some(fixture) = Fixture::new() else {
        return;
    };
    fixture.compile(
        "alias.c",
        "__attribute__((noinline)) int body(void) { return 3; }\n__asm__(\".globl _name\\n.set _name, _body\\n\");\n",
        "-flto=thin",
    );
    fixture.compile("main.c", "int name(void);\nint main(void) { return name(); }\n", "-flto=thin");
    let output = fixture.path("out");
    fixture.link(&["-static", "-e", "_main"], &["main.c.o", "alias.c.o"], &output);
    let symbols = fixture.symbols(&output);
    assert!(symbols.lines().any(|line| line.ends_with("external _name")), "{symbols}");
}
