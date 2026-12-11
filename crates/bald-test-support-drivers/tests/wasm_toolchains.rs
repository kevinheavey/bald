#![cfg(unix)]

use std::ffi::{OsStr, OsString};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Duration;

use bald_test_support_drivers::output_with_timeout;

const WASI_RUNNER: &str = r#"
const fs = require('fs');
const {WASI} = require('wasi');
const wasi = new WASI({version:'preview1', args:[], env:{}, returnOnExit:true});
const compiled = new WebAssembly.Module(fs.readFileSync(process.argv[2]));
process.exitCode = wasi.start(new WebAssembly.Instance(compiled, {wasi_snapshot_preview1: wasi.wasiImport}));
"#;

const CORE_RUNNER: &str = r#"
const fs = require('fs');
const compiled = new WebAssembly.Module(fs.readFileSync(process.argv[1]));
console.log(new WebAssembly.Instance(compiled).exports.answer(6));
"#;

fn run(command: &mut Command) -> String {
    let (out, timed_out) = output_with_timeout(command, Duration::from_secs(120));
    assert!(
        !timed_out && out.status.success(),
        "{command:?}: timed out={timed_out}, status={}\n{}{}",
        out.status,
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );
    String::from_utf8(out.stdout).unwrap()
}

struct Fixture {
    dir: tempfile::TempDir,
    binary: PathBuf,
    partial_driver: PathBuf,
    node: OsString,
    wasmtime: Option<OsString>,
}

impl Fixture {
    fn new() -> Self {
        let binary = PathBuf::from(std::env::var_os("BALD_TEST_WASM_BINARY").expect("set BALD_TEST_WASM_BINARY"));
        let workspace = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..").canonicalize().unwrap();
        let binary = if binary.is_absolute() { binary } else { workspace.join(binary) };
        Self {
            dir: tempfile::Builder::new().prefix("bald-wasm-toolchains-").tempdir().unwrap(),
            binary: binary.canonicalize().expect("locate WebAssembly linker"),
            partial_driver: workspace.join("scripts/wasm-partial-driver.py"),
            node: std::env::var_os("NODE").unwrap_or_else(|| "node".into()),
            wasmtime: std::env::var_os("BALD_TEST_WASMTIME"),
        }
    }

    fn file(&self, name: &str, text: &str) -> PathBuf {
        let path = self.dir.path().join(name);
        fs::write(&path, text).unwrap();
        path
    }

    fn linker_flag(&self, command: &mut Command, prefix: &str, partial: bool) {
        let path = if partial {
            command.env("BALD_REAL_LINKER", &self.binary);
            &self.partial_driver
        } else {
            &self.binary
        };
        let mut arg = OsString::from(prefix);
        arg.push(path);
        command.arg(arg);
    }

    fn assert_wasi_output(&self, wasm: &Path) {
        let js = self.file("wasi.cjs", WASI_RUNNER);
        assert_eq!(run(Command::new(&self.node).arg(js).arg(wasm)).trim(), "answer=42");
        if let Some(wasmtime) = &self.wasmtime {
            assert_eq!(run(Command::new(wasmtime).arg("run").arg(wasm)).trim(), "answer=42");
        }
    }
}

fn path_flag(prefix: &str, path: &OsStr) -> OsString {
    let mut result = OsString::from(prefix);
    result.push(path);
    result
}

#[test]
#[ignore = "requires Bald, Clang, a WASI sysroot, Node, and uv for partial links"]
fn c_wasi_libc_links_and_runs() {
    let fixture = Fixture::new();
    let clang = std::env::var_os("CLANG").unwrap_or_else(|| "clang".into());
    let sysroot = std::env::var_os("BALD_TEST_WASI_SYSROOT").expect("set BALD_TEST_WASI_SYSROOT");
    let resource = std::env::var_os("BALD_TEST_WASI_RESOURCE_DIR");
    let source = fixture.file(
        "hello.c",
        r#"
#include <stdio.h>
#include <stdlib.h>
int main(void) {
  int *p=malloc(4096*sizeof(int)); if (!p) return 1;
  for(int i=0;i<4096;i++) p[i]=i;
  printf("answer=%d\n",p[21]*2); free(p); return 0;
}
"#,
    );
    for partial in [false, true] {
        let mut command = Command::new(&clang);
        command.arg("--target=wasm32-wasi").arg(path_flag("--sysroot=", &sysroot));
        if let Some(resource) = &resource {
            let host = run(Command::new(&clang).arg("--print-resource-dir"));
            command
                .arg(path_flag("-resource-dir=", resource))
                .arg("-isystem")
                .arg(Path::new(host.trim()).join("include"));
        }
        fixture.linker_flag(&mut command, "-fuse-ld=", partial);
        let output = fixture.dir.path().join(if partial { "c-partial.wasm" } else { "c-direct.wasm" });
        run(command.arg(&source).arg("-o").arg(&output));
        fixture.assert_wasi_output(&output);
    }
}

fn rustc() -> Command {
    let rustc = std::env::var_os("RUSTC").unwrap_or_else(|| "rustc".into());
    if let Some(toolchain) = std::env::var_os("BALD_TEST_WASM_RUST_TOOLCHAIN") {
        let mut command = Command::new("rustup");
        command.arg("run").arg(toolchain).arg(rustc);
        command
    } else {
        Command::new(rustc)
    }
}

#[test]
#[ignore = "requires Bald, Rust's wasm32-wasip1 target, Node, and uv for partial links"]
fn rust_wasi_standard_library_links_and_runs() {
    let fixture = Fixture::new();
    let source = fixture.file(
        "hello.rs",
        "fn main() { let v:Vec<i32>=(1..=6).collect(); println!(\"answer={}\",v.iter().sum::<i32>()*2); }",
    );
    for partial in [false, true] {
        let mut command = rustc();
        command.args(["--target", "wasm32-wasip1", "-C", "opt-level=1", "-C"]);
        fixture.linker_flag(&mut command, "linker=", partial);
        let output = fixture.dir.path().join(if partial { "rust-wasi-partial.wasm" } else { "rust-wasi-direct.wasm" });
        run(command.arg(&source).arg("-o").arg(&output));
        fixture.assert_wasi_output(&output);
    }
}

#[test]
#[ignore = "requires Bald, Rust's wasm32-unknown-unknown target, Node, and uv for partial links"]
fn rust_core_webassembly_exports_and_allocator_run() {
    let fixture = Fixture::new();
    let source = fixture.file(
        "hello.rs",
        "#[no_mangle] pub extern \"C\" fn answer(n:i32)->i32 { let v:Vec<i32>=(1..=n).collect(); v.iter().sum::<i32>()*2 }",
    );
    for partial in [false, true] {
        let mut command = rustc();
        command.args(["--target", "wasm32-unknown-unknown", "--crate-type", "cdylib", "-C", "opt-level=1", "-C"]);
        fixture.linker_flag(&mut command, "linker=", partial);
        let output = fixture.dir.path().join(if partial { "rust-core-partial.wasm" } else { "rust-core-direct.wasm" });
        run(command.arg(&source).arg("-o").arg(&output));
        assert_eq!(run(Command::new(&fixture.node).args(["-e", CORE_RUNNER]).arg(&output)).trim(), "42");
        if let Some(wasmtime) = &fixture.wasmtime {
            assert_eq!(
                run(Command::new(wasmtime).args(["run", "--invoke", "answer"]).arg(&output).arg("6")).trim(),
                "42"
            );
        }
    }
}
