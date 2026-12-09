//! Reproducers from closed Wild linker issues (github.com/wild-linker/wild)
//! for Wasm, run against Bald. WASI programs run under Node's `wasi` module
//! and skip when the WASI sysroot is missing.
#![cfg(target_os = "linux")]

use crate::support::{archive, compile, link};
use bald_test_support_base::bald_as;
use bald_test_support_base::elf_tools::available;
use std::path::{Path, PathBuf};
use std::process::Command;

const RUN_WASI: &str = "const {WASI}=require('wasi');\
    const w=new WASI({version:'preview1',returnOnExit:true});\
    const m=new WebAssembly.Module(require('fs').readFileSync(process.argv[1]));\
    const i=new WebAssembly.Instance(m,w.getImportObject());\
    const c=w.start(i);process.stdout.write('EXIT '+c+'\\n');";

const RUN_START: &str = "const m=new WebAssembly.Module(require('fs').readFileSync(process.argv[1]));\
    new WebAssembly.Instance(m,{}).exports._start();console.log('ok');";

fn tools(names: &[&str]) -> Option<tempfile::TempDir> {
    for tool in names {
        if !available(tool) {
            eprintln!("skipping: {tool} not available");
            return None;
        }
    }
    Some(tempfile::tempdir().unwrap())
}

/// Build `sources` for wasm32-wasi with clang, linking with Bald as wasm-ld;
/// `None` (after saying so) when the WASI sysroot is missing.
fn wasi_program(dir: &Path, source: &str, compile_flags: &[&str], link_flags: &[&str]) -> Option<PathBuf> {
    let c = dir.join("main.c");
    std::fs::write(&c, source).unwrap();
    let object = dir.join("main.o");
    let out = Command::new("clang")
        .args(["--target=wasm32-wasi", "-c"])
        .args(compile_flags)
        .arg(&c)
        .arg("-o")
        .arg(&object)
        .output()
        .unwrap();
    if !out.status.success() {
        eprintln!("skipping: no WASI headers: {}", String::from_utf8_lossy(&out.stderr));
        return None;
    }
    let probe = Command::new("clang")
        .args(["--target=wasm32-wasi", "-o"])
        .arg(dir.join("probe.wasm"))
        .arg(&object)
        .output()
        .unwrap();
    if !probe.status.success() {
        eprintln!("skipping: no WASI libc: {}", String::from_utf8_lossy(&probe.stderr));
        return None;
    }
    let wasm = dir.join("program.wasm");
    let linker = bald_as(dir, "wasm-ld");
    let out = Command::new("clang")
        .arg("--target=wasm32-wasi")
        .arg(format!("-fuse-ld={}", linker.display()))
        .args(link_flags)
        .arg(&object)
        .arg("-o")
        .arg(&wasm)
        .output()
        .unwrap();
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    Some(wasm)
}

fn node(script: &str, module: &Path) -> String {
    let out = Command::new("node").arg("-e").arg(script).arg(module).output().unwrap();
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    String::from_utf8_lossy(&out.stdout).into_owned()
}

/// Wild #2334: `--export=__wasm_call_ctors` was "not found".
#[test]
fn wild_2334_export_wasm_call_ctors() {
    let Some(dir) = tools(&["clang", "node"]) else { return };
    let Some(wasm) =
        wasi_program(dir.path(), "int main(void) { return 42; }\n", &[], &["-Wl,--export=__wasm_call_ctors"])
    else {
        return;
    };
    assert_eq!(node(RUN_WASI, &wasm), "EXIT 42\n");
    let exports = node(
        "console.log(WebAssembly.Module.exports(new WebAssembly.Module(require('fs').readFileSync(process.argv[1]))).map(e=>e.name).join(' '))",
        &wasm,
    );
    assert!(exports.split_whitespace().any(|name| name == "__wasm_call_ctors"), "{exports}");
}

/// Wild #2474: R_WASM_MEMORY_ADDR_TLS_SLEB was unsupported, so a program
/// with thread-local data (here alongside WASI libc's printf) did not link.
#[test]
fn wild_2474_tls_relocation_with_wasi_libc() {
    let Some(dir) = tools(&["clang", "node"]) else { return };
    let source = "_Thread_local int counter = 4;\nint *address(void) { return &counter; }\nint main(void) { __builtin_printf(\"hello world\\n\"); return *address() + 38; }\n";
    let Some(wasm) = wasi_program(dir.path(), source, &["-matomics", "-mbulk-memory"], &[]) else {
        return;
    };
    assert_eq!(node(RUN_WASI, &wasm), "hello world\nEXIT 42\n");
}

/// Wild #2837: with `--shared-memory`, the main thread's TLS block was not
/// initialized.
#[test]
fn wild_2837_shared_memory_initializes_main_thread_tls() {
    let Some(dir) = tools(&["clang", "node"]) else { return };
    let object = compile(
        dir.path(),
        "tls",
        "_Thread_local int counter = 4;\nvoid _start(void) { if (counter != 4) __builtin_trap(); }\n",
        &["-matomics", "-mbulk-memory"],
    );
    let wasm = dir.path().join("tls.wasm");
    let out = link(false, &["--shared-memory", "--max-memory=131072"], &[object], &wasm);
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    assert_eq!(node(RUN_START, &wasm), "ok\n");
}

/// Wild #2802: wasm-bindgen style links failed on `--features=<list>`,
/// `--export` not pulling archive members, and dropped custom sections.
#[test]
fn wild_2802_features_archive_exports_and_custom_sections() {
    let Some(dir) = tools(&["clang", "llvm-ar", "node"]) else { return };
    // Match the explicit linker feature list even when clang enables more features by default.
    let flags = ["-O1", "-mcpu=mvp", "-mmutable-globals", "-msign-ext"];
    let member = compile(dir.path(), "member", "int exported_fn(void) { return 7; }\n", &flags);
    let library = archive(dir.path(), "libx.a", &[member]);
    let entry = compile(dir.path(), "entry", "void entry(void) {}\n", &flags);
    let custom_source = dir.path().join("custom.s");
    std::fs::write(&custom_source, ".section .custom_section.my_custom,\"\",@\n.ascii \"hello-meta\"\n").unwrap();
    let custom = dir.path().join("custom.o");
    let out = Command::new("clang")
        .args(["--target=wasm32-unknown-unknown", "-c"])
        .arg(&custom_source)
        .arg("-o")
        .arg(&custom)
        .output()
        .unwrap();
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    let wasm = dir.path().join("out.wasm");
    let args = ["--no-entry", "--export=exported_fn", "--export=entry", "--features=mutable-globals,sign-ext"];
    let out = link(false, &args, &[entry, custom, library], &wasm);
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    let exports = node(
        "const m=new WebAssembly.Module(require('fs').readFileSync(process.argv[1]));\
         console.log(WebAssembly.Module.exports(m).map(e=>e.name).sort().join(' '),\
         WebAssembly.Module.customSections(m,'my_custom').map(s=>Buffer.from(s).toString()).join(','))",
        &wasm,
    );
    assert_eq!(exports, "entry exported_fn memory hello-meta\n");
}
