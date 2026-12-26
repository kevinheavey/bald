//! An interrupted link leaves no working file, wherever it is interrupted:
//! not of the image, nor of the map, the PDB, the import library and other
//! reports, nor of the relink cache. Nor does it leave a previous output that
//! the new one was exchanged with and that waits for its deletion.
#![cfg(target_os = "linux")]
use bald_test_support_base::{bald_as, tool_runs};
use std::path::Path;
use std::process::Command;

/// Linker, target, compiler flags, and flags that write side outputs.
const LINKS: [(&str, &str, &[&str], &[&str]); 5] = [
    (
        "ld.bfd",
        "x86_64-linux-gnu",
        &[],
        &["-e", "start", "-o", "out/a", "-Map=out/map", "--dependency-file=out/d", "--out-implib=out/lib"],
    ),
    (
        "ld.lld",
        "x86_64-linux-gnu",
        &["-fPIC"],
        &[
            "-shared",
            "-o",
            "out/a",
            "-Map=out/map",
            "--dependency-file=out/d",
            "--reproduce=out/tar",
            "--why-extract=out/why",
        ],
    ),
    (
        "ld64.lld",
        "arm64-apple-macos11",
        &[],
        &[
            "-arch",
            "arm64",
            "-platform_version",
            "macos",
            "11",
            "11",
            "-dylib",
            "-o",
            "out/a",
            "-map",
            "out/map",
            "-dependency_info",
            "out/d",
            "--reproduce=out/tar",
        ],
    ),
    (
        "lld-link",
        "x86_64-pc-windows-msvc",
        &["-g", "-gcodeview"],
        &[
            "/dll",
            "/noentry",
            "/debug",
            "/export:start",
            "/out:out/a",
            "/pdb:out/pdb",
            "/implib:out/lib",
            "/map:out/map",
            "/reproduce:out/tar",
        ],
    ),
    (
        "wasm-ld",
        "wasm32-unknown-unknown",
        &[],
        &["--no-entry", "--export-all", "-o", "out/a", "-Map=out/map", "--reproduce=out/tar", "--why-extract=out/why"],
    ),
];
/// The names above in `out`.
const OUTPUTS: [&str; 7] = ["a", "map", "d", "lib", "tar", "pdb", "why"];

fn compile(dir: &Path, target: &str, flags: &[&str], value: usize) -> bool {
    let source = format!("int data[60000] = {{{value}}}; int start(void) {{ return data[{value}] + {value}; }}");
    std::fs::write(dir.join("unit.c"), source).unwrap();
    let mut compiler = Command::new("clang");
    compiler.args(["-target", target, "-c", "-O1"]).args(flags).args(["unit.c", "-o", "unit.o"]).current_dir(dir);
    compiler.output().is_ok_and(|out| out.status.success())
}

fn strays(dir: &Path) -> Vec<String> {
    let names = |sub: &str| {
        let entries = std::fs::read_dir(dir.join(sub)).unwrap();
        entries.map(|entry| entry.unwrap().file_name().into_string().unwrap()).collect::<Vec<_>>()
    };
    let mut strays = names("out");
    strays.retain(|name| !OUTPUTS.contains(&name.as_str()));
    strays.extend(names("cache").into_iter().filter(|name| name.contains(".tmp")));
    strays
}

#[test]
fn an_interrupted_link_leaves_no_working_file() {
    bald_test_support_host_tools::skip_unless!(tool_runs("strace"));
    for (linker, target, compiler, flags) in LINKS {
        let dir = tempfile::tempdir().unwrap();
        let dir = dir.path();
        if !compile(dir, target, compiler, 1) {
            eprintln!("skipping: clang cannot compile for {target}");
            continue;
        }
        let program = bald_as(dir, linker);
        let incremental = if linker == "lld-link" { "/incremental" } else { "--incremental" };
        let run = |command: &mut Command| {
            let command = command.current_dir(dir).env("BALD_CACHE", dir.join("cache/a"));
            command.env_remove("BALD_INTERNAL_TEST_DEFAULT_INCREMENTAL").output().unwrap()
        };
        let link = [&[incremental, "--no-fork", "unit.o"][..], flags].concat();
        for (relink, calls) in
            [(false, "openat"), (true, "openat"), (true, "write,pwrite64"), (true, "rename,renameat2")]
        {
            for at in 1.. {
                assert!(at < 400, "{linker}, {calls}: does not end");
                for name in ["out", "cache"] {
                    let _ = std::fs::remove_dir_all(dir.join(name));
                    std::fs::create_dir(dir.join(name)).unwrap();
                }
                assert!(compile(dir, target, compiler, 1));
                if relink {
                    let out = run(Command::new(&program).args(&link));
                    assert!(out.status.success(), "{linker}: {}", String::from_utf8_lossy(&out.stderr));
                    assert_eq!(strays(dir), [""; 0], "{linker}");
                    assert!(compile(dir, target, compiler, 2));
                }
                let mut traced = Command::new("strace");
                traced.args(["-f", "-qq", "-o", "trace", "-e", &format!("trace={calls}")]);
                traced.args(["-e", &format!("inject={calls}:signal=SIGTERM:when={at}"), "--"]);
                let out = run(traced.arg(&program).args(&link));
                let trace = std::fs::read_to_string(dir.join("trace")).unwrap_or_default();
                if trace.is_empty() {
                    eprintln!("skipping: strace cannot trace here: {}", String::from_utf8_lossy(&out.stderr));
                    return;
                }
                assert_eq!(strays(dir), [""; 0], "{linker}, relink: {relink}, {calls} {at}: {trace}");
                if !trace.contains("SIGTERM") {
                    assert!(out.status.success(), "{linker}: {}", String::from_utf8_lossy(&out.stderr));
                    break;
                }
            }
        }
    }
}
