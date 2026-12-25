#!/usr/bin/env python3
"""Check that Cargo's debug builds are patched, with Bald's defaults, on each of some volumes.

    python scripts/verify-cargo-volumes.py --bald target/ci-test/bald-pe.exe C:/p D:/p R:/p

A project with a program, a DLL and a test is made in each directory, and
edited and built several times: with a target directory that Cargo makes, and
with one that was there before, which Cargo does not mark as a cache. The
user's own cache, on Windows in %LOCALAPPDATA%, may be on another volume.
See clanker-docs/native-relinks.md."""
import argparse
import json
import os
import re
import shutil
import subprocess
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
WINDOWS = os.name == "nt"
SUFFIX = ".exe" if WINDOWS else ""
# The first link is plain and the second leaves room for patches.
EDITS = 7

MANIFEST = '[package]\nname = "volumes"\nversion = "0.1.0"\nedition = "2024"\n[lib]\ncrate-type = ["cdylib", "rlib"]\n[workspace]\n'
LIBRARY = """#[inline(never)]
pub fn helper(mut x: u32) -> u32 {
%s    x + %d
}
#[unsafe(no_mangle)]
pub extern "C" fn entry(x: u32) -> u32 {
    helper(x)
}
"""
PROGRAM = """#[cfg(windows)]
fn library(path: &str) -> u32 {
    use std::ffi::c_void;
    #[link(name = "kernel32")]
    unsafe extern "system" {
        fn LoadLibraryW(path: *const u16) -> *mut c_void;
        fn GetProcAddress(module: *mut c_void, name: *const u8) -> *const c_void;
    }
    let path: Vec<u16> = path.encode_utf16().chain([0]).collect();
    unsafe {
        let entry = GetProcAddress(LoadLibraryW(path.as_ptr()), c"entry".as_ptr().cast());
        assert!(!entry.is_null());
        std::mem::transmute::<*const c_void, extern "C" fn(u32) -> u32>(entry)(1)
    }
}
#[cfg(not(windows))]
fn library(_: &str) -> u32 {
    volumes::helper(1)
}
fn main() {
    println!("{} {} %d", volumes::helper(1), library(&std::env::args().nth(1).unwrap()));
}
"""
TEST = """#[test]
fn value() {
    println!("value {} %d", volumes::helper(1));
}
"""


def finish(linker):
    """Wait for Bald to end: on Windows the process that links outlives the one called."""
    start = time.perf_counter()
    while WINDOWS and time.perf_counter() < start + 60:
        try:
            linker.open("r+b").close()
            return
        except PermissionError:
            time.sleep(0.01)


def series(name, app, target, tools, env):
    """Edit and build; the links that were no patches though they should have been, and wrong programs."""
    channel = re.search(r'channel = "(.+)"', (HERE.parent / "rust-toolchain.toml").read_text())[1]
    links, bad = {}, []
    for edit in range(EDITS):
        # Another constant, but once a longer function.
        lines = "".join(f"    x = std::hint::black_box(x ^ {i});\n" for i in (5, 5) * (20 if edit >= 4 else 1))
        for path, text in (("src/lib.rs", LIBRARY % (lines, edit)), ("src/main.rs", PROGRAM % edit), ("tests/integration.rs", TEST % edit)):
            (app / path).write_text(text)
        tests = []
        for command in (["build"], ["test", "--no-run", "--test", "integration"]):
            done = subprocess.run(["cargo", f"+{channel}", *command, "--offline", "--message-format=json"], cwd=app,
                                  env={**env, "CARGO_TARGET_DIR": str(target)}, capture_output=True, encoding="utf-8", errors="replace")
            if done.returncode:
                sys.exit(f"{name}: {command} failed\n{done.stderr}\n{done.stdout[-3000:]}")
            for message in map(json.loads, filter(lambda line: line.startswith("{"), done.stdout.splitlines())):
                if message["reason"] == "compiler-artifact" and message["target"]["kind"] == ["test"]:
                    tests.append(message["executable"])
                if message["reason"] != "compiler-message" or message.get("fresh"):
                    continue
                text = message["message"]["message"]
                if "bald: " in text:
                    why = re.search(r"(?:declined|skipped): (?!.* cpus )(.*)", text)
                    kind = "patch" if "patch-link" in text else f"full ({why[1][:150]})" if why else "full"
                    links.setdefault("/".join(message["target"]["kind"]), {})[edit] = kind
            finish(tools / ("lld-link.exe" if WINDOWS else "ld"))
        library = target / "debug" / "volumes.dll"
        wanted = f"{1 + edit} {1 + edit} {edit}\n"
        for command, expected in (([target / "debug" / f"volumes{SUFFIX}", library], wanted), ([tests[0], "--nocapture"], f"value {1 + edit} {edit}\n")):
            result = subprocess.run([str(c) for c in command], capture_output=True, encoding="utf-8")
            if result.returncode or expected not in result.stdout:
                bad.append(f"edit {edit}: {command[0]} gave {result.returncode}, {result.stdout!r}, not {expected!r}")
    caches = {str(p.parent.relative_to(target)) for p in target.rglob("*.bald-cache")}
    print(f"{name}: {'tagged' if (target / 'CACHEDIR.TAG').exists() else 'no tag'}, {len(caches)} caches in it")
    for kind, seen in links.items():
        print(f"  {kind}: " + ", ".join(seen.get(edit, "none") for edit in range(EDITS)))
        patched = sum(seen.get(edit) == "patch" for edit in range(2, EDITS))
        if patched < EDITS - 3:
            bad.append(f"{kind}: {patched} of the last {EDITS - 2} links were patches")
    if len(links) != 3:
        bad.append(f"saw links of {sorted(links)} only")
    for problem in bad:
        print(f"  WRONG {problem}")
    sys.stdout.flush()
    return bad


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--bald", type=Path, required=True)
    parser.add_argument("directories", type=Path, nargs="+", help="where to make a project; anything there is deleted")
    args = parser.parse_args()
    env = {k: v for k, v in os.environ.items() if not k.startswith(("BALD_", "CARGO_BUILD_", "CARGO_INCREMENTAL", "CARGO_PROFILE_"))}
    bad = 0
    for directory in args.directories:
        root = directory.absolute() / "bald-cargo-volumes"
        shutil.rmtree(root, ignore_errors=True)
        tools = root / "tools"
        tools.mkdir(parents=True)
        shutil.copy2(args.bald, tools / ("lld-link.exe" if WINDOWS else "ld"))
        linker = [f"-Clinker={tools / 'lld-link.exe'}", "-Clink-arg=--stats"] if WINDOWS else ["-Clinker-features=-lld", f"-Clink-arg=-B{tools}", "-Clink-arg=-Wl,--stats"]
        env["CARGO_ENCODED_RUSTFLAGS"] = "\x1f".join([*linker, "-Wlinker-messages"])
        for name in ("made by Cargo", "there before"):
            app = root / name.replace(" ", "-")
            (app / "src").mkdir(parents=True)
            (app / "tests").mkdir()
            (app / "Cargo.toml").write_text(MANIFEST)
            target = app / "target"
            if name == "there before":
                target.mkdir()
            bad += len(series(f"{directory}, target directory {name}", app, target, tools, env))
        shutil.rmtree(root, ignore_errors=True)
    return min(bad, 1)


if __name__ == "__main__":
    sys.exit(main())
