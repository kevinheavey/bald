"""Check a hand-written glibc byte search and borrowed Bald input mappings in Rattle."""

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import statistics
import subprocess
import tempfile
import textwrap

from scan import symbol_lengths
from slot import disassemble, paired_samples, sample
from verified import ROOT, TARGET, WORKSPACE, tree_hash

REPO = ROOT.parents[2]
CASES = ROOT / "audit/byte_search"
SEARCH = REPO / "crates/bald-byte-search"
ARCHIVE = REPO / "crates/bald-input-archive-index/src/insertion.rs"
HEADER = '#![dialect(Rust)]\n#![targets("x86_64-linux")]\n\nuse checked_search as bald_byte_search;\n'
IMPORT = "checked_search::memchr"
HOST = ("Inputs::impl-Drop::drop", "open", "file", "address", "guard", "check", "finish")


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def archive_reader():
    # The algorithm is a reviewed port. In particular, a change to target
    # selection, the native call or its tests needs an explicit review.
    if (digest(SEARCH / "src/lib.rs") != "97991a377d65e064408e4def5e91e170c744e85c24973a9f8e0adf89d118d700" or
            digest(SEARCH / "Cargo.toml") != "98eee367169f4556c3c5203cc0a6f5ecab7c1a7cdc68ff08b6e06ba30aeffbde"):
        raise RuntimeError("review the byte search port against the changed Cargo source")
    # Extract the whole nested function, preserving the Vec and slice operations.
    source = ARCHIVE.read_text()
    body, = re.findall(r"^    fn serial\(.*?^    \}\n", source, re.S | re.M)
    if (body.count("bald_byte_search::find(0, bytes)") != 1 or
            "return serial(bytes, capacity);" not in source):
        raise RuntimeError("review the archive reader selection")
    print("archive serial body", sha256(body.encode()).hexdigest(), flush=True)
    return textwrap.dedent(body)


def native(root, cargo, serial):
    records = subprocess.check_output(
        ["cargo", "build", "--release", "--lib", "--locked", "-j2", "--target", TARGET,
         "-p", "bald-input-load", "-p", "bald-byte-search", "-p", "bald-test-support-base",
         "--target-dir", cargo, "--message-format=json-render-diagnostics"],
        cwd=REPO, text=True,
    )
    libraries = {}
    directories = set()
    for line in records.splitlines():
        item = json.loads(line)
        if item["reason"] != "compiler-artifact":
            continue
        for file in map(Path, item["filenames"]):
            if file.suffix in (".rlib", ".so"):
                directories.add(file.parent)
            if file.suffix == ".rlib":
                libraries.setdefault(item["target"]["name"], set()).add(file)
    args = ["rustc", "--edition=2024", "--target", TARGET, "-O", "-Clto=thin", "-Ccodegen-units=1"]
    for directory in sorted(directories):
        args.extend(["-L", f"dependency={directory}"])
    for name in ("bald_input_load", "bald_input_cache_state", "bald_input_storage", "bald_par", "bald_byte_search",
                 "bald_test_support_base", "tempfile"):
        library, = libraries[name]
        args.extend(["--extern", f"{name}={library}"])
    src = root / "host.rs"
    src.write_text((CASES / "host.rs").read_text() + "\n" + serial)
    host = root / "libhost.so"
    subprocess.run([*args, "--crate-type=cdylib", src, "-o", host], check=True)
    symbols = subprocess.check_output(["nm", "--dynamic", "--defined-only", host], text=True)
    expected = {"inputs_" + name for name in ("new", "file", "guard", "address", "check", "finish")}
    if {line.split()[-1] for line in symbols.splitlines()} != expected:
        raise RuntimeError("unexpected test host exports\n" + symbols)
    print("native fixture", digest(host), flush=True)
    return args


def program(root, name, body, host=False):
    folder = root / name
    (folder / "src").mkdir(parents=True)
    (folder / "src/main.rt").write_text(HEADER + body)
    trusted = [IMPORT]
    extra = ""
    bridge = ""
    if host:
        trusted.extend(f"{name}::{item}" for item in HOST)
        for src in [root / "libhost.so", CASES / "mapped_inputs.rs"]:
            shutil.copyfile(src, folder / src.name)
        bridge = '''load("@rules_cc//cc:cc_import.bzl", "cc_import")
load("@rules_rust//rust:defs.bzl", "rust_library")

cc_import(name = "host", shared_library = "libhost.so")
rust_library(
    name = "mapped_inputs",
    srcs = ["mapped_inputs.rs"],
    edition = "2024",
    link_deps = [":host"],
)
'''
        extra = '    rust_deps = [":mapped_inputs"],\n    foreign_stack = 2 * 1024 * 1024,\n'
    (folder / "BUILD.bazel").write_text(f'''load("//bazel:rules.bzl", "rattle_binary")
{bridge}
rattle_binary(
    name = "{name}",
    deps = ["//library/std", "//{root.name}/checked_search"],
    cc_deps = [],
    axioms = {json.dumps(trusted)},
    const_eval = True,
    debug_assertions = False,
    o3 = True,
{extra})
''')
    return f"//{root.name}/{name}:{name}"


def bazel(*labels):
    return subprocess.run(
        ["bazel", "build", "--jobs=2", "--keep_going", *labels], cwd=WORKSPACE,
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
    )


def build(root, name, body, host=False):
    label = program(root, name, body, host)
    source = tree_hash(root / name)
    result = bazel(label)
    if result.returncode:
        raise RuntimeError(result.stdout)
    if tree_hash(root / name) != source or tree_hash(root / "checked_search") != tree_hash(CASES / "checked_search"):
        raise RuntimeError("source changed during build")
    binary = WORKSPACE / "bazel-bin" / root.name / name / name
    if not binary.with_suffix(".verdict").is_file():
        raise RuntimeError(f"missing verdict for {label}")
    text = binary.with_suffix(".verdict.axioms").read_text()
    entries = re.findall(r"^axiom (.+), of the symbol `([^`]+)`$", text, re.M)
    expected = {IMPORT}
    if host:
        expected.update(f"{name}::{n}" for n in HOST)
    if (len(entries) != len(expected) or len(entries) != len(re.findall(r"^axiom ", text, re.M)) or
            set(dict(entries)) != expected or dict(entries).get(IMPORT) != "memchr" or
            any("rattle_shim_" not in symbol for path, symbol in entries if path != IMPORT) or
            "fn(*const u8, i32, usize) -> *mut u8" not in text or
            "basics.slice.shared_values_at" not in text or "specs.Raw" not in text):
        raise RuntimeError("unexpected foreign assumptions\n" + text)
    print(name, "verdict", sorted(expected), "tree", source, "binary", digest(binary), flush=True)
    return binary


def code_check(binary, name):
    code = disassemble(binary, name)
    adapter = disassemble(binary, "checked_search::memchr::adapter")
    if (code.count("<checked_search::memchr::adapter>") != 1 or adapter.count("<memchr>") != 1 or
            not re.search(r"\bU memchr@GLIBC_", subprocess.check_output(["nm", "-D", binary], text=True))):
        raise RuntimeError(f"expected one glibc call site in {name}\n{code}\n{adapter}")
    return code


def native_call(code):
    # LLVM can hoist the GOT lookup out of the loop or call through the
    # GOT slot directly. Either way, require the glibc versioned symbol.
    direct = re.findall(r"\bcall\s+.*<memchr@GLIBC_", code)
    targets = re.findall(r"\bmov\s+(r\w+),QWORD PTR .*<memchr@GLIBC_", code)
    indirect = [reg for reg in targets if re.search(rf"\bcall\s+{reg}$", code, re.M)]
    if len(direct) + len(indirect) != 1:
        raise RuntimeError(f"expected one glibc call site in native measurement\n{code}")


def bench(root, args, serial, symbols):
    lengths = symbol_lengths(symbols)
    print("symbol lengths", len(lengths), "median", statistics.median(lengths), "max", max(lengths),
          "ELF", digest(symbols), flush=True)
    for name, shape, repetitions in [("symbols", lengths, 12_000_000 // len(lengths)),
                                     ("archive", lengths, 6_000_000 // len(lengths)),
                                     ("large", [65535], 120_000)]:
        batch = name == "archive"
        loop = (CASES / ("bench_serial.rs" if batch else "bench.rs")).read_text()
        tables = f"const LENGTHS: &[u16] = &{shape};\nconst ROUNDS: usize = {repetitions};\n"
        common = (serial if batch else "") + tables + (CASES / "bench_main.rs").read_text()
        src = root / f"native_{name}.rs"
        src.write_text(common + "#[unsafe(no_mangle)]\n" + loop)
        rust = src.with_suffix("")
        subprocess.run([*args, "-Ctarget-cpu=x86-64-v3", "-Cpanic=abort", src, "-o", rust], check=True)
        rattle = build(root, name, common + loop)
        native_call(disassemble(rust, "measure"))
        code_check(rattle, f"{name}::measure")
        print(name, "table", sha256(tables.encode()).hexdigest(), "native", digest(rust), flush=True)
        paired_samples({"Rust": rust, "Rattle": rattle}, len(shape) * repetitions, "names")


def trace_mappings(binary, path):
    # Require the loader to take its native paths. Ask strace for complete
    # successful calls so exits from scoped workers can't split a munmap line.
    command = ["strace", "-qq", "-f", "-yy", "--status=successful",
               "-e", "trace=mmap,munmap,mprotect,clone,clone3", "-o", path, binary]
    subprocess.run(command, check=True, timeout=90)
    trace = path.read_text()
    maps = re.findall(r"mmap\(NULL, (\d+), PROT_READ, MAP_SHARED, \d+<[^>]+/(\d+)>, 0\)\s+= (0x[\da-f]+)", trace)
    expected = [4097, 65535, 65536, 65537, 1048607, 4194311]
    if [(int(index), int(size)) for size, index, _ in maps] != list(enumerate(expected, 4)):
        raise RuntimeError(f"unexpected file mappings {maps}")
    for size, _, address in maps:
        if not re.search(rf"munmap\({address}, {size}\)\s+= 0", trace):
            raise RuntimeError(f"no matching munmap at {address}, size {size}")
    guards = {int(a, 16) for a in re.findall(r"mprotect\((0x[\da-f]+), 4096, PROT_NONE\)\s+= 0", trace)}
    if not any(a + 8192 in guards for a in guards):
        raise RuntimeError("did not see a writable page between two guards")
    if "CLONE_THREAD" not in trace:
        raise RuntimeError("did not see worker creation")
    print("observed two guards, threaded reads and matching mmap/munmap sizes", expected, flush=True)


def reject(root, verify):
    mutated = root / "bad_result"
    shutil.copytree(CASES / "checked_search", mutated)
    src = mutated / "src/lib.rt"
    hit = "Some((found as usize).wrapping_sub(start as usize))"
    text = src.read_text()
    if text.count(hit) != 1:
        raise RuntimeError("cannot find the hit case")
    src.write_text(text.replace("let (start, found)", "let (_start, found)").replace(hit, "Some(0)"))
    bad = f"//{root.name}/bad_result:checked_search"
    result = bazel(bad)
    if result.returncode == 0 or not all(value in result.stdout for value in
                                         (f"Checking the theorem of {bad} failed", "bad_result/src/lib.rt:",
                                          "error: `find`", "specs.Answer")):
        raise RuntimeError("expected failure proving the position in find\n" + result.stdout)
    print("rejected returning zero for every hit even though it is in bounds", flush=True)
    prelude, _ = verify.split("fn main()")
    for name, main, error in [
        ("after_release", """let owner = open();
    let bytes = file(&owner, 8);
    assert!(finish(owner));
    assert_eq!(bytes[0], 0);""", "this is moved while it is borrowed"),
        ("after_refill", """let mut owner = open();
    let bytes = guard(&mut owner, 16, true, 1);
    let next = guard(&mut owner, 16, true, 2);
    assert_eq!(bytes[0], next[0]);""", "this is mutably borrowed while it is already borrowed"),
    ]:
        source = prelude + "fn main() {\n    " + main + "\n}\n"
        failure = (HEADER + source).splitlines().index(main.splitlines()[2]) + 1
        label = program(root, name, source, host=True)
        result = bazel(label)
        if (result.returncode == 0 or f"{name}/src/main.rt:{failure}:" not in result.stdout or
                set(re.findall("^error: (.*)$", result.stdout, re.M)) != {error}):
            raise RuntimeError(f"expected rejection of {name} at line {failure}\n{result.stdout}")
        print("rejected", name, error, flush=True)


def run(root, cargo, options):
    inputs = [ARCHIVE, REPO / "Cargo.lock", REPO / "crates/bald-input-load/src/lib.rs"]
    original = [digest(file) for file in inputs]
    before = tree_hash(CASES)
    serial = archive_reader()
    print("Bald", original, "audit", before, os.confstr("CS_GNU_LIBC_VERSION"), flush=True)
    shutil.copytree(CASES / "checked_search", root / "checked_search")
    client = serial + (CASES / "first.rt").read_text()
    smoke = build(root, "byte_app", client + (CASES / "smoke.rt").read_text())
    code = code_check(smoke, "byte_app::first")
    if re.search(r"\bcall\s+.*(alloc|panic|memcpy|memmove)", code):
        raise RuntimeError("unexpected hot path calls\n" + code)
    sample(smoke)
    args = native(root, cargo, serial)
    verify = client + (CASES / "verify.rt").read_text()
    binary = build(root, "checked_input", verify, host=True)
    for _ in range(3):
        sample(binary)
    print("matched three runs of 229376 alignment searches, 24578 guard cases and 10 file sizes", flush=True)
    if options.trace:
        trace_mappings(binary, root / "syscalls.txt")
    reject(root, verify)
    if options.bench:
        bench(root, args, serial, options.symbols or root / "libhost.so")
    if before != tree_hash(CASES) or original != [digest(file) for file in inputs] or archive_reader() != serial:
        raise RuntimeError("sources changed during audit")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bench", action="store_true", help="run alternating warm-input comparisons")
    parser.add_argument("--symbols", type=Path, help="sample lengths from this unstripped ELF with --bench")
    parser.add_argument("--trace", action="store_true", help="require observed guards, workers, maps and cleanup via strace")
    parser.add_argument("--cargo-target", type=Path, help="reuse a Cargo build directory instead of a fresh one")
    options = parser.parse_args()
    if options.symbols and not options.bench:
        parser.error("--symbols requires --bench")
    if os.uname().machine != "x86_64" or os.uname().sysname != "Linux" or not os.confstr("CS_GNU_LIBC_VERSION"):
        parser.error("requires x86-64 GNU/Linux")
    with (tempfile.TemporaryDirectory(prefix="byte_", dir=WORKSPACE) as temp,
          tempfile.TemporaryDirectory(prefix="native_") as cache):
        run(Path(temp), (options.cargo_target or Path(cache)).resolve(), options)


if __name__ == "__main__":
    main()
