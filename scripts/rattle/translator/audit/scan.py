"""Exercise the hand-written Rattle scan with and without Bald's CPU policy."""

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

from slot import FIXTURES, SLOT, check_call, check_word, disassemble, paired_samples
from verified import ROOT, TARGET, WORKSPACE, tree_hash

REPO = ROOT.parents[2]
SCAN = ROOT / "audit/nul_scan"
INPUT = REPO / "crates/bald-input-name/src/lib.rs"
GATE = "atomic_slot::program::use_wide_vectors"


def native(root):
    # Get the real release artifacts from Cargo, including its build-script cfgs.
    built = subprocess.check_output(
        ["cargo", "build", "--locked", "--release", "--lib", "-p", "bald-input-name",
         "--target", TARGET, "--target-dir", root / "cargo", "-j2", "--message-format=json"],
        cwd=REPO, text=True,
    )
    libs = {}
    for line in built.splitlines():
        msg = json.loads(line)
        if msg["reason"] != "compiler-artifact":
            continue
        for item in msg["filenames"]:
            file = Path(item)
            if file.suffix == ".rlib":
                libs.setdefault(msg["target"]["name"], set()).add(file)
    args = ["rustc", "--edition=2024", "--target", TARGET, "-O", "-Cpanic=abort", "-Clto=thin",
            "-Ccodegen-units=1"]
    for directory in sorted({p.parent for files in libs.values() for p in files}):
        args.extend(["-L", f"dependency={directory}"])
    for name in ("bald_input_name", "bald_x86_features", "fearless_simd"):
        lib, = libs[name]
        args.extend(["--extern", f"{name}={lib}"])
    shim = root / "libpolicy.so"
    subprocess.run([*args, "--crate-type", "cdylib", SCAN / "policy.rs", "-o", shim], check=True)
    exports = subprocess.check_output(["nm", "-D", "--defined-only", shim], text=True)
    if [line.split()[-1] for line in exports.splitlines()] != ["use_wide_vectors"]:
        raise RuntimeError(f"unexpected policy exports {exports}")
    print("CPU policy", sha256(shim.read_bytes()).hexdigest(), flush=True)
    return args


def rust_driver(root, args, cases, bench=False):
    stem = "native_loop" if bench else "native_cases"
    src = root / (stem + ".rs")
    binary = root / stem
    driver = "use bald_input_name::{c_str, find_nul};\n"
    if bench:
        driver = "use bald_input_name::c_str;\n#[unsafe(no_mangle)]\n"
        main = "fn main() { exercise(); }\n"
    else:
        driver += (SCAN / "policy.rs").read_text()
        main = 'fn main() { exercise(); println!("{}", if use_wide_vectors() == 1 { 32 } else { 16 }); }\n'
    src.write_text(driver + cases + main)
    subprocess.run([*args, src, "-o", binary], check=True)
    print(stem, sha256(binary.read_bytes()).hexdigest(), flush=True)
    return binary


def client():
    # Carry the original API bodies, including the checked slice operation,
    # straight across. The indirect call has no postcondition on the index.
    src = INPUT.read_text()
    predicate = "bald_x86_features::has_avx2() && fearless_simd::Level::new().as_avx2().is_some()"
    if src.count(f"if {predicate} {{") != 1 or f"u32::from({predicate})" not in (SCAN / "policy.rs").read_text():
        raise RuntimeError("the resolver predicate must be reviewed again")
    first = src.index("#[inline]\npub fn find_nul")
    api = src[first:src.index("/// Multiplier for the deterministic", first)]
    if api.count("pub fn ") != 2 or "pub fn c_str(" not in api:
        raise RuntimeError("unexpected public API")
    return "use super::nul_len;\n" + api


def build(root, mode, api, cases):
    platform = mode != "closed"
    project = root / mode
    shutil.copytree(SLOT, project)
    source = project / "src/program.rt"
    blocks = ("program", "platform" if platform else "fixed", "bench" if mode == "loop" else "check")
    source.write_text("\n".join((SCAN / f"{part}.rt").read_text() for part in blocks))
    source.with_suffix("").mkdir()
    (project / "src/program/api.rs").write_text(api + cases)
    cc = extra = ""
    if platform:
        shutil.copyfile(root / "libpolicy.so", project / "libpolicy.so")
        cc = ('load("@rules_cc//cc:cc_import.bzl", "cc_import")\n'
              'cc_import(name = "policy", shared_library = "libpolicy.so")\n')
        extra = f'    cc_deps = [":policy"],\n    axioms = ["{GATE}"],\n'
    (project / "BUILD.bazel").write_text(f'''load("//bazel:rules.bzl", "rattle_binary")
{cc}
rattle_binary(
    name = "atomic_slot",
    deps = ["//library/std", "//{root.name}/vector_scan:vector_scan"],
    const_eval = True,
    debug_assertions = False,
    o3 = True,
{extra})
''')
    digest = tree_hash(project)
    lib = root / "vector_scan"
    result = subprocess.run(
        ["bazel", "build", "--jobs=2", f"//{root.name}/{mode}:atomic_slot"], cwd=WORKSPACE,
        text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
    )
    if result.returncode:
        raise SystemExit(result.stdout)
    if tree_hash(project) != digest or tree_hash(lib) != tree_hash(SCAN / "vector_scan"):
        raise RuntimeError("Rattle sources changed during the build")
    binary = WORKSPACE / "bazel-bin" / root.name / mode / "atomic_slot"
    axioms = binary.with_suffix(".verdict.axioms")
    if not binary.with_suffix(".verdict").is_file() or axioms.exists() != platform:
        raise RuntimeError(f"unexpected verdict files for {mode}")
    if platform:
        text = axioms.read_text()
        if (re.findall(r"^axiom (.+)$", text, re.M) != [f"{GATE}, of the symbol `use_wide_vectors`"]
                or "safe fn use_wide_vectors() -> u32;" not in text):
            raise RuntimeError("unexpected axioms\n" + text)
    check_word(binary)
    vectors(binary)
    print(mode, "verdict passed, additional axioms", [GATE] if platform else [],
          "package", digest, "binary", sha256(binary.read_bytes()).hexdigest(), flush=True)
    return binary


def vectors(binary, rust=False):
    names = (["bald_input_name::nul_len_sse2", "bald_input_name::nul_len_avx2"] if rust
             else ["vector_scan::narrow", "vector_scan::wide"])
    for name, widths in zip(names, [{"xmm"}, {"xmm", "ymm"}]):
        code = disassemble(binary, name)
        ops = ["v?pcmpeqb", "v?pmovmskb"] if rust else ["vmovups", "vpcmpeqb", "vpmovmskb"]
        for op in ops:
            observed = set(re.findall(rf"\b{op}\s+[^\n]*?([xyz]mm)\d", code))
            if observed != widths:
                raise RuntimeError(f"unexpected {op} widths in {name}: {observed}")
        if "tzcnt " not in code or re.search(r"\bcall\b", code):
            raise RuntimeError(f"expected inlined scan in {name}\n{code}")


def reject_wrong_byte(root):
    # Still a safe scan with exactly the same loop bounds. Only the statement
    # about which bytes set mask bits should be false.
    project = root / "wrong_mask"
    shutil.copytree(root / "vector_scan", project)
    path = project / "src/lib.rt"
    src = path.read_text()
    if src.count("splat(0u8)") != 1:
        raise RuntimeError("missing unique zero comparison")
    path.write_text(src.replace("splat(0u8)", "splat(1u8)"))
    label = f"//{root.name}/wrong_mask:vector_scan"
    result = subprocess.run(
        ["bazel", "build", "--jobs=2", label], cwd=WORKSPACE, text=True,
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
    )
    expected = [f"Checking the theorem of {label} failed", "wrong_mask/proofs/Lib.antt:",
                "get_or it.splat.result", "get_or it.args.s.now", "found 1 error"]
    if result.returncode == 0 or not all(part in result.stdout for part in expected):
        raise RuntimeError("expected a failed proof of the byte comparison\n" + result.stdout)
    print("Rattle rejected a bounds-preserving change to scan for byte 1", flush=True)


def timed_calls(rust, rattle):
    vectors(rust, rust=True)
    symbol = "atomic_slot::program::api::measure"
    check_call(rattle, symbol)
    for binary, name in [(rust, "measure"), (rattle, symbol)]:
        code = disassemble(binary, name)
        if (len(re.findall(r"\bcall\s+rax\b", code)) != 1 or
                not re.search(r"\bcall\s+rax\s+[0-9a-f]+:\s+cmp\s+rax,\w+\s+[0-9a-f]+:\s+j(a|be)\b", code)):
            raise RuntimeError(f"expected one indirect scan followed by the bounds check in {name}\n{code}")
    print("Both timed loops have one indirect call site followed by a bounds check", flush=True)


def symbol_lengths(elf):
    rows = subprocess.check_output(["nm", "--no-demangle", "--defined-only", "--no-sort", elf])
    lengths = [len(row.split(None, 2)[2]) for row in rows.splitlines() if len(row.split(None, 2)) == 3]
    n = min(1024, len(lengths))
    subset = [lengths[i * len(lengths) // n] for i in range(n)]
    if n < 128 or max(subset) > 65535:
        raise RuntimeError("need an unstripped ELF file with at least 128 ordinary symbols")
    return subset


def workload(elf):
    subset = symbol_lengths(elf)
    n = len(subset)
    rounds = 12_000_000 // n
    data = f"const LENGTHS: &[u16] = &{subset};\nconst ROUNDS: usize = {rounds};\n"
    print("Symbol lengths", n, "from", elf, "median", statistics.median(subset), "max", max(subset),
          "table", sha256(data.encode()).hexdigest(), flush=True)
    return (FIXTURES / "scan_loop.rs").read_text() + data, n * rounds


def run(root, bench, symbols):
    api = client()
    initial = sha256(INPUT.read_bytes()).hexdigest()
    cases = (FIXTURES / "scan_cases.rs").read_text()
    shutil.copytree(SCAN / "vector_scan", root / "vector_scan")
    args = native(root)
    rust = rust_driver(root, args, cases)
    closed = build(root, "closed", api, cases)
    reject_wrong_byte(root)
    ffi = build(root, "platform", api, cases)
    for mask, width in [(False, 32), (True, 16)]:
        env = os.environ.copy()
        if mask:
            env["GLIBC_TUNABLES"] = "glibc.cpu.hwcaps=-AVX2"
        actual = subprocess.check_output([rust], env=env, timeout=30)
        if actual != f"{width}\n".encode():
            raise RuntimeError(f"cannot exercise width {width} with the current host and CPU policy")
        for binary, expect in ((closed, 32), (ffi, width)):
            test = subprocess.run([binary], env=env, capture_output=True, timeout=30)
            if test.returncode != expect or test.stdout or test.stderr:
                raise RuntimeError(f"expected {expect} after all checks, got {test}")
        print("Rust and platform Rattle selected", width, "bytes, closed Rattle selected 32, both paths passed",
              flush=True)
    if bench:
        loop, count = workload(symbols or rust)
        native_loop = rust_driver(root, args, loop, True)
        rattle_loop = build(root, "loop", api, loop)
        timed_calls(native_loop, rattle_loop)
        paired_samples({"Rust": native_loop, "Rattle": rattle_loop}, count)
    if sha256(INPUT.read_bytes()).hexdigest() != initial:
        raise RuntimeError("Bald input changed during audit")
    print("bald-input-name lib.rs", initial)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bench", action="store_true", help="time scans using a sample of ELF symbol lengths")
    parser.add_argument("--symbols", type=Path, help="unstripped ELF to sample (default: release Rust control)")
    args = parser.parse_args()
    if args.symbols and not args.bench:
        parser.error("--symbols requires --bench")
    if not (WORKSPACE / "bazel/rules.bzl").is_file() or (WORKSPACE / ".git").exists():
        raise SystemExit("use a prepared staging workspace, e.g. run ./run focus first")
    loader = subprocess.check_output(["/lib64/ld-linux-x86-64.so.2", "--help"], text=True,
                                     env=dict(os.environ, LC_ALL="C"))
    if "x86-64-v3 (supported, searched)" not in loader:
        raise SystemExit("this Rattle target requires an x86-64-v3 host")
    with tempfile.TemporaryDirectory(dir=WORKSPACE, prefix="scan_check_") as folder:
        run(Path(folder), args.bench, args.symbols)


if __name__ == "__main__":
    main()
