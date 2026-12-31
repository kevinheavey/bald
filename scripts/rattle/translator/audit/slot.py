"""Build and exercise the independent native Rattle function-slot proof on x86-64 Linux."""

import argparse
from hashlib import sha256
import os
from pathlib import Path
import re
import resource
import shutil
import statistics
import subprocess
import tempfile
import time

from verified import ROOT, TARGET, WORKSPACE, report, tree_hash

SLOT = ROOT / "audit/atomic_slot"
FIXTURES = ROOT / "fixtures/reach"


def build(root, mode):
    project = root / mode
    shutil.copytree(SLOT, project)
    main = project / "src/main.rt"
    src = main.read_text()
    if mode == "negative":
        if src.count("core::operations::atomic_load") != 1:
            raise RuntimeError("cannot locate the unique atomic read")
        main.write_text(src.replace("core::operations::atomic_load", "core::ptr::read"))
    elif mode == "bench":
        if src.count("fn main()") != 1:
            raise RuntimeError("cannot locate the driver")
        imports = "\nuse program::RESOLUTIONS;\nuse core::sync::atomic::Ordering;\n"
        main.write_text(src.replace("fn main()", "fn checks()") + imports + (FIXTURES / "slot_loop.rs").read_text())
    label = f"//{root.name}/{mode}:atomic_slot"
    digest = tree_hash(project)
    result = subprocess.run(
        ["bazel", "build", "--jobs=2", label], cwd=WORKSPACE,
        text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
    )
    if tree_hash(project) != digest:
        raise RuntimeError("Rattle inputs changed during the build")
    if mode == "negative":
        expected = ["/negative/proofs/Lib.antt:", "on_word C", "atomic_load acquire_release", "found 1 error"]
        if result.returncode == 0 or not all(text in result.stdout for text in expected):
            raise RuntimeError("expected the atomic proof to reject a plain read\n" + result.stdout)
        print("Rattle rejected the non-atomic read in the load proof", flush=True)
        return None
    if result.returncode:
        raise SystemExit(result.stdout)
    path = WORKSPACE / "bazel-bin" / root.name / mode / "atomic_slot"
    print(mode, "Rattle verdict passed, package", digest, "binary", sha256(path.read_bytes()).hexdigest(), flush=True)
    return path


def disassemble(binary, symbol):
    text = subprocess.check_output(
        ["objdump", "-d", "-C", "--no-show-raw-insn", "-M", "intel", "--disassemble=" + symbol, binary], text=True
    )
    if f"<{symbol}>:" not in text:
        raise RuntimeError(f"missing symbol {symbol}")
    return text.split(f"<{symbol}>:", 1)[1]


def check_word(binary):
    symbols = subprocess.check_output(["nm", "-S", binary], text=True)
    word = re.findall(r"^([0-9a-f]+) ([0-9a-f]+) D atomic_slot::SLOT$", symbols, re.M)
    if len(word) != 1 or int(word[0][0], 16) % 8 or int(word[0][1], 16) != 8:
        raise RuntimeError(f"expected one aligned static word, found {word}")


def check_machine_code(binary):
    check_word(binary)
    # Check the complete operand flow including the address of the shared word.
    # A different code generator must be reviewed before accepting new forms.
    for function, expected in {
        "read_entry": ["lea rax,SLOT", "mov rax,QWORD PTR [rax]", "ret"],
        "write_entry": ["mov rsi,rdi", "lea rdi,SLOT", "mov QWORD PTR [rdi],rsi", "ret"],
        "swap_entry": ["mov rsi,rdi", "lea rdi,SLOT", "mov rax,rsi", "xchg QWORD PTR [rdi],rax", "ret"],
    }.items():
        body = disassemble(binary, "atomic_slot::" + function)
        code = []
        for line in body.strip().splitlines():
            asm = " ".join(line.split(":", 1)[1].strip().split())
            code.append(re.sub(r"\[rip\+0x[0-9a-f]+\] # [0-9a-f]+ <atomic_slot::SLOT>$", "SLOT", asm))
        if code != expected:
            raise RuntimeError(f"unexpected {function} code {code}")
        print(function, code, flush=True)
    check_call(binary, "atomic_slot::dispatch")


def check_call(binary, symbol):
    body = disassemble(binary, symbol)
    # Permit unrelated cold panic paths. Require the hot path to load the
    # static and call indirectly. An out-of-line helper would fail this.
    hot = re.split(r"\bret\b", body, maxsplit=1)[0]
    if hot.count("SLOT>") != 1 or re.findall(r"\bcall\s+(\w+)", hot) != ["rax"]:
        raise RuntimeError(f"unexpected indirect call path in {symbol}\n{body}")
    print(symbol, "one SLOT reference and one indirect call", flush=True)


def native(root):
    units = report(ROOT / "target/reach/bald", "reach")["expected_units"]
    util = units["crossbeam_utils"]
    focus = report(ROOT / "target/focus", "focus")
    source = Path(util["source"])
    if any(focus[k] != util[k] for k in ("features", "profile", "package_id")):
        raise RuntimeError("different dependency configuration")
    if tree_hash(source.parent) != focus["original_sha256"]:
        raise RuntimeError("different native dependency source")
    args = ["rustc", "-O", "--target", TARGET]
    lib = root / "libcrossbeam_utils.rlib"
    cfg = [arg for f in util["features"] for arg in ("--cfg", f'feature="{f}"')]
    subprocess.run([*args, "--edition=2021", "--crate-type=rlib", "--crate-name", "crossbeam_utils",
                    *cfg, "--cap-lints", "allow", source, "-o", lib], check=True)
    driver = root / "native.rs"
    driver.write_text((FIXTURES / "slot_native.rs").read_text() + "#[unsafe(no_mangle)]\n" +
                      (FIXTURES / "slot_loop.rs").read_text())
    binary = root / "native"
    subprocess.run([*args, "--edition=2024", "--extern", f"crossbeam_utils={lib}", driver,
                    "-o", binary], check=True)
    print("Rust", util["package_id"], sha256(binary.read_bytes()).hexdigest(), flush=True)
    return binary


def sample(binary):
    before = resource.getrusage(resource.RUSAGE_CHILDREN)
    start = time.perf_counter_ns()
    # communicate() waits for EOF without the polling delays of wait(timeout).
    out = subprocess.run([binary], check=True, capture_output=True, timeout=15)
    elapsed = time.perf_counter_ns() - start
    after = resource.getrusage(resource.RUSAGE_CHILDREN)
    if out.stdout or out.stderr:
        raise RuntimeError(f"unexpected output {out}")
    cpu = after.ru_utime + after.ru_stime - before.ru_utime - before.ru_stime
    return elapsed, cpu * 1e9


def benchmark(root):
    programs = {"Rust": native(root), "Rattle": build(root, "bench")}
    loop = (FIXTURES / "slot_loop.rs").read_text()
    count = int(re.search(r"while i < ([0-9_]+) ", loop)[1])
    for key, name in (("Rust", "measure"), ("Rattle", "atomic_slot::measure")):
        check_call(programs[key], name)
        if hex(count) not in disassemble(programs[key], name):
            raise RuntimeError(f"cannot confirm iteration count in {key}")
    paired_samples(programs, count)


def paired_samples(programs, count, operation="timed dispatches"):
    samples = {name: [] for name in programs}
    affinity = os.sched_getaffinity(0)
    try:
        cpu = min(affinity)
        os.sched_setaffinity(0, {cpu})
        for program in programs.values():
            sample(program)
        for i in range(16):
            for key in (reversed(programs) if i % 2 else programs):
                samples[key].append(sample(programs[key]))
    finally:
        os.sched_setaffinity(0, affinity)
    print("CPU", cpu, "alternating order, 16 runs each,", count, f"{operation}/run, including startup")
    for key, values in samples.items():
        for label, readings in zip(["wall", "CPU"], zip(*values)):
            series = [v / count for v in readings]
            print(key, label, "ns/iteration", "median", round(statistics.median(series), 3),
                  "samples", " ".join(f"{v:.3f}" for v in series))
    if samples.keys() == {"Rust", "Rattle"}:
        for i, label in enumerate(("wall", "CPU")):
            ratios = [rattle[i] / rust[i] for rust, rattle in zip(samples["Rust"], samples["Rattle"], strict=True)]
            q1, median, q3 = statistics.quantiles(ratios, n=4)
            print(label, "paired Rattle/Rust quartiles", *(round(q, 3) for q in (q1, median, q3)),
                  "Rattle slower in", sum(r > 1 for r in ratios), "of", len(ratios))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bench", action="store_true", help="compare a checked hot loop with the original Rust library")
    args = parser.parse_args()
    if not (WORKSPACE / "bazel/rules.bzl").is_file() or (WORKSPACE / ".git").exists():
        raise SystemExit("use a prepared staging workspace, e.g. run ./run focus first")
    with tempfile.TemporaryDirectory(dir=WORKSPACE, prefix="slot_check_") as folder:
        root = Path(folder)
        binary = build(root, "stress")
        check_machine_code(binary)
        for _ in range(10):
            sample(binary)
        print("Resolver checks and four workers × 10,000 iterations passed ten times", flush=True)
        build(root, "negative")
        if args.bench:
            benchmark(root)


if __name__ == "__main__":
    main()
