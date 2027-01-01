"""Verify actual AVX2 Adler instructions in stock Rattle and retest the shard decision."""
import argparse
import json
import os
from pathlib import Path
from random import Random
import re
import shutil
import subprocess
import tempfile

import adler_check
import adler_combine
import adler_shard_cases as shard_cases
import adler_shards_source as shards
import adler_vector
import adler_vector_cases as cases
import adler_vector_source as vector
import codec_check
import measure
from measure import digest
from section_source import once
from verified import WORKSPACE, tree_hash
import zlib_release as release
import zlib_stream


CASE = Path(__file__).with_name("adler_assembly")
FUNCTION = "adler::packed::machine_block"
SYMBOL = FUNCTION + "::asm-code"


def assemble(root):
    """Extend the existing strict projection. Preserve its original helper as the reference."""
    lib = root / "adler"
    module = lib / "src/packed.rt"
    code = once(module.read_text(), "unsafe { helper_32_bytes(adler0, adler1, chunk) }",
                "accelerated(adler0, adler1, chunk)")
    wrapper = once((CASE / "Helper.rt.in").read_text(), "CONTRACT", vector.contracts()["helper_32_bytes"])
    module.write_text(code + wrapper)
    target = lib / "specs/Code.antt"
    shutil.copyfile(CASE / target.name, target)
    specs = lib / "specs/Lib.antt"
    specs.write_text("pub mod Code\npub from Code use taps as coefficients, body as in_avx2\n" + specs.read_text())
    proof = lib / "proofs/Lib.antt"
    original = proof.read_text()
    if original.count("k.helper_32_bytes-adler0.") != 2:
        raise ValueError("review vector loop contract uses")
    original = original.replace("k.helper_32_bytes-adler0.", "k.accelerated-adler0.")
    proof.write_text(vector.merge(original, CASE / "Machine.antt"))
    for file in ("Packed.antt", "Lanes.antt"):
        shutil.copyfile(CASE / file, proof.parent / file)
    return target


def machine(program):
    def body(symbol):
        return subprocess.check_output(["objdump", "-d", "--no-show-raw-insn", "--disassemble=" + symbol,
                                        program], text=True)

    if f"<{SYMBOL}>" not in body(FUNCTION):
        raise ValueError("machine block does not dispatch to the checked code")
    instructions = body(SYMBOL)
    for op in ("vpsadbw", "vpmaddubsw", "vpmaddwd", "vpaddd", "vpslld", "vextracti128"):
        if not re.search(r"\b" + op + r"\s+[^\n]*%ymm", instructions):
            raise ValueError(("missing AVX2 instruction", op))
    if not re.search(r"\bvzeroupper\s+[^\n]*\bret\b", instructions):
        raise ValueError("missing vector cleanup")
    print("checked Adler instructions in", program.name, flush=True)


def groups(n, alignment):
    """Lengths in stripes after the alignment prefix, one per machine call."""
    count = (n - min(n, (-alignment) % 32)) // 32
    limit = cases.STEP // 32
    return [min(limit, count - i) for i in range(0, count, limit)]


def trace(work, program, gdb):
    rng = Random(3939)
    rows = [(1, rng.randbytes(n), align, 1) for n in (0, 31, 32, 33, 63, 64, 5535, 5536, 5568, 11104)
            for align in (0, 1, 31)]
    rows.append((0xffffffff, bytes([255]) * (256 << 10), 13, 1))
    expected = [n for _, data, align, _ in rows for n in groups(len(data), align)]
    requests, answers = cases.data(rows)
    commands = f"""set breakpoint pending off
break *'{SYMBOL}'
commands
silent
printf "STRIPES %lu\\n", $rcx
continue
end
run
"""
    with tempfile.TemporaryDirectory(dir=work) as d:
        root = Path(d)
        (root / "requests.bin").write_bytes(requests)
        (root / "commands").write_text(commands)
        run = subprocess.run([gdb, "-nx", "-q", "-batch", "-iex", "set auto-load off",
                              "-ex", "set disable-randomization off", "-x", "commands", program],
                             cwd=root, capture_output=True, text=True, timeout=90, env=dict(os.environ, DEBUGINFOD_URLS=""))
        hits = list(map(int, re.findall(r"^STRIPES (\d+)$", run.stdout, re.M)))
        if (run.returncode or "exited normally" not in run.stdout or hits != expected
                or (root / "requests.bin").read_bytes() != requests or (root / "answers.bin").read_bytes() != answers):
            raise ValueError(("unexpected machine entries", hits, run.stdout[-300:], run.stderr[:300]))
    print("GDB checked", len(expected), "calls covering", sum(expected), "stripes", flush=True)


MUTATIONS = [
    ("vmov 4 (vaddress (at r8 0))", "vmov 4 (vaddress (at r8 1))", "access 1 0 omega"),
    ("vpsadbw 7 6 (vreg 0)", "vpsadbw 7 6 (vreg 4)", "sums = rw (same, now.nil) moved"),
    ("vpmaddubsw 6 6 (vreg 4)", "vpmaddubsw 6 4 (vreg 6)", "sums = rw (same, now.nil) moved"),
    ("vpmaddwd 6 6 (vreg 5)", "vpmaddwd 6 6 (vreg 6)", "sums = rw (same, now.nil) moved"),
    ("vpadd size32 3 3 (vreg 1)", "vpadd size32 3 3 (vreg 2)", "sums = rw (same, now.nil) moved"),
    ("add rax (imm 32)", "add rax (imm 16)", "counters = grind lengths"),
    ("vpsll size32 3 3 5", "vpsll size32 3 3 4", "run (reduced _ c kept"),
    ("vpshufd 6 1 78", "vpshufd 6 1 177", "run (reduced _ c kept"),
    ("2147975281", "2147975280", "omega (quotient (s.general rax) low"),
]


def run(report, gdb=None, bench=False):
    label, control = release.inputs(report)
    flags, src = adler_combine.source()
    if (control / "adler32/avx2.rs").read_bytes() != (src / "adler32/avx2.rs").read_bytes():
        raise ValueError("different release AVX2 source")
    inputs = (CASE, vector.CASE, adler_combine.CASE, shards.CASE)
    before = [tree_hash(folder) for folder in inputs]
    shard_driver = shards.reference().decode()
    with (tempfile.TemporaryDirectory() as d,
          tempfile.TemporaryDirectory(dir=WORKSPACE, prefix="packed_") as a,
          tempfile.TemporaryDirectory(dir=WORKSPACE, prefix="adler_asm_") as b,
          tempfile.TemporaryDirectory(dir=WORKSPACE, prefix="dynamic_") as c):
        work, base, root, raw = map(Path, (d, a, b, c))
        packed = vector.stage(base, src, label)
        decision = shards.stage(root, src, label)
        if tree_hash(root / "adler") != tree_hash(base / "adler"):
            raise ValueError("sharded and standalone proofs use different packed kernels")
        vector.driver(root)
        target = assemble(root)
        stamp = tree_hash(root), tree_hash(base)
        programs, original = adler_vector.controls(work, flags, src)
        programs["strict_avx2"] = codec_check.verify(root, target, "vectorcheck", "adler", MUTATIONS)
        machine(programs["strict_avx2"])
        programs["strict_simd"] = adler_check.verify(base, packed, "vectorcheck", "adler", [])
        programs["automatic_unproved"] = release.runtime(raw, "dynamic", original, [label], [label])
        zlib_stream.machine(programs["automatic_unproved"])
        decisions = {
            "cargo_shards": adler_check.rust(work, flags, "cargo_shards", shard_driver),
            "strict_shards": codec_check.verify(root, decision, "shardcheck", "combine", []),
        }
        machine(decisions["strict_shards"])
        binaries = programs | decisions
        hashes = {name: digest(p) for name, p in binaries.items()}
        print(json.dumps(hashes, sort_keys=True), flush=True)
        requests, expected = cases.data(cases.samples())
        print(json.dumps(cases.identity(requests, expected), sort_keys=True), flush=True)
        adler_check.execute(work, programs, requests, expected, cases.validate)
        requests, expected, stats = shard_cases.data(shard_cases.samples())
        print(json.dumps(stats, sort_keys=True), flush=True)
        adler_check.execute(work, decisions, requests, expected, shard_cases.validate)
        if gdb:
            trace(work, programs["strict_avx2"], gdb)
        if bench:
            monitor = measure.monitor(work)
            for n, count in ((256 << 10, 2048), ((16 << 20) + 9389, 32)):
                adler_vector.time_case(work, programs, monitor, n, count)
        if (stamp != (tree_hash(root), tree_hash(base)) or release.inputs(report) != (label, control)
                or [tree_hash(folder) for folder in inputs] != before or shards.reference().decode() != shard_driver
                or hashes != {name: digest(p) for name, p in binaries.items()}):
            raise ValueError("checksum sources or binaries changed")
    print("verified assembly, SIMD reference and ordered shard decision, compared unproved automatic release")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("report", type=Path, help="release reach or standalone zlib-rs probe")
    parser.add_argument("--gdb", help="count actual assembly invocations and check the vector count at entry")
    parser.add_argument("--bench", action="store_true", help="measure single-CPU throughput and maximum RSS")
    args = parser.parse_args()
    run(args.report.resolve(strict=True), args.gdb, args.bench)
