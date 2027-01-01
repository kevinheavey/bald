"""Observe all three word refills separately in optimized x86-64-v3 builds."""
import os
from pathlib import Path
import re
import subprocess
import tempfile

import inflate_payload_cases as cases
from inflate_sweep_inputs import DEEP_LIT, DEEP_DIST, thresholds


def loads(program, symbol, count):
    asm = subprocess.check_output(
        ["objdump", "-C", "-d", "--no-show-raw-insn", "--disassemble=" + symbol, program], text=True)
    start, = re.findall(r"^([0-9a-f]+) <" + re.escape(symbol) + r">:$", asm, re.M)
    # Low code mask shifts have register sources. The speculative refill
    # uses an unaligned memory source and x86 BMI2 SHLX.
    offsets = [int(pc, 16) - int(start, 16) for pc in re.findall(
        r"^\s*([0-9a-f]+):\s+shlx\s+%\w+,(?:0x0)?\(%r", asm, re.M)]
    if len(offsets) != count or min(offsets) <= 0:
        raise ValueError(("review speculative loads", symbol, offsets))
    return [(symbol, offset) for offset in offsets]


def observe(gdb, work, program, sites, request, expected):
    cmds = ["set breakpoint pending off", "starti", "set language c"]
    for i, (name, n) in enumerate(sites):
        cmds += [f"break *((unsigned long)&'{name}' + {n})", "commands", "silent",
                 f'printf "LOAD {i}\\n"', "continue", "end"]
    cmds.append("continue")
    with tempfile.TemporaryDirectory(dir=work) as tmp:
        cwd = Path(tmp)
        (cwd / "requests.bin").write_bytes(request)
        (cwd / "commands").write_text("\n".join(cmds) + "\n")
        run = subprocess.run([gdb, "-nx", "-q", "-batch", "-iex", "set auto-load off",
                              "-ex", "set disable-randomization off", "-x", "commands", program],
                             cwd=cwd, capture_output=True, text=True, timeout=90,
                             env=dict(os.environ, DEBUGINFOD_URLS=""))
        if (run.returncode or "exited normally" not in run.stdout
                or (cwd / "requests.bin").read_bytes() != request or (cwd / "answers.bin").read_bytes() != expected):
            raise ValueError(("cannot trace", program, run.stdout[-450:], run.stderr[:400]))
        return [int(i) for i in re.findall(r"^LOAD (\d+)$", run.stdout, re.M)]


def trace(gdb, work, programs):
    request, expected, stats = cases.group(DEEP_LIT, DEEP_DIST, thresholds())
    target = [stats[k] for k in ("fast", "rounds", "refill")]
    if target != [64, 96, 32]:
        raise ValueError("changed refill workload")
    order = [op for _ in range(16) for op in (0, 1, 0, 1, 0, 1, 1, 2, 0, 1, 1, 2)]
    for name, path in programs.items():
        if name == "strict":
            # The initial conditional appears once in the single-batch
            # probe and once in the multi-batch probe. Only the latter runs.
            points = loads(path, "inflate_bits::payload", 2) + loads(path, "inflate_bits::step", 2)
        else:
            points = loads(path, "zlib_rs::inflate::inflate_fast_help_avx2", 3)
        hits = observe(gdb, work, path, points, request, expected)
        if name == "strict":
            if (0 in hits) == (1 in hits):
                raise ValueError("expected exactly one initial preload site")
            hits = [max(0, i - 1) for i in hits]
        counts = [hits.count(i) for i in range(3)]
        print(name, "refills", counts, flush=True)
        if counts != target or hits != order:
            raise ValueError(("different refill schedule", name, counts, target))
