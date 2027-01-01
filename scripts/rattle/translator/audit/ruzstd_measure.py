"""Trace the checked Zstd guest and time the same DWARF as the raw release experiment."""
from collections import Counter
import json
import os
from pathlib import Path
from statistics import median
import subprocess
import tempfile

import dwarf_cases as cases
import measure
import ruzstd_bench as bench
import ruzstd_steps as steps
from ruzstd_strict import COPY, HASH


def trace(work, gdb, program):
    targets = {
        "sum": HASH,
        "repeat": "ruzstd::decoding::decode_buffer::impl-DecodeBuffer::repeat",
        "copy": COPY,
        "grow": "ruzstd::decoding::ringbuffer::impl-RingBuffer::reserve_amortized",
    }
    lines = ["set print thread-events off", "set breakpoint pending off"]
    for key, symbol in targets.items():
        lines.extend([f"break '{symbol}'", "commands", "silent", f'printf "HIT {key}\\n"', "continue", "end"])
    lines.append("run")
    data = b"for the content checksum!" * 200
    wire = cases.frame(data)
    for name, payload, expected, count, writes in (
        ("both", wire * 2, data * 2, 2, 2), ("first", cases.flip(wire) + wire, None, 1, 1),
        ("second", wire + cases.flip(wire), None, 2, 2), ("truncated", wire[:-1], None, 1, 0),
    ):
        item = (name, 7, len(data) * (2 if name != "truncated" else 1), payload, expected)
        with tempfile.TemporaryDirectory(dir=work) as d:
            path = Path(d)
            request = steps.complete_requests([item])
            (path / "requests.bin").write_bytes(request)
            (path / "commands").write_text("\n".join(lines) + "\n")
            run = subprocess.run([gdb, "-nx", "-batch", "-ex", "set disable-randomization off", "-x", "commands",
                                  program], cwd=path, capture_output=True, timeout=120,
                                 env=dict(os.environ, DEBUGINFOD_URLS=""))
            hits = Counter(line[4:] for line in run.stdout.decode().splitlines() if line.startswith("HIT "))
            if (run.returncode or b"exited normally" not in run.stdout or (path / "requests.bin").read_bytes() != request
                    or hits != Counter(sum=writes, repeat=count, copy=199 * count, grow=2 * count)
                    or b"not defined" in run.stderr or b"Breakpoint 4 " not in run.stdout):
                raise ValueError((name, "unexpected checked decoder path", hits, run.stderr[:300]))
            steps.inspect_complete([item], (path / "answers.bin").read_bytes())
            print(json.dumps(dict(trace=name, counts=hits)), flush=True)


def throughput(work, programs):
    tool = measure.monitor(work)
    data = bench.corpus(work)
    source = work / "input.zst"
    target = work / "output.bin"
    prior = os.sched_getaffinity(0)
    cpu = min(prior)
    names = list(programs)
    try:
        os.sched_setaffinity(0, [cpu])
        for mode, size, rounds in bench.CASES:
            plain = data[:size]
            step = size if mode else 1 << 18
            encoded = b"".join(bench.frame(plain[i:i + step]) for i in range(0, size, step))
            source.write_bytes(encoded)
            target.write_bytes(plain)
            args = [str(mode), str(rounds), source, target]
            result = sum(plain[(i * 131071 + 3) % size] for i in range(rounds))
            stats = {k: [] for k in names}
            for i in range(-1, 2 * len(names)):
                offset = i % len(names)
                order = names[offset:] + names[:offset]
                if i // len(names) % 2:
                    order.reverse()
                for name in order:
                    run, info = measure.sample(tool, [programs[name], *args], cwd=work, env=None)
                    if (run.returncode or run.stderr or run.stdout != f"{result}\n".encode()
                            or min(info["wall_ns"], info["cpu_ns"], info["peak_kib"]) <= 0
                            or source.read_bytes() != encoded or target.read_bytes() != plain):
                        raise ValueError((name, "failed timed trial", size, mode))
                    if i >= 0:
                        stats[name].append(info)
            summary = {name: dict(mib_s=round(size * rounds * 1e9 / (1 << 20) / median(r["wall_ns"] for r in rows), 2),
                                  max_peak_kib=max(r["peak_kib"] for r in rows))
                       for name, rows in stats.items()}
            print(json.dumps(dict(mode=mode, cpu=cpu, size=size, rounds=rounds, summary=summary, trials=stats)),
                  flush=True)
    finally:
        os.sched_setaffinity(0, prior)
