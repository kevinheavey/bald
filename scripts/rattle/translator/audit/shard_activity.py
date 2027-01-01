"""Count overlapping jobs on translated Rayon threads, separately from timing."""
from collections import Counter
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

import shard_cases as cases
from shard_encoding import encoding

LOOP = "rayon_core::registry::main_loop"


def returns(program, symbol):
    # Break on every x86 return, relative to the symbol for PIE. A
    # tail call or a missing return must fail the balanced-event check.
    code = subprocess.check_output(["objdump", "--no-show-raw-insn", "-d", "--disassemble=" + symbol,
                                    program], text=True)
    address, = re.findall(r"^([0-9a-f]+) <" + re.escape(symbol) + r">:", code, re.M)
    exits = re.findall(r"^ *([0-9a-f]+):\s+retq?\s*$", code, re.M)
    if not exits:
        raise ValueError(("no return instruction", symbol))
    return [f"*'{symbol}'+{int(x, 16) - int(address, 16)}" for x in exits]


def overlap(events, threads, jobs):
    active, pool = set(), set()
    peak = 0
    counts = Counter()
    for event, thread in events:
        if event == "start" and thread not in pool:
            pool.add(thread)
        elif event == "enter" and thread in pool and thread not in active:
            active.add(thread)
            counts[thread] += 1
            peak = max(peak, len(active))
        elif event == "exit" and thread in active:
            active.remove(thread)
        else:
            raise ValueError(("invalid worker event", event, thread))
    if len(pool) != threads or active or sum(counts.values()) != jobs or (jobs and peak < 2):
        raise ValueError(("unexpected parallelism", pool, active, counts, peak))
    return dict(peak=peak, workers=len(pool), jobs=jobs, executed=counts)


def observe(work, gdb, program, case, symbol, jobs):
    lines = ["set print thread-events off", "set breakpoint pending off"]
    for event, places in [("start", [f"'{LOOP}'"]), ("enter", [f"'{symbol}'"]), ("exit", returns(program, symbol))]:
        for place in places:
            lines.extend([f"break {place}", "commands", "silent", f'printf "EVENT {event} %d\\n", $_thread',
                          "continue", "end"])
    lines.append("run")
    with tempfile.TemporaryDirectory(dir=work) as d:
        folder = Path(d)
        (folder / "commands").write_text("\n".join(lines) + "\n")
        request = case.request()
        (folder / "case.bin").write_bytes(request)
        run = subprocess.run([gdb, "-nx", "-q", "-batch", "-iex", "set auto-load off",
                              "-ex", "set disable-randomization off", "-x", "commands", program],
                             cwd=folder, capture_output=True, text=True, timeout=120,
                             env=dict(os.environ, DEBUGINFOD_URLS=""))
        if (run.returncode or "exited normally" not in run.stdout or (folder / "case.bin").read_bytes() != request
                or "not defined" in run.stderr):
            raise ValueError(("worker trace", case.name, run.returncode, run.stdout[-400:], run.stderr[:400]))
        events = re.findall(r"^EVENT (\w+) (\d+)$", run.stdout, re.M)
        stats = overlap(events, case.threads, jobs)
        case.validate((folder / "reply.bin").read_bytes(), (folder / "bytes.bin").read_bytes())
    print(json.dumps(dict(trace=case.name, function=symbol, **stats), sort_keys=True), flush=True)


def trace(work, gdb, guest, encoder, frames):
    plain = cases.sample(cases.MINIMUM + 9389)
    jobs = (len(plain) + cases.SHARD - 1) // cases.SHARD
    zlib, _, parts = cases.encoded(encoder, work, plain, frames)
    for codec, stream, decode, encode in [
        (1, zlib, "deflate_piece", "raw_deflate_into"),
        (2, b"".join(parts), "sharded_zstd::closure-1::Fn::call", "compress_frame"),
    ]:
        for width in [1, 4]:
            case = cases.Case(f"worker-decode-{codec}-{width}", 0, codec, len(plain), stream, plain, threads=width)
            observe(work, gdb, guest, case, "parcodec::" + decode, jobs if width == 4 else 0)
        case = encoding(f"worker-encode-{codec}", codec, plain, stream, int(codec == 1), 4)
        observe(work, gdb, guest, case, "parcodec::output::" + encode, jobs)
