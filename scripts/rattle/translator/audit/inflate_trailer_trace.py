"""Trace the actual AVX2 calls when Check and the history window share a checksum."""
from collections import Counter
import os
from pathlib import Path
import subprocess
import tempfile
import zlib

import adler_assembly
import inflate_trailer_cases as cases


def calls(items, strict):
    for item in items:
        size = 1 << item.bits
        _, end, _ = item.schedule[0]
        complete = end >= item.start + 4
        if strict and complete:
            continue
        seed, head = 1, 0
        chunks = [*item.history, item.data]
        for i, chunk in enumerate(chunks):
            if i == len(item.history) and complete:
                # Check itself verified the whole tail. The epilogue owes
                # no more bytes, even on "incorrect data check".
                pos = len(chunk)
            elif len(chunk) >= size:
                pos = len(chunk) - size
            else:
                pos = min(len(chunk), size - head)
            for part in (chunk[:pos], chunk[pos:]):
                # Ignore calls on empty slices. A compiler can elide them.
                if part and (not strict or i == len(item.history)):
                    yield seed, len(part)
                seed = zlib.adler32(part, seed)
            head = 0 if len(chunk) >= size else (head + len(chunk)) % size


def hits(folder, debugger, program, symbol, request, answer, strict):
    commands = ["set breakpoint pending off", "set pagination off", f"break *'{symbol}'",
                "commands", "silent", "if $rdx != 0",
                'printf "HIT adler %u %lu %lu\\n", $edi, $rdx, (unsigned long)$rsi & 31',
                "end", "continue", "end"]
    if strict:
        commands.extend([f"break *'{adler_assembly.SYMBOL}'", "commands", "silent",
                         'printf "HIT stripes %lu\\n", $rcx', "continue", "end"])
    with tempfile.TemporaryDirectory(dir=folder) as d:
        p = Path(d)
        (p / "commands").write_text("\n".join([*commands, "run", ""]))
        (p / "requests.bin").write_bytes(request)
        result = subprocess.run([debugger, "-nx", "-batch", "-iex", "set auto-load off", "-ex",
                                 "set disable-randomization off", "-x", "commands", program],
                                cwd=p, capture_output=True, text=True, timeout=120,
                                env=dict(os.environ, DEBUGINFOD_URLS=""))
        if (result.returncode or "exited normally" not in result.stdout or "not defined" in result.stderr
                or (p / "requests.bin").read_bytes() != request or (p / "answers.bin").read_bytes() != answer):
            raise ValueError(("debugger failed", program, result.stdout[-400:], result.stderr[:400]))
    return [line[4:] for line in result.stdout.splitlines() if line.startswith("HIT ")]


def validate(items, events, strict):
    steps = iter(events)
    for expected in calls(items, strict):
        op, seed, size, align = next(steps, "").split()
        if op != "adler" or (int(seed), int(size)) != expected or not 0 <= int(align) < 32:
            raise ValueError(("wrong checksum call", seed, size, expected))
        if strict:
            for n in adler_assembly.groups(int(size), int(align)):
                if next(steps, None) != f"stripes {n}":
                    raise ValueError(("wrong number of stripes", n))
    if next(steps, None) is not None:
        raise ValueError("unexpected additional checksum calls")


def trace(folder, debugger, programs):
    chosen = [item for item in cases.sizes() if len(item.data) in (31, 5553, 32768, 262144)]
    chosen.extend(item for item in cases.resumed() if item.bits == 12 and item.schedule[0][1] >= item.start + 2)
    request, answer, query, verdict, _ = cases.matrix(chosen)
    for name, symbol in (("rust_original", "zlib_rs::adler32::avx2::adler32_avx2_help"),
                         ("raw_unproved", "zlib_rs::adler32::avx2::adler32_avx2"),
                         ("strict", "adler::packed::adler32_avx2_help")):
        strict = name == "strict"
        data, expected = (query, verdict) if strict else (request, answer)
        events = hits(folder, debugger, programs[name], symbol, data, expected, strict)
        validate(chosen, events, strict)
        print(name, "GDB nonempty calls", dict(Counter(e.split()[0] for e in events)), flush=True)
