"""Observe the concrete partial, exact and fast match branches without instrumenting the guest."""
from collections import Counter
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

import adler_assembly
from deflate_cases import validate
import miniz_cases as samples


def machine(app):
    adler_assembly.machine(app)
    symbol = "miniz_oxide::deflate::core::impl-CompressorOxide::new"
    body = subprocess.check_output(["objdump", "-d", "--no-show-raw-insn", "--disassemble=" + symbol,
                                    app], text=True)
    # Preserve the three zeroed heap allocations. A by-value large array
    # instead can add a 64 KiB temporary to the encoder's stack frame.
    if (body.count("<std::vec::reusing::from_zero#") != 3
            or any(int(n, 16) >= 65536 for n in re.findall(r"sub\s+\$0x([0-9a-f]+),%rsp", body))):
        raise ValueError("review generated miniz dictionary allocations")


def run(work, program, debugger):
    cases = list(samples.path_cases())
    requests = b"".join(c.request() for c in cases)
    targets = {
        "piece": ("combine::deflate_piece", []),
        "match": ("miniz_oxide::inflate::matched::apply_match", ["$rcx", "$r8"]),
        "transfer": ("miniz_oxide::inflate::matched::transfer", ["$rcx - $rdx", "$r8"]),
        "checksum": ("adler::packed::adler32_avx2_help", ["(unsigned long)$rsi & 31", "$rdx"]),
        "packed": (adler_assembly.SYMBOL, ["$rcx"]),
    }
    hits, response = observe(work, program, debugger, requests, targets)
    validate(cases, response)
    check_paths(hits)
    print(json.dumps(dict(hits=Counter(h.split()[0] for h in hits))), flush=True)
    return hits


def observe(work, program, debugger, requests, targets, *, pool_case=None, offsets=None):
    commands = ["set breakpoint pending off", "set pagination off"]
    for key, (symbol, registers) in targets.items():
        fmt = " %lu" * len(registers)
        args = "".join(", " + register for register in registers)
        extra = f"+{offsets[key]}" if offsets and key in offsets else ""
        commands.extend([f"break *'{symbol}'{extra}", "commands", "silent", f'printf "HIT {key}{fmt}\\n"{args}',
                         "continue", "end"])
    with tempfile.TemporaryDirectory(dir=work) as tmp:
        root = Path(tmp)
        request = root / ("case.bin" if pool_case else "requests.bin")
        request.write_bytes(requests)
        (root / "script").write_text("\n".join([*commands, "run", ""]))
        result = subprocess.run([debugger, "-nx", "-batch", "-iex", "set auto-load off",
                                 "-ex", "set disable-randomization off", "-x", "script", program], cwd=root, capture_output=True, timeout=120,
                                env=dict(os.environ, DEBUGINFOD_URLS=""))
        if (result.returncode or b"exited normally" not in result.stdout
                or request.read_bytes() != requests or b"not defined" in result.stderr):
            raise ValueError(("debugger failed", result.stderr[:1000]))
        if pool_case:
            answer = (root / "reply.bin").read_bytes(), (root / "bytes.bin").read_bytes()
            pool_case.validate(*answer)
        else:
            answer = (root / "answers.bin").read_bytes()
    hits = [line[4:] for line in result.stdout.decode().splitlines() if line.startswith("HIT ")]
    return hits, answer


def check_paths(hits):
    it = iter(hits)

    def expect(line):
        got = next(it, None)
        if got != line:
            raise ValueError(("different match trace", line, got))

    for distance, n, left in samples.paths():
        expect("piece")
        # With a 258-byte match and zero or one following byte, the
        # input is too short to use the fast decoder. The slow path
        # compares the *absolute* match end with the remaining room.
        fast = left >= 259 and left - n >= 14
        if fast or distance + n <= left:
            expect(f"match {distance} {n}")
            if n > 3 and distance < n:
                expect(f"transfer {distance} {n}")
        else:
            expect(f"transfer {distance} {n}")
        key, alignment, length = next(it, "").split()
        if key != "checksum" or int(length) != distance + left or not 0 <= int(alignment) <= 31:
            raise ValueError("wrong checksum destination")
        for width in adler_assembly.groups(int(length), int(alignment)):
            expect(f"packed {width}")
    if next(it, None) is not None:
        raise ValueError("extra decoder calls")
