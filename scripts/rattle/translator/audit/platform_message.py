"""Check real plugin messages through a specialized SysV variadic import."""
import argparse
from hashlib import sha256
import os
from pathlib import Path
import re
import subprocess
import tempfile

import gnu_boundary
from measure import digest, measure
from slot import disassemble
from verified import WORKSPACE, tree_hash

REQUEST = "bald-lto-abi"
LIBRARY = "bald_lto_abi"
PROGRAM = "platform_message"
WIDTHS = [1, 15, 254, 255, 256, 257, 258, 511, 512, 4096, 65535]


def validated(run):
    expected, stub, translated, runtime, interface = gnu_boundary.validated(run, REQUEST)
    unit = expected[LIBRARY]
    if (unit["classification"] != "identity" or unit["transformations"]
            or tree_hash(translated / "src") != unit["original_sha256"]
            or digest(translated / "src/lib.rs") != "4f304e05a06d385e026309a5709453d703e9acf4a3c4b915850c706fc8a6b883"):
        raise ValueError("review changed plugin ABI")
    fixed = 'unsafe extern "C" { pub fn snprintf(v0: *mut i8, v1: usize, v2: *const i8, '
    end = ") -> i32; }"
    declaration = {
        "item": fixed + ", ".join(f"v{i}: usize" for i in range(3, 11)) + end,
        "modules": ["unix"],
        "symbol": {"ifunc": False, "weak": True, "version": "GLIBC_2.2.5"},
        "variadic": {"fixed": 3, "promoted": ["usize"] * 8, "rust_item": fixed + "..." + end},
    }
    if interface["declarations"] != {"snprintf": declaration}:
        raise ValueError("expected one snprintf shape")
    checks = r"""
#include <stdint.h>
#include <stdio.h>
_Static_assert(_Generic(&snprintf, int (*)(char *, size_t, const char *, ...): 1, default: 0), "snprintf");
_Static_assert(_Generic((uintptr_t)0, unsigned long: 1, default: 0), "word width");
_Static_assert(((char) -1) < 0 && sizeof(unsigned long) == 8, "SysV LP64");
"""
    subprocess.run(["cc", "-std=c11", "-Wall", "-Werror", "-fsyntax-only", "-xc", "-"],
                   check=True, input=checks.encode())
    return expected, stub, translated, runtime


def adapter(binary):
    body = disassemble(binary, "bald_lto_abi::format_message")
    name = "libc::unix::snprintf::adapter"
    code = " ".join(disassemble(binary, name).split())
    jump = " ".join(disassemble(binary, "snprintf").split())
    if (body.count(f"<{name}>") != 1 or code.count("<snprintf>") != 1
            or not re.search(r"mov eax,0x8 [0-9a-f]+: jmp r11$", jump)):
        raise ValueError("review SysV adapter, including the vector register bound")
    # The first three words follow the fixed arguments in registers. The
    # other five go onto the stack. Check the transfer in the Rattle adapter.
    before = code.split("<snprintf>")[0]
    for i in range(5):
        offset = f"+{i * 8:#x}" if i else ""
        move = rf"mov rax,QWORD PTR \[r10{re.escape(offset)}\] [0-9a-f]+: mov QWORD PTR \[rsp{re.escape(offset)}\],rax"
        if len(re.findall(move, before)) != 1:
            raise ValueError("review stack argument " + str(i))
    print("checked five stack words and SysV vector-register bound", flush=True)


def message(n):
    return f"{n}/{2**64 - 1 - n:016x}/{n ^ (1 << 63)}/{n+10}/{n+11}/{n+12}/{n+13}/{n+14}/%"


def attempts(scratch, programs, rounds, total, lines):
    # Run the actual timed loops with a separate counting build of the
    # import. Keep it out of every timing and direct libc comparison.
    watcher = scratch / "attempts.so"
    subprocess.run(["cc", "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", "-fPIC", "-shared",
                    Path(__file__).with_suffix(".c"), "-o", watcher], check=True)
    for name, program in programs.items():
        for mode, fail, calls, length in (
                ([str(rounds)], "", b"S" * rounds, total),
                (["5000", "long"], "", b"LR" * 5000, 4096 * 5000),
                (["7", "long"], "L", b"L" * 7, len("%04096lu") * 7),
                (["9", "long"], "R", b"LR" * 9, len("%04096lu") * 9)):
            env = dict(os.environ, LD_PRELOAD=str(watcher), MESSAGE_TEST_FAIL=fail)
            result = subprocess.run([program, *mode], env=env, capture_output=True, timeout=30)
            if result.returncode or result.stdout != f"{length}\n".encode() or result.stderr != calls:
                raise ValueError((name, mode, fail, len(result.stderr), result.stderr[:80], result.stdout[:80]))
        # Verify the fallback *contents*, too. On either error, preserve
        # the literal format, including % signs. Check the surrounding
        # successful calls in the same process for stale buffer contents.
        for fail in ("S", "L", "R"):
            expected = lines.copy()
            if fail == "S":
                expected[2:1026] = ["%lu/%016lx/%lu/%lu/%lu/%lu/%lu/%lu/%%"] * 1024
            else:
                expected[1026 + WIDTHS.index(4096)] = "%04096lu"
            calls = b"S" * 1024 + (b"L" if fail == "L" else b"LR")
            env = dict(os.environ, LD_PRELOAD=str(watcher), MESSAGE_TEST_FAIL=fail)
            result = subprocess.run([program], env=env, capture_output=True, timeout=30)
            output = ("\n".join(expected) + "\n").encode()
            if result.returncode or result.stdout != output or result.stderr != calls:
                raise ValueError((name, "fallback contents", fail, len(result.stderr), result.stderr[-30:],
                                  len(result.stdout), result.stdout[:80]))
    print("checked formatter call counts, retries and error paths on each binary", flush=True)


def test(run):
    if any(os.getenv(k) for k in ("LD_AUDIT", "LD_PRELOAD")):
        raise ValueError("need a clean dynamic loader environment")
    expected, stub, translated, runtime = validated(run)
    client = Path(__file__).with_suffix(".rs").read_bytes()
    lines = ["", "linker: 100%", *(message(n) for n in range(1024)), *("7".zfill(w) for w in WIDTHS)]
    reference = ("\n".join(lines) + "\n").encode()
    print("driver", sha256(client).hexdigest(), "messages", len(lines), "bytes", len(reference), flush=True)
    with (tempfile.TemporaryDirectory() as tmp,
          tempfile.TemporaryDirectory(dir=WORKSPACE, prefix="message_") as ws):
        scratch = Path(tmp)
        programs = gnu_boundary.rust(scratch, REQUEST, PROGRAM, expected, stub, translated, client)
        programs["rattle"] = gnu_boundary.rattle(Path(ws), LIBRARY, PROGRAM, expected, client,
                                                "unix::snprintf", same_test=True)
        adapter(programs["rattle"])
        for name, program in programs.items():
            symbols = subprocess.check_output(["nm", "-D", program], text=True)
            if not re.search(r"\bU snprintf@GLIBC_2\.2\.5$", symbols, re.M):
                raise ValueError(f"missing GNU snprintf in {name}")
            trace = scratch / "maps"
            result = subprocess.run(["strace", "-qq", "-yy", "-e", "trace=mmap", "-o", trace, program],
                                    capture_output=True, timeout=30)
            if (result.returncode or result.stderr or result.stdout != reference
                    or f"<{runtime}>" not in trace.read_text()):
                raise ValueError(f"message comparison failed in {name}")
        rounds = 150_000
        total = sum(len(message(i)) for i in range(rounds))
        attempts(scratch, programs, rounds, total, lines)
        measure(programs, f"{total}\n".encode(), args=[str(rounds)])
        measure(programs, f"{4096 * 5000}\n".encode(), args=["5000", "long"])
        if (expected, stub, translated, runtime) != validated(run):
            raise ValueError("message inputs changed")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("probe", type=Path, help="completed probe bald-lto-abi --release")
    test(parser.parse_args().probe.resolve(strict=True))
