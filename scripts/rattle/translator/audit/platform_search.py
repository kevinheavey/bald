"""Exercise the ordinary GNU byte-search translation with its exact foreign boundary."""
import argparse
from hashlib import sha256
import gnu_boundary
import os
from pathlib import Path
import re
import subprocess
import tempfile

from byte_search import CASES, SEARCH, archive_reader, native_call
from measure import digest, measure
from scan import symbol_lengths
from slot import disassemble
from verified import WORKSPACE

REQUEST = "bald-byte-search"
LIBRARY = "bald_byte_search"
PROGRAM = "platform_search"


def validated(run):
    expected, stub, translated, libc, interface = gnu_boundary.validated(run, REQUEST)
    platform = expected["libc"]
    graph, = [c["test_graph"] for c in expected[LIBRARY]["transformations"] if "test_graph" in c]
    binding = graph["test_binding"]
    checks = interface["consumers"][REQUEST]["checks"]
    decl = {
        "modules": ["unix"],
        "item": ('unsafe extern "C" { pub fn memchr(v0: *const ::core::ffi::c_void, v1: i32, '
                 'v2: usize) -> *mut ::core::ffi::c_void; }'),
        "symbol": {"ifunc": True, "version": "GLIBC_2.2.5", "weak": False},
    }
    if (interface["declarations"] != {"memchr": decl} or checks["original_sha256"] != graph["source_sha256"]
            or checks["mir_sha256"][1] != binding["mir_sha256"]
            or binding["source_sha256"] != interface["original_sha256"]
            or binding["features"] != ["default", "extra_traits", "std"]
            or binding["selected_features"] != platform["features"] or binding["package_id"] != platform["package_id"]):
        raise ValueError("unexpected GNU/glibc input or consumer checks")
    before = (SEARCH / "src/lib.rs").read_bytes()
    condition = b'target_env = "gnu"'
    if before.count(condition) != 2 or before.replace(condition, b"all()") != (translated / "src/lib.rs").read_bytes():
        raise ValueError("expected only target environment specialization in library and tests")
    checks = """
#include <string.h>
_Static_assert(_Generic(&memchr, void *(*)(const void *, int, size_t): 1, default: 0), "memchr");
_Static_assert(sizeof(int) == 4 && sizeof(size_t) == 8, "LP64");
"""
    subprocess.run(["cc", "-std=c11", "-Wall", "-Werror", "-fsyntax-only", "-xc", "-"],
                   check=True, input=checks.encode())
    return expected, stub, translated, libc


def code(binary, translated):
    symbols = subprocess.check_output(["nm", "-D", binary], text=True)
    if not re.search(r"\bU memchr@GLIBC_2\.2\.5$", symbols, re.M):
        raise ValueError("missing GNU memchr import")
    bodies = {f: disassemble(binary, f"{PROGRAM}::{f}") for f in ("first", "measure", "serial", "batch")}
    if bodies["batch"].count(f"<{PROGRAM}::serial>") != 1:
        raise ValueError("not exercising the serial archive reader")
    shim = "libc::unix::memchr::adapter"
    for name in ("first", "measure", "serial"):
        if translated:
            if bodies[name].count("<" + shim + ">") != 1:
                raise ValueError("missing Rattle foreign call in " + name)
        else:
            native_call(bodies[name])
    if translated and disassemble(binary, shim).count("<memchr>") != 1:
        raise ValueError("unexpected Rattle memchr adapter")
    return bodies


def traced(root, name, binary, expected, libc):
    output = root / (name + ".calls")
    case = subprocess.run(["strace", "-qq", "-yy", "-e", "trace=mmap,mprotect,munmap", "-o", output, binary],
                          capture_output=True, timeout=60)
    if case.returncode or case.stderr or case.stdout != expected:
        raise ValueError((binary, case))
    trace = output.read_text()
    base, = re.findall(r"^mmap\(NULL, 12288, PROT_NONE, MAP_PRIVATE\|MAP_ANONYMOUS, -1, 0\)\s+= (0x[\da-f]+)$",
                       trace, re.M)
    middle = hex(int(base, 16) + 4096)
    sequence = (rf"= {base}\nmprotect\({middle}, 4096, PROT_READ\|PROT_WRITE\)\s+= 0\n"
                rf"munmap\({base}, 12288\)\s+= 0\n")
    if not re.search(sequence, trace) or f"<{libc}>" not in trace:
        raise ValueError("missing guard page sequence or wrong libc")
    print(name, "guard pages, alignment and serial checks", case.stdout.decode().strip(), flush=True)


def exercise(run, elf):
    if os.sysconf("SC_PAGESIZE") != 4096 or any(os.getenv(k) for k in ["LD_PRELOAD", "LD_AUDIT"]):
        raise ValueError("need 4 KiB pages and a clean dynamic linker environment")
    expected, stub, translated, libc = validated(run)
    lengths = symbol_lengths(elf)
    serial = (CASES / "bench_serial.rs").read_text()
    if serial.count("pub fn measure(") != 1:
        raise ValueError("reader benchmark changed")
    source = (Path(__file__).with_suffix(".rs").read_text() + "\n" + archive_reader()
              + (CASES / "bench.rs").read_text() + serial.replace("pub fn measure(", "pub fn batch(")
              + f"const LENGTHS: &[u16] = &{lengths};\n").encode()
    count = len(lengths)
    print("driver", sha256(source).hexdigest(), "lengths", count, "runtime", digest(libc), flush=True)
    argument = f"24578 229376 {sum(lengths) + count}\n".encode()
    with tempfile.TemporaryDirectory() as scratch, tempfile.TemporaryDirectory(dir=WORKSPACE, prefix="platform_") as ws:
        root = Path(scratch)
        programs = gnu_boundary.rust(root, REQUEST, PROGRAM, expected, stub, translated, source)
        programs["rattle"] = gnu_boundary.rattle(Path(ws), LIBRARY, PROGRAM, expected, source,
                                                "unix::memchr", test_gap="bald_test_support_base")
        bodies = {}
        for name, binary in programs.items():
            bodies[name] = code(binary, name == "rattle")
            traced(root, name, binary, argument, libc)
        if bodies["original"] != bodies["declarations"]:
            raise ValueError("Rust control disassembly changed in the measured functions")
        print("Rust original and declarations, matching disassembly", sorted(bodies["original"]), flush=True)
        for mode, size, rounds in [("symbols", count, 12_000_000 // count), ("archive", count, 6_000_000 // count),
                                   ("large", 1, 120_000)]:
            measure(programs, f"{size * rounds}\n".encode(), args=[mode, str(rounds)])
        if (expected, stub, translated, libc) != validated(run):
            raise ValueError("inputs changed")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("probe", type=Path, help="completed probe bald-byte-search --release")
    parser.add_argument("elf", type=Path, help="unstripped ELF for archive symbol lengths")
    args = parser.parse_args()
    exercise(args.probe.resolve(strict=True), args.elf)
