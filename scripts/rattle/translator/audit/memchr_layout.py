"""Separate Rust code placement from source rewrites for the short byte search."""
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

from measure import measure
from memchr_bench import CASES, DIR, controls, inputs, rust

KERNEL = "memchr::arch::x86_64::memchr::memchr_raw::find_avx2"
CALLER = "rust_out::bytes"
POSITIONS = (0, 16, 32, 48)


def compare_bytes(binary):
    symbols = subprocess.check_output(["nm", "-CS", binary], text=True).splitlines()
    addr, size, kind, _ = next_symbol(symbols, KERNEL)
    caller, _, _, _ = next_symbol(symbols, CALLER)
    start, length = int(addr, 16), int(size, 16)
    rows = subprocess.check_output(["objdump", "-dw", f"--start-address={start}",
                                    f"--stop-address={start + length}", binary], text=True)
    data = bytearray()
    for line in rows.splitlines():
        if not re.match(r"^\s*[0-9a-f]+:\t", line):
            continue
        location, raw, _ = line.split("\t", 2)
        if int(location[:-1], 16) != start + len(data):
            raise ValueError(f"incomplete disassembly of {binary}")
        data.extend(bytes.fromhex(raw))
    if not length or kind not in ("T", "t") or length != len(data):
        raise ValueError(f"incomplete function in {binary}")
    return bytes(data), start % 4096, int(caller, 16) % 4096


def next_symbol(rows, name):
    line, = [line for line in rows if line.endswith(" " + name)]
    return line.split()


def layouts(folder):
    result = {"": []}
    for offset in POSITIONS:
        script = folder / f"placement{offset}.ld"
        # Keep both original Rust functions. Change only input-section order
        # and padding. Check the final addresses and machine bytes separately.
        script.write_text("SECTIONS { .aligned_test ALIGN(4096) : { "
                          f". += {offset}; *(.text.*10memchr_raw9find_avx2*) "
                          ". = ALIGN(4096); *(.text.*8rust_out5bytes*) } } INSERT BEFORE .text;\n")
        result[f"-{offset}"] = [f"-Clink-arg=-Wl,-T,{script}"]
    return result


def main(run):
    verified = inputs(run)
    _, _, selected, parser, _ = verified
    tests = (DIR / "memchr_client.rs").read_bytes() + b"\n" + parser
    bench = (DIR / "memchr_bench.rs").read_bytes() + b"\n" + parser
    with tempfile.TemporaryDirectory() as folder:
        tmp = Path(folder)
        programs = {"cargo": rust(tmp, bench, selected)}
        programs.update(controls(tmp, run, tests, bench, layouts(tmp)))
        expected, places = None, {}
        for name, path in programs.items():
            code, start, caller = compare_bytes(path)
            if expected is None:
                expected = code
            if code != expected:
                raise ValueError(f"search bytes changed for {name}")
            if "-" in name and (int(name.split("-")[1]) != start or caller):
                raise ValueError(f"unexpected placement for {name}")
            places[name] = [start, caller]
        print(json.dumps(dict(kernel=KERNEL, bytes=len(expected), sha256=sha256(expected).hexdigest(),
                              positions_mod_4096=places)), flush=True)
        (_, case, size, count), = [row for row in CASES if row[:3] == ("one", 1, 15)]
        measure(programs, f"{count * (size - 1)}\n".encode(), args=list(map(str, [case, size, count])),
                repeats=2 * len(programs))
    if inputs(run) != verified:
        raise ValueError("changed inputs during layout experiment")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
