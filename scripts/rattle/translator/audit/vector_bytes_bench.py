"""Measure optimized unaligned byte movement with both SIMD dialects."""
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
import tempfile

from measure import measure
from research import binary
from vector_bits import dependency
from vector_bytes import inspect, program
from vector_ops import prove, rust_dialect_copy
from verified import TARGET, WORKSPACE, tree_hash

# Both input streams have the specified length. Only the SIMD library
# dialect varies between the two Rattle executables.
CASES = [(0, 512, 3200000), (1, 512, 1600000),
         (0, 32768, 30000), (1, 32768, 14000), (2, 8192, 50000)]


def source():
    # Reuse the exact three kernel definitions and the full dispatch table.
    checked = program()
    kernel = checked.split("#[inline(never)]\nfn extracts(", 1)[0]
    table = checked.split("match control {\n            ", 1)[1].split("\n            _ =>", 1)[0]
    driver = Path(__file__).with_suffix(".rs.in").read_text()
    if table.count("=> controls::<") != 256 or kernel.count("#[inline(never)]") != 3:
        raise ValueError("missing byte operation kernels")
    return kernel + driver.replace("@controls@", table)


def main(run):
    flags = [line.split() for line in Path("/proc/cpuinfo").read_text().splitlines()
             if line.startswith("flags")]
    if not flags or not all("avx2" in row and "ssse3" in row for row in flags):
        raise RuntimeError("requires AVX2 and SSSE3")
    label, _ = dependency(run)
    body = source()
    with (tempfile.TemporaryDirectory() as tmp,
          tempfile.TemporaryDirectory(dir=WORKSPACE, prefix="byte_time_") as stage,
          tempfile.TemporaryDirectory(dir=WORKSPACE, prefix="byte_time_") as control):
        alternate, stamp = rust_dialect_copy(Path(control), label)
        rust = Path(tmp) / "control"
        code = rust.with_suffix(".rs")
        code.write_text("use core::arch::x86_64::*;\n" + body)
        subprocess.run(["rustc", "--edition=2024", "--target", TARGET, "-O", "-Ctarget-feature=+avx2",
                        code, "-o", rust], check=True)
        prove(label)
        prove(alternate)
        client = ("use rt_simd::x86_64::*;\n" + body).encode()
        native, first = binary(Path(stage), "byte_time", client, [label])
        dialect, second = binary(Path(control), "byte_time", client, [alternate])
        programs = {"rust": rust, "native": native, "rust_dialect": dialect}
        print(json.dumps(dict(label=label, body=sha256(body.encode()).hexdigest(),
                              library_theorems=True, client_verdicts=[first, second],
                              instructions={k: inspect(v) for k, v in programs.items()})), flush=True)
        for kind, size, rounds in CASES:
            # No dependence on the iteration count. Each call overwrites
            # the entire visible destination.
            args = [str(kind), str(size)]
            expected = subprocess.check_output([rust, *args, "1"])
            measure(programs, expected, args=[*args, str(rounds)], repeats=18)
        if dependency(run)[0] != label or tree_hash(Path(control) / "rt_simd") != stamp:
            raise ValueError("changed SIMD inputs")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
