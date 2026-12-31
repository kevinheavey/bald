"""Compare a checked disk-record closure and its optimized native control."""
from pathlib import Path
import subprocess
import tempfile

import application
from native_release import compiler
from projection import run
from verified import WORKSPACE


def compare(reach, capture, crate, names, fixture, expected, inspect, benchmark=None):
    units = {key: capture["expected_units"][key] for key in names}
    if (capture["libraries"]["bytemuck"]["decision"] != "application subset"
            or capture["comparison"]["units"] != len(capture["expected_units"])):
        raise ValueError("record check needs a validated bytemuck application projection")
    with (tempfile.TemporaryDirectory(dir=WORKSPACE, prefix=fixture + "_") as folder,
          tempfile.TemporaryDirectory() as tmp):
        graph = capture.get("client_graph")
        source, _, binary, proved = run(Path(folder), fixture, reach, graph)
        rustc = compiler([crate], names, expected=units,
                         features=["bytemuck/avx512_simd", "bytemuck/extern_crate_alloc"])
        reference = Path(tmp) / "native"
        subprocess.run([*rustc, source, "-o", reference], check=True)
        # Rust can scalarize or eliminate private readers in the executable.
        # Compare exported functions with the same argument shapes instead.
        obj = reference.with_suffix(".o")
        subprocess.run([*rustc, "--crate-type=lib", "--emit=obj", "-Adead_code",
                        source, "-o", obj], check=True)
        for program in (reference, binary):
            for _ in range(2):
                result = subprocess.run([program], check=True, capture_output=True, timeout=60)
                if result.stderr or result.stdout != expected:
                    raise ValueError((program, result.stdout, result.stderr))
        inspect(obj, "Rust")
        inspect(binary, "Rattle")
        if benchmark:
            benchmark(reference, binary)
        if application.capture(reach, graph) != capture:
            raise ValueError("application capture changed during comparison")
        return proved
