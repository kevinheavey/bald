"""Check x86 integer products, differences, shifts and low-64 extraction."""
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
import tempfile

from research import binary
from vector_bits import dependency
from vector_ops import prove
from verified import TARGET, WORKSPACE, tree_hash

EXPECTED = b"512 256 270920851038206\n"


def program():
    template = Path(__file__).with_suffix(".rs.in").read_text()
    controls = [f"{i} => shifts::<{i}>(x, p)," for i in range(256)]
    return template.replace("@controls@", "\n            ".join(controls))


def exercise(exe):
    observations = []
    for _ in range(2):
        result = subprocess.run([exe], check=True, capture_output=True, timeout=60)
        if result.stderr:
            raise ValueError(f"unexpected stderr for {exe}: {result.stderr[:120]!r}")
        observations.append(result.stdout)
    if observations[0] != observations[1] or observations[0] != EXPECTED:
        raise ValueError(f"unexpected results: {observations!r}")
    return observations[0]


def reference(body, directory):
    source = directory / "words.rs"
    exe = directory / "words"
    source.write_text("use core::arch::x86_64::*;\n" + body)
    subprocess.run(["rustc", "--edition=2024", "--target", TARGET, "-Ctarget-feature=+avx2",
                    "-O", source, "-o", exe], check=True)
    return exe


def main(run):
    flags = [line.split() for line in Path("/proc/cpuinfo").read_text().splitlines()
             if line.startswith("flags")]
    if not flags or not all("avx2" in line for line in flags):
        raise RuntimeError("requires AVX2")
    label, _ = dependency(run)
    body = program()
    with tempfile.TemporaryDirectory() as tmp:
        rust = exercise(reference(body, Path(tmp)))
    prove(label)
    with tempfile.TemporaryDirectory(dir=WORKSPACE, prefix="word_ops_") as tmp:
        stage = Path(tmp)
        client = ("use rt_simd::x86_64::*;\n" + body).encode()
        exe, verdict = binary(stage, "word_ops", client, [label])
        stamp = tree_hash(stage)
        if exercise(exe) != rust:
            raise ValueError("SIMD word client differs from Rust")
        if tree_hash(stage) != stamp or label != dependency(run)[0]:
            raise ValueError("changed SIMD inputs")
        print(json.dumps(dict(label=label, body=sha256(body.encode()).hexdigest(),
                              library_theorem=True, client_verdict=verdict, samples=512,
                              controls=256, repetitions=2, product_and_difference_lanes=512*72,
                              shift_lanes=512*256*36, low_64=512, observation=rust.decode().strip())))


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
