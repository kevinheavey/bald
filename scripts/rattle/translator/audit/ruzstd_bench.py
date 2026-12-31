"""Interleave exact-frame and bounded streaming reads of real DWARF data."""
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
import tempfile

import cpu
from measure import digest, measure
from ruzstd_cases import frame
from ruzstd_release import controls, inputs, proof
from verified import TARGET, WORKSPACE, tree_hash

DWARF = "85a10eb138f8cac029a816b6493dfc8388d9811a16a55c7874796903c81840ad"
CASES = [(0, 16384, 1024), (0, 262144, 64), (0, 1122077, 16), (1, 1122077, 16)]


def corpus(tmp):
    root = Path(subprocess.check_output(["rustc", "--print", "sysroot"], text=True).strip())
    lib, = (root / "lib/rustlib" / TARGET / "lib").glob("libstd-*.so")
    plain = tmp / "debug.info"
    # Always specify a separate output, including for --dump-section.
    subprocess.run(["objcopy", "--decompress-debug-sections", lib, tmp / "data.elf"], check=True)
    subprocess.run(["objcopy", "--dump-section", f".debug_info={plain}", tmp / "data.elf", tmp / "dump.elf"],
                   check=True)
    if digest(plain) != DWARF:
        raise ValueError("different Rust standard library DWARF")
    return plain.read_bytes()


def exercise(tmp, programs):
    data = corpus(tmp)
    path = tmp / "input.zst"
    output = tmp / "output.bin"
    for mode, size, rounds in CASES:
        plain = data[:size]
        if len(plain) != size:
            raise ValueError("short DWARF input")
        if mode:
            encoded = frame(plain)
            frames = 1
        else:
            chunks = [frame(plain[i:i + 262144]) for i in range(0, size, 262144)]
            frames = len(chunks)
            encoded = b"".join(chunks)
        path.write_bytes(encoded)
        output.write_bytes(plain)
        observation = sum(plain[(i * 131071 + 3) % size] for i in range(rounds))
        print(json.dumps(dict(mode=mode, bytes=size, frames=frames, compressed=len(encoded), rounds=rounds,
                              source=digest(output), input=digest(path))), flush=True)
        args = [str(mode), str(rounds), str(path), str(output)]
        measure(programs, f"{observation}\n".encode(), args=args)
        if path.read_bytes() != encoded or output.read_bytes() != plain:
            raise ValueError("changed reference data")


def main(run):
    selected = inputs(run)
    label, generated, dep, expected, detector, simd, client = selected
    source = Path(__file__).with_suffix(".rs").read_bytes() + b"\n" + client[client.index(b"const ZSTD_SHARD_HEADER:"):]
    evidence = proof(label, dep, detector, simd)
    print(json.dumps(dict(**evidence, label=label, client=sha256(source).hexdigest(), execution="UNPROVED",
                          zstd=subprocess.check_output(["zstd", "--version"], text=True).strip())), flush=True)
    with (tempfile.TemporaryDirectory() as work,
          tempfile.TemporaryDirectory(dir=WORKSPACE, prefix="time_frames_") as name):
        tmp, stage = Path(work), Path(name)
        programs = controls(tmp, generated, expected, source)
        programs["rattle"] = cpu.translated(stage, label, source, False) / "queries"
        stamp = tree_hash(stage)
        exercise(tmp, programs)
        if stamp != tree_hash(stage) or inputs(run) != selected:
            raise ValueError("inputs changed while timing frames")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
