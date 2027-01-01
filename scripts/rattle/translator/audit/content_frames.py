"""Bind the checked XXH64 package to the validator's own ruzstd translation."""
from collections import Counter
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

import dwarf
import dwarf_cases as cases
import dwarf_release as release
import dwarf_source
from measure import digest
from section_source import once
from shard_cases import Frames
from verified import WORKSPACE, package, tree_hash


def trailers():
    # Two distinct checksummed frames and a partial final block. Vary
    # every stored checksum bit of each, including the native high bit.
    left = bytes(range(256)) * 1024
    right = bytes(range(95, 0, -1)) * 99
    first, second = cases.frame(left), cases.frame(right)
    expected = left + right
    size = len(expected)
    yield cases.decode("both", 2, first + second, size, expected)
    for index, pair in enumerate(((first, second), (second, first))):
        wire, other = pair
        for bit in range(32):
            flipped = bytearray(wire)
            flipped[-4 + bit // 8] ^= 1 << (bit % 8)
            bad = bytes(flipped)
            stream = bad + other if index == 0 else other + bad
            yield cases.decode(f"bad-{index}-{bit}", 2, stream, size)
        for i in range(1, 5):
            stream = wire[:-i] + other if index == 0 else other + wire[:-i]
            yield cases.decode(f"missing-{index}-{i}", 2, stream, size)


def trace(work, gdb, program):
    target = "twox_hash::xxhash64::impl-hash-Hasher-for-Hasher::write"
    lines = ["set print thread-events off", "set breakpoint pending off",
             f"break '{target}'", "commands", "silent", 'printf "HIT write\\n"', "continue", "end", "run"]
    data = b"for the content checksum!" * 200
    wire = cases.frame(data)
    for name, payload, expected, writes in (
        ("both", wire * 2, data * 2, 2), ("first", cases.flip(wire) + wire, None, 1),
        ("second", wire + cases.flip(wire), None, 2), ("truncated", wire[:-1], None, 0),
    ):
        case = cases.decode(name, 2, payload, len(data) * (2 if name != "truncated" else 1), expected)
        with tempfile.TemporaryDirectory(dir=work) as d:
            path = Path(d)
            (path / "commands").write_text("\n".join(lines) + "\n")
            request = case.request()
            (path / "requests.bin").write_bytes(request)
            run = subprocess.run([gdb, "-nx", "-q", "-batch", "-iex", "set auto-load off",
                                  "-ex", "set disable-randomization off", "-x", "commands", program],
                                 cwd=path, capture_output=True, timeout=120, env=dict(os.environ, DEBUGINFOD_URLS=""))
            hits = Counter(line[4:] for line in run.stdout.decode().splitlines() if line.startswith("HIT "))
            if (run.returncode or b"exited normally" not in run.stdout or (path / "requests.bin").read_bytes() != request
                    or hits != Counter(write=writes) or b"not defined" in run.stderr or b"Breakpoint 1 " not in run.stdout):
                raise ValueError((name, "wrong path", writes, hits, run.stdout[-512:], run.stderr[:512]))
            dwarf.validate([case], (path / "answers.bin").read_bytes())
            print(json.dumps(dict(trace=name, xxh64_writes=writes)), flush=True)


def run(root, labels, needed, gdb):
    # Keep the original probe and full package (including the tests)
    # immutable. The private copy differs in one BUILD dependency edge.
    origin = package(labels["ruzstd"], "ruzstd")
    copy = root / "ruzstd"
    shutil.copytree(origin, copy)
    bound = labels | {name: f"//{root.name}/{name}" for name in ("twox_hash", "ruzstd")}
    build = copy / "BUILD.bazel"
    build.write_text(once(build.read_text(), labels["twox_hash"], bound["twox_hash"]))
    app = WORKSPACE / "bazel-bin" / root.name / "xxclient/xxclient"
    if digest(app.with_suffix(".verdict")) != digest(app) or app.with_suffix(".unproved").exists():
        raise ValueError("need the strict XXH64 verdict before testing the validator")

    original, focused = dwarf_source.build()
    with tempfile.TemporaryDirectory() as d:
        work = Path(d)
        programs = release.controls(work, needed, original, focused)
        programs["rattle_unproved"] = release.client(root, bound, focused, checked_sum=True)
        hashes = {name: digest(path) for name, path in programs.items()}
        stamp = tree_hash(root)
        frames = Frames()
        dwarf.compare(work, programs, trailers(), "two-checksums")
        dwarf.compare(work, programs, cases.upstream_cases(frames), "corpus")
        dwarf.compare(work, programs, (c for c in cases.streams(frames) if c.codec == 2), "zstd-streams")
        if gdb:
            trace(work, gdb, programs["rattle_unproved"])
        if (hashes != {name: digest(path) for name, path in programs.items()} or tree_hash(root) != stamp
                or dwarf_source.build() != (original, focused) or tree_hash(origin / "src") != tree_hash(copy / "src")):
            raise ValueError("validator inputs changed")
    print("unproved validator with strict checksum dependency matched twice", flush=True)
