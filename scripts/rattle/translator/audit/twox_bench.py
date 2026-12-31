"""Time the application-selected hash dependency and a Rust view control."""
from hashlib import sha256
import json
from pathlib import Path
import sys
import tempfile

import cpu
from measure import measure
import simd_controls
from twox_release import DIR, execute, inputs, original, rows, strict
from twox_trace import compare
from verified import WORKSPACE, tree_hash

# Reuse an unaligned buffer within each process. The streaming case
# simulates a 16-byte middle patch in the cache's no-copy path.
CASES = [
    (0, 16, 8_000_000),
    (0, 240, 3_000_000),
    (0, 241, 2_000_000),
    (0, 4096, 240_000),
    (0, 65536, 16_384),
    (0, 1048576, 1024),
    (1, 241, 750_000),
    (1, 4096, 175_000),
    (1, 65536, 16_384),
]


def sources(tmp, entry, src):
    variants = simd_controls.sources(tmp, "twox_hash", entry, src)
    # Confirm that the Rust control really only changes the borrowed
    # representation. Replay all reported edits against the registry.
    rewritten = variants["rewritten"]
    changed = {e["rule"]: e for e in entry["transformations"]}
    doc = changed["relocate-input"]
    content = (rewritten / "__ri/0").read_bytes()
    if sha256(content).hexdigest() != doc["sha256"] or content != (src.parent / "README.md").read_bytes():
        raise ValueError("changed documentation")
    (tmp / "README.md").write_bytes(content)
    (rewritten / "__ri/0").unlink()
    (rewritten / "__ri").rmdir()
    lib = rewritten / "lib.rs"
    lib.write_bytes(lib.read_bytes().replace(b'include_str!("__ri/0"      )', b'include_str!("../README.md")', 1))
    sites = changed["shared slice wrapper"]["sites"]
    edits = {}
    for site in sites:
        path = site["file"]
        simd_controls.source_file(rewritten, path)
        edits.setdefault(path, []).append((site["byte"], site["before"].encode(), site["after"].encode()))
    for path in src.rglob("*"):
        if not path.is_file():
            continue
        data = path.read_bytes()
        end = len(data)
        for at, before, after in sorted(edits.pop(str(path.relative_to(src)), []), reverse=True):
            if at < 0 or at + len(before) > end or not data.startswith(before, at):
                raise ValueError(f"invalid wrapper edit {path}:{at}")
            data = data[:at] + after + data[at + len(before):]
            end = at
        if data != (rewritten / path.relative_to(src)).read_bytes():
            raise ValueError(f"additional changes in {path}")
    if edits or ({p.relative_to(src) for p in src.rglob("*")} !=
                 {p.relative_to(rewritten) for p in rewritten.rglob("*")}):
        raise ValueError("unaccounted wrapper edit or file")
    return variants


def expectation(binary, size, rounds):
    # Derive the timed checksum total independently of the timed loop.
    output = execute([binary, "0", str(size), "1"])
    if not output.endswith(b"\n") or not output[:-1].isdigit() or not 0 < int(output) < (1 << 128):
        raise ValueError("expected one nonzero checksum from the release control")
    return f"{(int(output) * rounds) % (1 << 128)}\n".encode()


def main(run):
    checked = inputs(run)
    entry, src, expected, detector, simd = checked
    label = entry["label"]
    print(json.dumps(dict(label=label, proof=strict(label, detector["label"], simd),
                          execution="UNPROVED")), flush=True)
    bench = (DIR / "twox_bench.rs").read_bytes()
    tests = (DIR / "twox_client.rs").read_bytes()
    with (tempfile.TemporaryDirectory() as folder,
          tempfile.TemporaryDirectory(dir=WORKSPACE, prefix="timed_twox_") as work):
        tmp = Path(folder)
        variants = sources(tmp, entry, src)
        if tree_hash(src) != expected["original_sha256"]:
            raise ValueError("changed release source")
        reference = execute([original(tmp, tests, expected)])
        rows(reference)

        def check(command):
            if execute(command) != reference:
                raise ValueError(f"rewritten checksum comparison failed {command}")

        programs = {"cargo": original(tmp, bench, expected)}
        programs.update(simd_controls.controls(tmp, "twox_hash", variants, expected, tests, bench, check))
        print(json.dumps({"identical_rust_binaries": programs["original"].read_bytes()
                          == programs["rewritten"].read_bytes()}), flush=True)
        programs["rattle"] = cpu.translated(Path(work), label, bench, False) / "queries"
        for kind, size, count in CASES:
            print(json.dumps({"operation": ["direct", "stream"][kind], "bytes": size, "rounds": count}),
                  flush=True)
            output = expectation(programs["cargo"], size, count)
            measure(programs, output, args=list(map(str, [kind, size, count])), repeats=16)
        checksum = int(expectation(programs["cargo"], 65536, 1))
        print(json.dumps({"guest_per_call": compare(tmp, programs, checksum)}))
    if inputs(run) != checked:
        raise ValueError("changed checksum inputs")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
