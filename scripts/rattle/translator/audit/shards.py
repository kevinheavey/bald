"""Run Bald's actual compressed-section decisions across a native pool boundary."""
import argparse
from collections import Counter
from hashlib import sha256
import json
import os
from pathlib import Path
from statistics import median
import subprocess
import tempfile
import zlib

import elf32_cases
import elf32_source
import measure
import section_cases
import shard_cases as cases
import shard_encoding
import shard_release as release
import shard_trace
from verified import WORKSPACE, tree_hash
import zstd_reader


def compare(work, programs, samples, category, *, callbacks=True, observed=None):
    """Compare all bytes twice. Allow only scheduling statistics to vary."""
    digest = sha256()
    names = set()
    modes = Counter()
    decisions = Counter()
    schedules = Counter()
    peaks = {}
    for case in samples:
        if not case.name or case.name in names:
            raise ValueError(("duplicate name", case.name))
        names.add(case.name)
        modes[case.op] += 1
        decisions[case.code] += 1
        schedules[case.jobs] += 1
        request = case.request()
        reference = None
        for name, program in programs.items():
            for _ in range(2):
                with tempfile.TemporaryDirectory(dir=work) as tmp:
                    folder = Path(tmp)
                    (folder / "case.bin").write_bytes(request)
                    result = subprocess.run([program], cwd=folder, capture_output=True, timeout=60)
                    if (result.returncode or result.stderr or ((name == "cargo" or not callbacks) and result.stdout)
                            or (folder / "case.bin").read_bytes() != request
                            or {p.name for p in folder.iterdir()} != {"case.bin", "reply.bin", "bytes.bin"}):
                        raise ValueError(("unexpected process outcome", case.name, name, result.returncode,
                                          result.stdout[:256], result.stderr[:1024]))
                    if callbacks and name != "cargo":
                        peak = case.trace(result.stdout)
                        if case.jobs in ("complete", "groups", "swap"):
                            key = f"{name}/codec-{case.codec}/{case.threads}"
                            peaks[key] = max(peak, peaks.get(key, 0))
                    reply = (folder / "reply.bin").read_bytes()
                    output = (folder / "bytes.bin").read_bytes()
                    if reference is None:
                        case.validate(reply, output)
                        reference = reply, output
                        for part in (case.name.encode(), request, reply, output):
                            digest.update(len(part).to_bytes(8, "little"))
                            digest.update(part)
                    elif (reply, output) != reference:
                        raise ValueError((case.name, name, "changed result", reply[:300], reference[0][:300],
                                          sha256(output).hexdigest(), sha256(reference[1]).hexdigest()))
        if observed:
            observed(case, *reference)
    if callbacks and category in ("parallel", "encoding", "grouped", "elf-layout"):
        for name in ("rattle_unproved", "rust_abi"):
            for codec in ((0,) if category in ("grouped", "elf-layout") else (1, 2)):
                if peaks.get(f"{name}/codec-{codec}/4", 0) < 2:
                    raise ValueError(("no concurrent worker evidence", name, codec, peaks))
    if not names:
        raise ValueError("no cases")
    print(json.dumps(dict(group=category, cases=len(names), sha256=digest.hexdigest(), modes=modes,
                          results=decisions, schedules=schedules, peak_callbacks=peaks), sort_keys=True), flush=True)


def time_case(work, monitor, programs, case, iterations, repeats):
    request = case.request(iterations)
    folder = work / "timing"
    folder.mkdir(exist_ok=True)
    (folder / "case.bin").write_bytes(request)
    records = {name: [] for name in programs}
    names = list(programs)
    prior = os.sched_getaffinity(0)
    cpus = sorted(prior)[:case.threads]
    if len(cpus) != case.threads:
        raise RuntimeError("need four available CPUs for the scaling comparison")
    os.sched_setaffinity(0, cpus)
    try:
        for trial in range(-1, repeats):
            shift = trial % len(names)
            order = names[shift:] + names[:shift]
            if trial // len(names) % 2:
                order.reverse()
            for label in order:
                result, stats = measure.sample(monitor, [programs[label]], cwd=folder, env=None)
                if (result.returncode or result.stdout or result.stderr or stats["peak_kib"] <= 0
                        or stats["wall_ns"] <= 0 or (folder / "case.bin").read_bytes() != request):
                    raise ValueError(("timed process", label, result, stats))
                header, data = folder / "reply.bin", folder / "bytes.bin"
                case.validate(header.read_bytes(), data.read_bytes())
                header.unlink()
                data.unlink()
                if trial >= 0:
                    records[label].append(stats)
    finally:
        os.sched_setaffinity(0, prior)
    total = iterations * case.size
    estimates = {}
    for label, rows in records.items():
        wall = median(r["wall_ns"] for r in rows)
        estimates[label] = dict(mib_s=round((total / (1 << 20)) * 1e9 / wall, 2),
                                wall_ms=round(wall / 1e6, 3),
                                cpu_ms=round(median(r["cpu_ns"] for r in rows) / 1e6, 3),
                                median_peak_kib=median(r["peak_kib"] for r in rows),
                                max_peak_kib=max(r["peak_kib"] for r in rows))
    sizes = (dict(encoded=total, compressed=len(case.plain)) if case.op == 16
             else dict(decoded=total, compressed=len(case.wire)))
    print(json.dumps(dict(workload=case.name, cpus=cpus, repetitions=iterations, **sizes,
                          request_sha256=sha256(request).hexdigest(), median=estimates, trials=records),
                     sort_keys=True), flush=True)


def bench(work, encoder, programs, frames):
    plain = cases.sample((16 << 20) + 9389)
    z, _, parts = cases.encoded(encoder, work, plain, frames)
    monitor = measure.monitor(work)
    # A native first-member decode is too short. The BFD loop must
    # consume the two members by their actual zlib-rs cursors.
    split = len(plain) // 2
    pair = zlib.compress(plain[:split], 1) + zlib.compress(plain[split:], 1)
    bfd = cases.Case("bfd-members", 3, 1, len(plain), pair, plain, threads=1)
    time_case(work, monitor, programs, bfd, iterations=8, repeats=6)
    for codec, label, stream in ((1, "zlib", z), (2, "zstd", b"".join(parts))):
        for workers in (1, 2, 4):
            sample = cases.Case(f"{label}-{workers}", 0, codec, len(plain), stream, plain, threads=workers)
            # Entire process, including creation and join, one read, eight
            # real decodes and one output write. The parent checks bytes.
            time_case(work, monitor, programs, sample, iterations=8, repeats=6)
            writer = shard_encoding.encoding(f"encode-{label}-{workers}", codec, plain, stream,
                                             int(codec == 1), workers)
            time_case(work, monitor, programs, writer, iterations=4, repeats=6)


def sources(reports, required, elf32):
    labels, endian = release.dependencies(reports, required)
    original, focused = release.sources(endian)
    if elf32 is not None:
        labels.update(elf32_source.inputs(elf32, required))
        original, focused = elf32_source.extend(original, focused, release.REPO)
    return labels, original, zstd_reader.project(focused)


def exercise(work, programs, encoder, benchmark, gdb, elf32, validator, *, callbacks=True):
    from functools import partial
    check = partial(compare, callbacks=callbacks)
    module = "shards" if callbacks else "parcodec"
    frames = cases.Frames()
    check(work, programs, shard_encoding.cases(encoder, work, frames), "encoding")
    check(work, programs, cases.parallel(encoder, work, frames), "parallel")
    check(work, programs, cases.streams(frames), "streams")
    check(work, programs, cases.sections(frames), "sections")
    check(work, programs, cases.windows(frames), "windows")
    check(work, programs, section_cases.policies(frames), "policies")
    check(work, programs, section_cases.errors(), "invalid-objects")
    check(work, programs, section_cases.grouped(encoder, work, frames), "grouped")
    check(work, programs, section_cases.overlap(frames), "overlap")
    if elf32:
        check(work, programs, elf32_cases.compiler_inputs(work, frames), "elf-objects")
        check(work, programs, elf32_cases.records(frames), "elf-addends")
        check(work, programs, elf32_cases.invalid(), "elf-invalid")
        check(work, programs, elf32_cases.large(), "elf-layout")
        check(work, programs, elf32_cases.parallel(encoder, work, frames), "elf-parallel")
    if gdb:
        shard_trace.trace(work, gdb, programs, encoder, frames, module)
        if elf32:
            shard_trace.widening(work, gdb, programs["rattle_unproved"], elf32_cases.records(frames), module)
        if not callbacks:
            import shard_activity
            shard_activity.trace(work, gdb, programs["rattle_unproved"], encoder, frames)
    if validator is not None:
        import dwarf
        dwarf.run(validator, linker=(encoder, programs, check))
    if benchmark:
        bench(work, encoder, programs, frames)


def run(reports, benchmark=False, gdb=None, elf32=None, validator=None):
    inputs = [release.CASE] + ([elf32_source.CASE] if elf32 is not None else [])
    stamps = {path: tree_hash(path) for path in inputs}
    required = release.selected(reports[0])
    labels, original, focused = sources(reports, required, elf32)
    print("clients", sha256(original.encode()).hexdigest(), sha256(focused.encode()).hexdigest(), flush=True)
    with (tempfile.TemporaryDirectory() as tmp,
          tempfile.TemporaryDirectory(dir=WORKSPACE, prefix="shards_") as dst):
        work, root = Path(tmp), Path(dst)
        encoder, args, objects = release.oracle(work / "oracle", required)
        guest = release.client(root, required, labels, focused)
        programs = release.controls(work, root, args, objects, original, focused)
        programs["rattle_unproved"] = guest
        apps = {"encoder": encoder, **programs}
        hashes = {n: measure.digest(f) for n, f in apps.items()}
        host = tree_hash(root)
        print("binaries", json.dumps(hashes, sort_keys=True), flush=True)
        exercise(work, programs, encoder, benchmark, gdb, elf32 is not None, validator)
        if (hashes != {n: measure.digest(f) for n, f in apps.items()} or tree_hash(root) != host
                or {path: tree_hash(path) for path in inputs} != stamps
                or sources(reports, required, elf32) != (labels, original, focused)
                or release.selected(reports[0]) != required):
            raise ValueError("inputs changed during comparison")
    print("matched Original Rust, Rust ABI control and unproved Rattle, twice", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bench", action="store_true", help="also measure complete processes on one, two and four CPUs")
    parser.add_argument("reports", nargs=8, type=Path,
                        help="zlib reach, miniz, memchr, libdeflater, zstd-safe, ruzstd, binary-read and rustc-hash")
    parser.add_argument("--gdb", metavar="PROGRAM", help="also count optimized calls with GNU gdb")
    parser.add_argument("--elf32", type=Path, help="also use ELF libraries from the full compression reach report")
    parser.add_argument("--validator", type=Path, help="also run the independent validator probe on paired streams")
    opt = parser.parse_args()
    run([p.resolve(strict=True) for p in opt.reports], opt.bench, opt.gdb,
        opt.elf32.resolve(strict=True) if opt.elf32 else None,
        opt.validator.resolve(strict=True) if opt.validator else None)
