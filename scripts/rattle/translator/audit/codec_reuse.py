"""Compare cached parallel debug compression with Bald's real persistent store."""
import argparse
from collections import Counter
from dataclasses import replace
from hashlib import sha256
from pathlib import Path
from struct import unpack_from
import subprocess
import tempfile
import zlib

from adler_combine import combined
import codec_cache
import codec_cache_cases as cache
import codec_reuse_cases as cases
import codec_reuse_source as source
import codec_reuse_trace as trace
from codec_verdict import verdict
from measure import digest
from research import bazel
from shard_cases import Frames
import shard_pool_release as pool
import shard_release as release
from verified import WORKSPACE, tree_hash
import volatile_pool
from zlib_split import compare


def execute(app, request, disk):
    with tempfile.TemporaryDirectory() as path:
        folder = Path(path)
        wire = folder / "requests.bin"
        wire.write_bytes(request)
        result = subprocess.run([app], cwd=folder, timeout=180, capture_output=True, check=True)
        extra = {p.name for p in folder.iterdir()} - {"requests.bin", "answers.bin"}
        if (result.stdout or result.stderr or wire.read_bytes() != request
                or (extra and (not disk or not all(name.startswith("cache-") for name in extra)))):
            raise ValueError(("unexpected cache I/O", app, result.stderr[:200], extra))
        return (folder / "answers.bin").read_bytes()


def clients(work, root, args, labels, helper):
    rust, projected = source.sources()
    programs = {}
    for name, code in (("cargo", rust), ("focused", projected)):
        app = work / name
        subprocess.run([*args, '--cfg=feature="native-zstd"', "-Adead_code", "-", "-o", app],
                       input=code.encode(), check=True)
        programs[name] = app
    proof = bazel(helper, check=False)
    if not proof.returncode:
        raise ValueError("review queue proof status")
    volatile_pool.check_proof(helper, proof.stderr)
    source.stage(root, labels, projected)
    stamp = tree_hash(root)
    result = bazel(f"//{root.name}:cache", check=False)
    if result.returncode or stamp != tree_hash(root):
        raise ValueError(result.stderr)
    app = WORKSPACE / "bazel-bin" / root.name / "cache"
    trace.machine(app)
    programs["rattle_unproved"] = app
    return programs


def trusted(job, receipt, original, units, slot, payload, frames):
    # Only an already-authenticated but codec-invalid hit can exercise
    # this distinction. Check the resulting damaged stream exactly.
    part = slot // 2
    rows = list(original.records)
    rows[slot] = payload
    rows[slot ^ 1] = b""
    if receipt.records != tuple(rows) or receipt.ids != original.ids or receipt.stream == original.stream:
        raise ValueError((job.name, "changed trusted record policy"))
    pieces = list(units)
    chunks = job.pieces
    if slot & 1:
        decoded = cache.decode(chunks[part], payload, job.minimum)
        if decoded.code != cache.OK:
            raise ValueError("fixture should be structurally valid")
        payload = decoded.made
    pieces[part] = payload
    if job.level == cases.ZSTD:
        if b"".join(pieces) != receipt.stream or frames.matches(payload, chunks[part]):
            raise ValueError("trusted Zstd frame should have a stale checksum")
    else:
        check = 1
        for data, raw in zip(pieces, chunks, strict=True):
            check = combined(check, unpack_from("<I", data)[0], len(raw))
        if (check == zlib.adler32(job.source)
                or receipt.stream != original.stream[:-4] + check.to_bytes(4, "big")):
            raise ValueError("wrong trusted Adler fold")


def exercise(work, programs, checker, gdb):
    app = programs["rattle_unproved"]
    frames = Frames()
    counts = Counter()
    totals = Counter()
    fingerprint = sha256()

    def observed(request):
        expected = None
        for name, exe in programs.items():
            for _ in range(2):
                raw = execute(exe, request, name == "cargo")
                if expected is None:
                    expected = raw
                elif raw != expected:
                    offset = next((i for i, (a, b) in enumerate(zip(expected, raw)) if a != b),
                                  min(len(expected), len(raw)))
                    raise ValueError((name, "cache output differs", offset, sha256(request).hexdigest()))
        fingerprint.update(expected)
        return expected

    def reconstruction(records):
        if records:
            request, answers, info = codec_cache.batch(records, True)
            compare(checker, request, answers, "cache reference")
            totals.update(info)

    def check(group):
        data = observed(b"".join(job.request() for job in group))
        trials = []
        offset = 0
        tested = []
        for job in group:
            receipt, offset = cases.Result.parse(job, data, offset)
            trials.append((job, receipt))
            trace.expected(job, receipt)
            for i, src in enumerate(job.pieces):
                a, b = receipt.records[2*i:2*i+2]
                counts["direct" if a else "reference"] += 1
                if b:
                    tested.append((src, b, job.minimum))
            for index, value in job.rows:
                if isinstance(index, int) and index & 1:
                    tested.append((job.pieces[index//2], value, job.minimum))
        if offset != len(data):
            raise ValueError("unclaimed cache output")
        reconstruction(tested)
        return trials, data

    queries, answers, records = bytearray(), bytearray(), []
    for src, encoded in cases.synthetic():
        queries.extend(bytes([254, 0]) + cases.field(src) + cases.field(encoded))
        packed = cases.packed(src, encoded)
        counts["pack" if packed else "decline"] += 1
        answers.extend(cases.field(packed))
        if packed:
            if cache.decode(src, packed, 1).made != encoded:
                raise ValueError("reference lost encoder bytes")
            records.append((src, packed, 1))
    if observed(queries) != answers:
        raise ValueError("wrong pack spans")
    reconstruction(records)

    for job in cases.jobs():
        baseline, _ = check([replace(job, threads=1)])
        receipt = baseline[0][1]
        units = receipt.verify(job, frames)
        counts["cold"] += 1
        variants = [job, *cases.retries(job, receipt)]
        trials, response = check(variants)
        if any(actual != receipt for _, actual in trials):
            raise ValueError((job.name, "worker count or cache changed stream or retained records"))
        counts["cold"] += 1
        counts["warm"] += len(variants) - 1
        if gdb and job.name.startswith(("mixed-", "parallel-")):
            trace.trace(work, app, gdb, trials, response)
            counts["traced"] += len(trials)
        if not job.name.startswith("mixed-"):
            continue
        for edit in cases.edited(job, receipt):
            uncached = replace(edit, rows=(), threads=1)
            pair, answer = check([uncached, edit])
            if pair[0][1] != pair[1][1]:
                raise ValueError((edit.name, "cache disagrees after edit"))
            pair[0][1].verify(edit, frames)
            if gdb and (edit.name.endswith("-edit-262144") or edit.name.endswith("-shrink")):
                trace.trace(work, app, gdb, pair, answer)
                counts["traced"] += 2
            counts["edits"] += 1
        for variant, slot, payload in cases.trusted(job, receipt, units):
            pair, _ = check([variant])
            trusted(variant, pair[0][1], receipt, units, slot, payload, frames)
            counts["trusted"] += 1
    if not all(counts[k] for k in ("cold", "warm", "edits", "trusted", "direct", "reference", "pack", "decline")):
        raise ValueError(("missing cache coverage", counts))
    print("cache release", dict(counts), fingerprint.hexdigest(), "twice", flush=True)
    print("checked record decisions", dict(totals), flush=True)


def run(report, gdb):
    selected = pool.inputs(report)
    required, labels, helper = selected
    assets = [source.CASE, codec_cache.CASE, release.CASE]
    before = [tree_hash(p) for p in assets]
    with (tempfile.TemporaryDirectory() as tmp,
          tempfile.TemporaryDirectory(dir=WORKSPACE, prefix="codec_reuse_") as name):
        work, root = Path(tmp), Path(name)
        _, args, objects = release.oracle(work / "oracle", required, source.EXTRA)
        inputs = {p: digest(p) for p in objects}
        programs = clients(work, root, args, labels, helper)
        codec_cache.stage(work, root)
        stamp = tree_hash(root)
        bazel(f"//{root.name}/check")
        checker = WORKSPACE / "bazel-bin" / root.name / "check/check"
        codec_cache.machine(checker)
        checked = verdict(checker)
        binaries = {k: digest(v) for k, v in programs.items()}
        print("strict record replay", checked, "other programs", binaries, flush=True)
        exercise(work, programs, checker, gdb)
        if (stamp != tree_hash(root) or checked != verdict(checker) or before != [tree_hash(p) for p in assets]
                or inputs != {p: digest(p) for p in objects} or selected != pool.inputs(report)
                or binaries != {k: digest(v) for k, v in programs.items()}):
            raise ValueError("changed cache inputs")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("report", type=Path, help="three-root release reach")
    parser.add_argument("--gdb", type=Path)
    args = parser.parse_args()
    run(args.report.resolve(strict=True), args.gdb)
