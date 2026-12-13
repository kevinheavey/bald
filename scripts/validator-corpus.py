#!/usr/bin/env python3
"""Inventory the pinned Linux corpus and measure independently sealed final links.

Each --capture is a local snapshot with an out-of-band pin. It cannot
promote one of the seven benchmark workloads by borrowing its name.
"""
import argparse
from collections import Counter, defaultdict
import gzip
import json
import math
from pathlib import Path
import re
import shlex
import shutil
import statistics
import subprocess
import tempfile

import bench_env
import bench_exec
import large_cpp_corpus as corpus
from script_support import save_json, sha256_file

WORKLOADS = {
    "clang-debug": "clang", "clang-release": "clang", "clickhouse-release": "clickhouse",
    "firefox-debug": "firefox", "firefox-release": "firefox", "godot-release": "godot",
    "chrome-release-x86_64": "chrome",
}


def ranked(rows):
    """Count distinct programs first, so debug and release cannot double-vote."""
    hits = defaultdict(set)
    for row in rows:
        for reason, risk in row["blockers"].items():
            hits[(reason, risk)].add(row["application"])
    order = {"high": 0, "medium": 1, "low": 2}
    ranked_hits = sorted(hits.items(), key=lambda p: (-len(p[1]), order[p[0][1]], p[0][0]))
    return [dict(reason=reason, risk=risk, affected=len(apps), applications=sorted(apps))
            for (reason, risk), apps in ranked_hits]


def inventory(root, selected):
    with gzip.open(corpus.MOLD_MANIFEST) as f:
        manifest = json.load(f)
    if (manifest["archive_md5"], manifest["archive_bytes"]) != (corpus.ARCHIVE_MD5, corpus.ARCHIVE_BYTES):
        raise ValueError("unexpected upstream archive identity")
    files = manifest["files"]
    result = []
    for name, app in WORKLOADS.items():
        # A filename in the published manifest is not evidence that the file
        # was selected by a linker or even that its type matches its suffix.
        paths = [key for key in files if key.startswith(name + "/")]
        kinds = Counter("shared" if ".so" in Path(p).suffixes else Path(p).suffix or "other" for p in paths)
        row = dict(application=app, workload=name, manifest_files=len(paths), filename_hints=kinds,
                   rsp_sha256=files[name + "/rsp"], status="unmeasured", blockers={})
        result.append(row)
        if root is None or name not in selected:
            row["blockers"]["inputs not supplied"] = "low"
            continue
        try:
            row["inventory_sha256"] = corpus.verify_inventory(root, "mold-readme", [name])
            rsp = root / name / "rsp"
            words = shlex.split(rsp.read_text())
            row["response_options"] = Counter(
                word + " " + words[i + 1] if word == "-z" and i + 1 < len(words) else word.partition("=")[0]
                for i, word in enumerate(words) if word.startswith("-")
            )
            _, row["lld_option_evidence"] = corpus.captured_flavor(rsp)
            row["status"] = "inputs inventoried"
            row["blockers"]["no sealed final link"] = "low"
            # Triage hints only, never a verdict. Retain every option above
            # even if several unsupported features occur in the same link.
            for word in words:
                if word.startswith(("-plugin", "--plugin", "--thinlto-", "--lto-", "-mllvm")):
                    row["blockers"]["compiler plugin or LTO"] = "high"
                if word.startswith(("--dynamic-list", "--export-dynamic-symbol", "--exclude-libs")):
                    row["blockers"]["dynamic export rules"] = "high"
                if word == "--gdb-index" or word.startswith("--compress-debug-sections"):
                    row["blockers"]["generated debug metadata"] = "medium"
        except (OSError, RuntimeError, ValueError) as error:
            row.update(status="blocked", diagnostic=str(error))
            row["blockers"]["missing or stale corpus inputs"] = "high"
    return result


def bytes_read(directory, pin):
    """Count bytes hashed by Rust replay, including repeated positive lookups."""
    path = directory / "manifest.json"
    if sha256_file(path) != pin:
        raise ValueError("snapshot changed after replay")
    data = json.loads(path.read_bytes())
    if data["version"] != 1:
        raise ValueError("unknown snapshot layout")
    hashes = [row["sha256"] for row in data["files"] if row["sha256"] is not None]
    output = data["output_sha256"]
    sizes = {key: (directory / key).stat().st_size for key in {*hashes, output}}
    return dict(driver_sha256=data["driver_sha256"], output_sha256=output, missing=len(data["files"]) - len(hashes),
                lookups=len(hashes), unique_blob_bytes=sum(sizes.values()), image_bytes=sizes[output],
                replay_bytes=path.stat().st_size + sum(sizes[key] for key in hashes) + sizes[output],
                unchecked=data["unchecked"])


def measure(command, code, runs, timeout, env):
    # Measure wall time without a profiler. For RSS, GNU time's small parent
    # avoids counting this Python process's pre-exec heap in child's ru_maxrss.
    timer = shutil.which("time")
    if timer is None:
        raise RuntimeError("GNU time is required to measure peak RSS")

    def launch(argv):
        elapsed, status, drained, message = bench_exec.run(argv, cwd=Path.cwd(), environment=env, timeout=timeout)
        if status != code or not drained:
            raise RuntimeError(f"expected exit {code}, got {status}, drained={drained}: {message}")
        return elapsed

    wall = [launch(command) for _ in range(runs)]
    rss = []
    with tempfile.TemporaryDirectory() as temp:
        for run in range(runs):
            counter = Path(temp) / str(run)
            launch([timer, "-q", "-o", str(counter), "-f", "%M", *command])
            peak = int(counter.read_text())
            if peak <= 0:
                raise RuntimeError("missing peak RSS")
            rss.append(peak)
    return dict(wall_ms=wall, median_ms=statistics.median(wall), max_rss_kib=rss, peak_rss_kib=max(rss))


def replay(name, directory, pin, args, *, after=None, history=()):
    row = dict(application=name, pin=pin, status="blocked", blockers={})
    command = [str(args.validator.absolute()), "--replay-capture", str(directory.absolute()), pin]
    if after and history:
        raise ValueError("use one predecessor or one ordered history")
    prior = [after] if after else list(history)
    for path, digest in prior:
        command.extend(["--after", str(path.absolute()), digest])
    env = bench_env.controlled_environment()
    try:
        # Keep a complete untimed diagnostic. Only the Rust process classifies
        # the link. An output mismatch is distinct from a missing snapshot.
        run = subprocess.run(command, env=env, text=True, capture_output=True, timeout=args.timeout)
        code = run.returncode
        row.update(exit=code, diagnostic=(run.stdout + run.stderr).strip())
        if code not in (0, 1, 2):
            row["blockers"]["replay error"] = "high"
            return row
        # A rejected prefix prevented validation of the requested image.
        # It cannot count as a successful negative control for that image.
        if prior and run.stderr.startswith("prior capture "):
            row["blockers"]["failed prior validation"] = "high"
            return row
        row.update(bytes_read(directory, pin))
        if prior:
            records = [dict(pin=digest, **bytes_read(path, digest)) for path, digest in prior]
            if after:
                row["after"] = records[0]
            else:
                row["history"] = records
            row["replay_bytes"] += sum(item["replay_bytes"] for item in records)
        row["status"] = {0: "verified", 1: "contradiction", 2: "unsupported"}[code]
        if code == 0:
            matched = re.search(r"relocation fields, (\d+) bytes,", run.stdout)
            if not matched:
                raise ValueError("missing validator coverage counters")
            row["contribution_bytes"] = int(matched[1])
        elif code == 1:
            row["blockers"]["contradiction"] = "high"
            return row
        else:
            # A frozen command can carry options the hosted profile checks.
            # Only blame those options if Rust stopped at that boundary.
            if row["unchecked"] and row["diagnostic"].startswith("unsupported: unchecked output options"):
                for option in row["unchecked"]:
                    row["blockers"]["unchecked " + option] = "medium" if option == "--strip-debug" else "high"
            else:
                row["blockers"][row["diagnostic"]] = "high"
        if args.runs:
            row["samples"] = samples = measure(command, code, args.runs, args.timeout, env)
            if args.max_ms and samples["median_ms"] > args.max_ms:
                row["blockers"]["median wall budget exceeded"] = "low"
            if args.max_rss_kib and samples["peak_rss_kib"] > args.max_rss_kib:
                row["blockers"]["peak RSS budget exceeded"] = "low"
    except (OSError, RuntimeError, ValueError, subprocess.SubprocessError) as error:
        row["error"] = str(error)
        row["blockers"]["incomplete replay or measurement"] = "high"
    return row


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--json", type=Path, required=True)
    parser.add_argument("--inputs", type=Path, help="prepared Mold README corpus root")
    parser.add_argument("--workload", action="append", choices=WORKLOADS)
    parser.add_argument("--capture", nargs=3, metavar=("NAME", "DIR", "SHA256"), action="append", default=[])
    parser.add_argument("--after", nargs=3, metavar=("NAME", "DIR", "SHA256"), action="append", default=[],
                        help="prior capture for NAME, repeat oldest first")
    parser.add_argument("--validator", type=Path)
    parser.add_argument("--runs", type=int, default=3, help="samples per metric, 0 to skip measurements")
    parser.add_argument("--timeout", type=int, default=120, help="seconds per replay")
    parser.add_argument("--max-ms", type=float, help="limit median wall time per capture")
    parser.add_argument("--max-rss-kib", type=int, help="limit peak RSS per capture")
    args = parser.parse_args()
    if args.capture and not args.validator:
        parser.error("--capture requires --validator")
    if args.workload and not args.inputs:
        parser.error("--workload requires --inputs")
    if args.runs < 0 or args.timeout < 1:
        parser.error("expected a nonnegative sample count and positive timeout")
    for value in (args.max_ms, args.max_rss_kib):
        if value is not None and (not math.isfinite(value) or value <= 0 or args.runs < 3 or not args.capture):
            parser.error("budgets require a positive limit and at least three samples per capture")
    names = [name for name, _, _ in args.capture]
    if len(set(names)) != len(names) or set(names).intersection(WORKLOADS):
        parser.error("use distinct capture labels outside the reserved benchmark workload names")

    histories = defaultdict(list)
    for name, directory, pin in args.after:
        if name not in names:
            parser.error("--after requires a matching --capture name")
        histories[name].append((Path(directory), pin))

    applications = inventory(args.inputs, args.workload or WORKLOADS)
    report = dict(archive_md5=corpus.ARCHIVE_MD5, manifest_sha256=sha256_file(corpus.MOLD_MANIFEST),
                  workloads=applications, workload_blockers=ranked(applications))
    captures = []
    if args.capture:
        digest = sha256_file(args.validator)
        for name, directory, pin in args.capture:
            row = replay(name, Path(directory), pin, args, history=histories[name])
            captures.append(row)
            print(name, row["status"], row.get("samples", {}), flush=True)
        if sha256_file(args.validator) != digest:
            parser.error("validator changed during measurement")
        report.update(validator_sha256=digest, captures=captures, capture_blockers=ranked(captures),
                      max_ms=args.max_ms, max_rss_kib=args.max_rss_kib)
    save_json(args.json, report)
    print(f"{sum(r['status'] == 'inputs inventoried' for r in applications)}/7 application input sets inventoried;"
          f" {sum(r['status'] == 'verified' for r in captures)}/{len(captures)} local snapshots verified")
    if any(row["status"] == "blocked" for row in applications) or any(row["blockers"] for row in captures):
        return 1
    return 0 if args.inputs or captures else 2


if __name__ == "__main__":
    raise SystemExit(main())
