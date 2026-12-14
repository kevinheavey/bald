#!/usr/bin/env python3
"""Repeat trusted Linux Cargo self-link edits and measure continuous validator replay.

Use a scratch filesystem supporting in-place publication. Only the reports
survive cleanup. Scratch counts allocated blocks for retained files, counting
hard links once, not the peak during compilation. RSS includes the allocator.
"""
import argparse
from contextlib import nullcontext
import hashlib
import json
from pathlib import Path
import statistics
import subprocess
import sys
import tempfile
import time

from script_support import positive_int, save_json, sha256_file
from static_elf_verification import require

SCRIPTS = Path(__file__).resolve().parent
STAGES = ("original", "cold", "noop", "leaf", "dependency", "restart")
METRICS = ("load_ms", "validate_ms", "process_peak_kib", "rss_after_image_drop_kib", "prefix_allocated_bytes")


def allocated(root, seen):
    """Additional allocated bytes, without following links to tools outside scratch."""
    info = root.lstat()
    identity = info.st_dev, info.st_ino
    if identity in seen:
        return 0
    seen.add(identity)
    size = 512 * info.st_blocks
    if not root.is_symlink() and root.is_dir():
        size += sum(allocated(child, seen) for child in root.iterdir())
    return size


def checked_stages(history, package, direction, pin, tools, output=None):
    expected = dict(package=package, pin=pin, linker_sha256=tools["linker"], share_inputs=True,
                    edit_function=direction)
    if output is not None:
        expected["output_dir"] = str(output)
    require(history["origin"] == expected and history["validator_sha256"] == tools["validator"],
            "history does not belong to this capture and toolchain")
    stages = history["stages"]
    require(tuple(s["stage"] for s in stages) == STAGES and stages[0]["pin"] == pin, "wrong history sequence")
    require(stages[1]["pin"] == stages[2]["pin"] and stages[4]["pin"] == stages[5]["pin"],
            "no-op or restart changed the capture")
    routes = [s["route"] for s in stages[1:]]
    # The smaller CLI used for smoke runs can take a full dependency link.
    allowed = ("patch-link", "replace-link", "startup") if package == "bald-lto-build" else ("replace-link",)
    require(routes[:3] == ["startup", "null-link", "replace-link"] and routes[3] in allowed and routes[4] == "null-link",
            f"unexpected {package} routes {routes}")
    for stage in stages:
        row = stage["validation"]
        require(row["status"] == "verified" and not row["blockers"] and row["pin"] == stage["pin"],
                f"{stage['stage']}: missing validation")
        if stage["stage"] in ("leaf", "dependency"):
            stale = stage["stale"]
            require(stale["status"] == "contradiction" and "error" not in stale,
                    f"{stage['stage']}: stale image escaped")
    return stages[1:]


def measure(profiler, capture, work, stages, steady=0, output=None):
    last = stages[-1]
    args = [profiler, work / last["stage"], last["pin"]]
    for stage in [*stages[:-1], *([last] * steady)]:
        args.extend(["--after", work / stage["stage"], stage["pin"]])
    result = json.loads(subprocess.check_output(args))
    if steady:
        # Recheck exactly the same publication. The distinct label keeps these
        # observations out of link counts and route frequencies.
        rows = result["stages"][len(stages):]
        require(len(rows) == steady, "incomplete steady replay")
        for i, row in enumerate(rows, len(stages) + 1):
            require((row["stage"], row["pin"], row["image_bytes"]) ==
                    (i, last["pin"], last["validation"]["image_bytes"]), "changed steady replay")
        result["stages"] = result["stages"][:len(stages)]
        result["steady"] = dict(replays=rows)
        # Compare disjoint quartiles to reduce sensitivity to allocator noise.
        width = max(1, len(rows) // 4)
        for field in ("rss_after_image_drop_kib", "load_ms", "validate_ms"):
            values = [r[field] for r in rows]
            start, end = statistics.median(values[:width]), statistics.median(values[-width:])
            result["steady"][field] = dict(first=start, last=end, delta=end-start, maximum=max(values))
    seen = set()
    size = allocated(capture, seen)
    for i, (stage, row) in enumerate(zip(stages, result["stages"], strict=True), 1):
        label = stage["stage"]
        require((row["stage"], row["pin"], row["image_bytes"]) ==
                (i, stage["pin"], stage["validation"]["image_bytes"]), f"{label}: wrong profile capture")
        size += allocated(work / label, seen)
        row.update(stage=label, route=stage["route"], prefix_allocated_bytes=size,
                   validation=stage["validation"])
        if stage.get("fallback"):
            row["fallback"] = stage["fallback"]
        if "stale" in stage:
            row["stale"] = stage["stale"]
    # Do not skip the non-capture part of work, including the live image and cache.
    result["retained_allocated_bytes"] = size + allocated(work, seen)
    if output is not None:
        result["output_allocated_bytes"] = allocated(output, seen)
        result["retained_allocated_bytes"] += result["output_allocated_bytes"]
    return result


def summary(trials):
    groups = {}
    for trial in trials:
        for row in trial["stages"]:
            key = trial["direction"], row["stage"], row["route"]
            groups.setdefault(key, []).append(row)
    rows = []
    for (direction, label, route), samples in groups.items():
        group = dict(direction=direction, stage=label, route=route, count=len(samples))
        for field in METRICS:
            values = [s[field] for s in samples]
            group[field] = dict(median=statistics.median(values), maximum=max(values))
        rows.append(group)
    return rows


def release_rows(report):
    """Recheck the per-publication evidence before using a prior run for comparison."""
    trials = report["trials"]
    require(report["status"] == "verified" and len(trials) == report["completed"] == report["planned"]
            and len(trials) > 0 and len(trials) % 2 == 0 and "current" not in report, "incomplete scale report")
    rows = {}
    for i, trial in enumerate(trials):
        direction = ("add", "remove")[i % 2]
        require(trial["direction"] == direction and trial["repetition"] == i // 2 + 1, "wrong trial order")
        require([s["stage"] for s in trial["stages"]] == list(STAGES[1:]), "missing publication")
        for stage in trial["stages"]:
            verified = stage["validation"]
            require(verified["status"] == "verified" and not verified["blockers"]
                    and verified["pin"] == stage["pin"], "incomplete validation")
            if stage["stage"] in ("leaf", "dependency"):
                require(stage["stale"]["status"] == "contradiction" and "error" not in stage["stale"],
                        "missing stale control")
            rows[f'{direction}/{trial["repetition"]}/{stage["stage"]}'] = stage
    return rows


def compare(previous, current):
    """Review route drift even if the fallback itself validated successfully."""
    require(previous["package"] == current["package"], "different scale packages")
    before, after = release_rows(previous), release_rows(current)
    review, changes, deltas = {}, {}, {}
    for key, old in before.items():
        new = after.get(key)
        if new is None:
            review[key] = ["missing publication"]
            continue
        reasons = []
        if old["route"] != new["route"] or old.get("fallback") != new.get("fallback"):
            changes[key] = [dict(route=row["route"], fallback=row.get("fallback")) for row in (old, new)]
            reasons.append("route changed")
        a, b = (row["validation"]["verdict"] for row in (old, new))
        if not set(a["established"]).issubset(b["established"]) or a["excluded"] != b["excluded"]:
            reasons.append("changed obligations or exclusions")
        if (any(b["counts"].get(field) != count for field, count in a["counts"].items())
                or a.get("stages") is not None and a["stages"] != b.get("stages")):
            reasons.append("changed coverage")
        if reasons:
            review[key] = reasons
        if old["pin"] == new["pin"] and key not in changes:
            deltas[key] = {k: new[k] - old[k] for k in METRICS}
    if current["steady_replays"] < previous["steady_replays"]:
        review["steady_replays"] = ["fewer replays"]
    return dict(previous_tools_sha256=previous["tools_sha256"], review=review, route_changes=changes,
                matched_pin_deltas=deltas, planned_links=current["planned"] * (len(STAGES)-1),
                verified_links=len(after))


def run(args, root, report):
    tools = {key: getattr(args, key).resolve(strict=True) for key in ("linker", "validator", "snapshot", "profiler")}

    def identities():
        return {key: sha256_file(tool) for key, tool in tools.items()}

    report["tools_sha256"] = identities()
    common = ["--package", args.package, "--linker", tools["linker"],
              "--validator", tools["validator"], "--snapshot", tools["snapshot"]]
    capture = root / "capture"
    record = root / "capture.json"
    report["current"] = dict(phase="capture")
    save_json(args.json, report)
    try:
        subprocess.run([sys.executable, SCRIPTS / "capture-validator-cargo.py", *common, "--runs", "0",
                        "--destination", capture, "--json", record], check=True)
    finally:
        if record.exists():
            report["capture"] = json.loads(record.read_bytes())
    pin = report["capture"]["pin"]
    require(pin == sha256_file(capture / "manifest.json") and report["capture"]["status"] == "verified",
            "unverified original capture")
    report["capture_allocated_bytes"] = allocated(capture, set())
    for repetition in range(1, args.repetitions + 1):
        for direction in ("add", "remove"):
            current = report["current"] = dict(phase="edits", direction=direction, repetition=repetition)
            save_json(args.json, report)
            print(f"{direction} {repetition}/{args.repetitions}", flush=True)
            live = tempfile.TemporaryDirectory(dir=args.output_scratch) if args.output_scratch else nullcontext()
            with tempfile.TemporaryDirectory(dir=root) as tmp, live as separate:
                output = Path(separate).resolve() / "live" if separate else None
                placement = ["--output-dir", output] if output else []
                work = Path(tmp) / "work"
                history = work / "history.json"
                start = time.monotonic()
                try:
                    subprocess.run([sys.executable, SCRIPTS / "verify-validator-cargo-edits.py", *common,
                                    "--capture", capture, "--pin", pin, "--work", work, "--share-inputs",
                                    "--edit-function", direction, "--stale-controls", *placement], check=True)
                    elapsed = time.monotonic() - start
                    data = history.read_bytes()
                    stages = checked_stages(json.loads(data), args.package, direction, pin, report["tools_sha256"], output)
                    current["phase"] = "profile"
                    save_json(args.json, report)
                    trial = measure(tools["profiler"], capture, work, stages, args.steady_replays, output)
                    if args.max_growth_kib is not None:
                        current["steady"] = trial["steady"]
                        require(trial["steady"]["rss_after_image_drop_kib"]["delta"] <= args.max_growth_kib,
                                "steady replay RSS growth exceeded budget")
                    require(identities() == report["tools_sha256"], "tool changed during scale run")
                except Exception:
                    if history.exists():
                        current["history"] = json.loads(history.read_bytes())
                    raise
                trial.update(direction=direction, repetition=repetition, edit_harness_seconds=elapsed,
                             history_sha256=hashlib.sha256(data).hexdigest())
                report["trials"].append(trial)
                report["summary"] = summary(report["trials"])
                report["completed"] += 1
                del report["current"]
                save_json(args.json, report)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("linker", "snapshot", "validator", "profiler", "json"):
        parser.add_argument("--" + name, type=Path, required=True)
    parser.add_argument("--baseline", type=Path, help="review route and coverage changes since this scale report")
    parser.add_argument("--package", choices=("bald", "bald-lto-build"), default="bald")
    parser.add_argument("--repetitions", type=positive_int, default=3, help="histories per direction")
    parser.add_argument("--scratch", type=Path, help="existing directory for captures and build artifacts")
    parser.add_argument("--output-scratch", type=Path,
                        help="separate parent for live images and caches on a filesystem supporting replacement")
    parser.add_argument("--steady-replays", type=positive_int, default=0,
                        help="extra rechecks of the unchanged last capture in the same Rust process")
    parser.add_argument("--max-growth-kib", type=positive_int, help="limit the median RSS increase between quartiles")
    args = parser.parse_args()
    if args.steady_replays and not 4 <= args.steady_replays <= 256:
        parser.error("use 4–256 steady replays")
    if args.max_growth_kib is not None and args.steady_replays < 12:
        parser.error("a growth budget requires at least 12 steady replays")

    if args.baseline:
        if args.baseline.resolve() == args.json.resolve():
            parser.error("keep the baseline separate from the new report")
        try:
            previous = json.loads(args.baseline.read_bytes())
            release_rows(previous)
            require(previous["package"] == args.package, "different scale packages")
        except (OSError, ValueError, KeyError, TypeError) as error:
            parser.error(f"invalid scale baseline: {error}")
    report = dict(package=args.package, planned=args.repetitions * 2, completed=0, trials=[], status="running")
    report.update(steady_replays=args.steady_replays, max_growth_kib=args.max_growth_kib)
    try:
        with tempfile.TemporaryDirectory(dir=args.scratch) as root:
            run(args, Path(root).resolve(), report)
        report["status"] = "verified"
        if args.baseline:
            report["comparison"] = compare(previous, report)
    except (OSError, ValueError, KeyError, TypeError, subprocess.SubprocessError) as error:
        report.update(status="failed", error=str(error))
        save_json(args.json, report)
        print(error, file=sys.stderr)
        return 1
    save_json(args.json, report)
    if report.get("comparison", {}).get("review"):
        print("Scale results require review", report["comparison"]["review"], file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
