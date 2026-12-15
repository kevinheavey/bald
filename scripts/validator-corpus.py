#!/usr/bin/env python3
"""Inventory the pinned Linux corpus and measure independently sealed final links.

Use --linker with --inputs or --archive to check the requested pinned workloads.
Each --capture is a local snapshot with an out-of-band pin. It cannot
promote one of the seven benchmark workloads by borrowing its name.
"""
import argparse
from collections import Counter, defaultdict
from contextlib import nullcontext
import gzip
import hashlib
import json
import math
import os
from pathlib import Path
import shlex
import shutil
import statistics
import struct
import subprocess
import sys
import tarfile
import tempfile

import bench_env
import bench_exec
import large_cpp_corpus as corpus
from elf_facts import Elf, NotElf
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


def survey_options(row, rsp):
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
            survey_options(row, rsp)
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


def check_fields(counts):
    if "checked_relocations" in counts:
        table = counts["checked_relocations"]
        if (not isinstance(table, dict)
                or any(not kind.isdecimal() or str(int(kind)) != kind or not isinstance(row, dict) or not row
                       for kind, row in table.items())
                or any(not label or type(n) is not int or n <= 0
                       for row in table.values() for label, n in row.items())
                or type(counts.get("relocation_fields")) is not int
                or sum(sum(row.values()) for row in table.values()) != counts["relocation_fields"]):
            raise ValueError("inconsistent checked relocation inventory")


def check_stages(record):
    """Prior links must still contribute evidence when the last capture fails."""
    rows = record.get("stages")
    totals = record.get("verified_totals")
    if not isinstance(rows, list) or len(rows) != record["verified_links"] or not isinstance(totals, dict):
        raise ValueError("inconsistent stage count")
    expected = Counter()
    for n, stage in enumerate(rows, 1):
        if (not isinstance(stage, dict) or stage.get("stage") != n or not stage.get("established")
                or not isinstance(stage.get("options"), dict) or "checked_relocations" not in stage):
            raise ValueError("incomplete stage coverage")
        check_fields(stage)
        for name in ("input_operands", "selected_inputs", "file_bytes", "sections", "relocation_fields",
                     "contributed_bytes", "unwind_records", "dynamic_fields", "retained_relocations", "folded",
                     "excluded_debug_sections", "excluded_debug_fields", "excluded_debug_bytes"):
            if type(stage.get(name)) is not int or stage[name] < 0:
                raise ValueError(f"missing stage count for {name}")
            expected[name] += stage[name]
    if dict(expected) != totals or any(type(n) is not int for n in totals.values()):
        raise ValueError("inconsistent stage totals")
    if record["status"] == "verified":
        last = rows[-1]
        if (last["established"] != record["established"]
                or any(last.get(k) != value for k, value in record["counts"].items() if k != "symbols")):
            raise ValueError("inconsistent final stage")


def verdict(run, pins):
    """Reject process failures and a verdict for any other sequence of captures."""
    record = json.loads(run.stdout)
    codes = {"verified": 0, "contradiction": 1, "unsupported": 2, "invalid_input": 2,
             "missing_or_invalid_evidence": 3}
    if (not isinstance(record, dict) or record.get("schema") != "bald.validate.v1"
            or record.get("mode") != "capture" or record.get("target") != "x86_64-linux"
            or record.get("capture_sha256") != pins or record.get("planned_links") != len(pins)
            or codes.get(record.get("status")) != run.returncode or record.get("exit_code") != run.returncode):
        raise ValueError("mismatched replay verdict")
    if run.returncode == 0:
        if (record.get("failed_capture") is not None or record.get("verified_links") != len(pins)
                or not record.get("required") or record["required"] != record.get("established")
                or not isinstance(record.get("counts"), dict)
                or type(record["counts"].get("contributed_bytes")) is not int
                or record["counts"]["contributed_bytes"] < 0 or not record.get("summary")):
            raise ValueError("incomplete replay coverage")
        counts = record["counts"]
        check_fields(counts)
    else:
        index = record.get("failed_capture")
        if (type(index) is not int or not 1 <= index <= len(pins) or record.get("verified_links") != index - 1
                or not record.get("first_failure") or record.get("counts") is not None):
            raise ValueError("invalid replay failure")
    # Older v1 records have neither field.
    if "stages" in record or "verified_totals" in record:
        check_stages(record)
    return record


def capture_command(validator, directory, pin, prior):
    command = [str(validator.absolute()), "--replay-capture", str(directory.absolute()), pin]
    for path, digest in prior:
        command.extend(["--after", str(path.absolute()), digest])
    return command


def reduce_history(args, captures, failure):
    """Trim the suffix and drop predecessors while preserving the exact contradiction."""
    index = failure["failed_capture"] - 1
    target = captures[index]
    options = argparse.Namespace(validator=args.validator, timeout=args.timeout, runs=0)

    def reproduces(prior):
        row = replay("reduction", *target, options, history=prior)
        # replay leaves earlier failures blocked, including an identical
        # diagnostic on a different publication.
        return row["status"] == "contradiction" and row["diagnostic"] == failure["first_failure"]

    prior = captures[:index]
    if not reproduces(prior):
        return None
    if prior and reproduces([]):
        prior = []
    else:
        # Removing an older edit can make a previously needed step
        # dispensable. Restart after each successful deletion.
        while len(prior) > 1:
            for i in range(len(prior)):
                trial = prior[:i] + prior[i + 1:]
                if reproduces(trial):
                    prior = trial
                    break
            else:
                break
    return capture_command(args.validator, *target, prior)


def replay(name, directory, pin, args, *, after=None, history=()):
    row = dict(application=name, pin=pin, status="blocked", blockers={})
    if after and history:
        raise ValueError("use one predecessor or one ordered history")
    prior = [after] if after else list(history)
    row["planned_links"] = len(prior) + 1
    command = capture_command(args.validator, directory, pin, prior)
    env = bench_env.controlled_environment()
    try:
        # Keep a complete untimed diagnostic. Only the Rust process classifies
        # the link. An output mismatch is distinct from a missing snapshot.
        run = subprocess.run([command[0], "--json", *command[1:]], env=env, text=True,
                             capture_output=True, timeout=args.timeout)
        code = row["exit"] = run.returncode
        if code not in (0, 1, 2, 3):
            row.update(outcome="internal_error", diagnostic=run.stderr.strip())
            row["blockers"]["validator process failed"] = "high"
            return row
        record = verdict(run, [digest for _, digest in prior] + [pin])
        row.update(outcome=record["status"], diagnostic=record.get("first_failure") or record["summary"],
                   verdict=record)
        if code and record["failed_capture"] <= len(prior):
            row["blockers"]["failed prior validation"] = "high"
            return row
        if code == 3 or record["status"] == "invalid_input":
            row["blockers"][record["status"]] = "high"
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
            row["contribution_bytes"] = record["counts"]["contributed_bytes"]
        elif code == 1:
            row["blockers"]["contradiction"] = "high"
            return row
        else:
            # A frozen command can carry options the hosted profile checks.
            # Only blame those options if Rust stopped at that boundary.
            # Eligibility also checks symbol and placement policies. A
            # rejection there need not involve any of the output switches.
            output_options = ("unsupported: output options [", "unsupported: unchecked output options [")
            if (row["unchecked"] and (record.get("profile") or {}).get("options_eligible") is False
                    and row["diagnostic"].startswith(output_options)):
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
    except subprocess.TimeoutExpired as error:
        row.update(outcome="timeout", error=str(error))
        row["blockers"]["replay timeout"] = "high"
    except (OSError, RuntimeError, ValueError, subprocess.SubprocessError) as error:
        row.setdefault("outcome", "incomplete")
        row["error"] = str(error)
        row["blockers"]["incomplete replay or measurement"] = "high"
    return row


class ArchiveReader:
    """Hash the original compressed bytes, including gzip trailers and tar padding."""
    def __init__(self, source):
        self.source = source
        self.size = 0
        self.md5 = hashlib.md5(usedforsecurity=False)

    def read(self, size):
        chunk = self.source.read(size)
        self.size += len(chunk)
        if self.size > corpus.ARCHIVE_BYTES:
            raise ValueError("archive exceeds pinned size")
        self.md5.update(chunk)
        return chunk

    def verify(self):
        while self.read(1024 * 1024):
            pass
        if (self.size, self.md5.hexdigest()) != (corpus.ARCHIVE_BYTES, corpus.ARCHIVE_MD5):
            raise ValueError("incorrect upstream archive size or digest")


def unpack(source, name, scratch, pins):
    """Retain only this workload, checking every file against the SHA-256 pins before use."""
    expected = {key: value for key, value in pins.items() if key.startswith(name + "/")}
    reader = ArchiveReader(source)
    with tarfile.open(fileobj=reader, mode="r|gz") as bundle:
        for member in bundle:
            parts = Path(member.name).parts
            if parts[:2] != ("bench", name) or member.isdir():
                continue
            key = "/".join(parts[1:])
            if key not in expected or not (member.isfile() or member.islnk() or member.issym()):
                raise ValueError(f"unexpected archive member: {member.name}")
            bundle.extract(member, scratch, filter="data")
    reader.verify()
    root = scratch / "bench"
    if corpus.inventory(root, "mold-readme", [name]) != expected:
        raise ValueError("extracted workload differs from the pinned corpus")
    return root


def seal_workload(row, args, root, scratch, pins, linker_sha256):
    """Run the Mold comparison personality with the original response file."""
    name = row["workload"]
    cwd = (root / name).resolve(strict=True)
    driver = scratch / "ld.lld"
    driver.symlink_to(args.linker.resolve(strict=True))
    frozen, output, pin_file = scratch / "frozen", scratch / "app", scratch / "pin"
    # A relative output stays relative even for a replay using --chroot .
    argv = ["--no-incremental", "@rsp", "--no-fork", "-o", os.path.relpath(output, cwd)]
    row.update(driver=driver.name, argv=argv)
    # bench_exec drains the process group on timeout, including the linker.
    command = ["/bin/sh", "-c", 'exec "$@" > "$PIN"', "record", str(args.snapshot.resolve(strict=True)),
               "run", str(frozen), str(driver), *argv]
    _, code, drained, diagnostic = bench_exec.run(command, cwd=cwd, environment={"PIN": str(pin_file)},
                                                   timeout=args.timeout)
    if code or not drained:
        raise RuntimeError(f"snapshot failed ({code}, drained={drained}): {diagnostic.strip()}")
    pin = pin_file.read_text().strip()
    path = frozen / "manifest.json"
    if sha256_file(path) != pin:
        raise ValueError("snapshot pin mismatch")
    manifest = json.loads(path.read_bytes())
    record = dict(cwd=str(cwd), argv=argv, environment={})
    if (manifest["record"] != record or manifest["driver"] != str(driver)
            or manifest["driver_sha256"] != linker_sha256 or manifest["output_sha256"] != sha256_file(output)):
        raise ValueError("snapshot disagrees with the requested final link")
    # An unchanged inventory alone would allow a host library to satisfy a
    # lookup. Bind all positive observations, including nested response files,
    # scripts and thin members, to this workload at their actual paths.
    saw_rsp = False
    for observation in manifest["files"]:
        digest = observation["sha256"]
        if digest is None:
            continue
        relative = Path(observation["path"]).resolve(strict=True).relative_to(cwd)
        if pins.get(f"{name}/{relative}") != digest:
            raise ValueError(f"unpinned input: {relative}")
        saw_rsp |= relative == Path("rsp") and digest == row["rsp_sha256"]
    if not saw_rsp:
        raise ValueError("original response file missing from snapshot")
    output.unlink()
    return frozen, pin, manifest


def stale_startup(frozen, manifest, args):
    """Change one live startup instruction while retaining the original image and build ID."""
    inputs = manifest["files"]
    for name, section in [("Scrt1.o", ".text"), ("crti.o", ".init")]:
        matches = [f for f in inputs if f["sha256"] and Path(f["path"]).name == name]
        if matches:
            target, = matches
            break
    else:
        raise ValueError("missing expected startup object for the negative control")
    data = bytearray((frozen / target["sha256"]).read_bytes())
    text, = [s for s in Elf(data).sections if s["name"] == section and s["size"] and s["flags"] & 4]
    data[text["offset"]] ^= 1
    damaged = frozen.with_name("stale")
    damaged.mkdir()
    for blob in frozen.iterdir():
        if blob.name != "manifest.json":
            os.link(blob, damaged / blob.name)
    target["sha256"] = hashlib.sha256(data).hexdigest()
    with (damaged / target["sha256"]).open("xb") as file:
        file.write(data)
    path = damaged / "manifest.json"
    path.write_text(json.dumps(manifest))
    # Never benchmark a control, even if the checker mistakenly accepts it.
    options = argparse.Namespace(validator=args.validator, timeout=args.timeout, runs=0)
    return replay(f"stale {name} {section}", damaged, sha256_file(path), options)


def check_workloads(report, args):
    with gzip.open(corpus.MOLD_MANIFEST) as file:
        pins = json.load(file)["files"]
    selected = [r for r in report["workloads"] if r["workload"] in (args.workload or WORKLOADS)]
    report.update(linker_sha256=sha256_file(args.linker), snapshot_sha256=sha256_file(args.snapshot),
                  requested=[r["workload"] for r in selected])
    for row in selected:
        # Preserve earlier verdicts across interruption of a large replay.
        # Only main() publishes a final report after rechecking all tools.
        report.update(in_progress=row["workload"], workload_blockers=ranked(selected))
        save_json(args.json, report)
        phase = "archive extraction"
        try:
            with tempfile.TemporaryDirectory() as tmp:
                scratch = Path(tmp).resolve()
                root = args.inputs
                if args.archive:
                    source = nullcontext(sys.stdin.buffer) if args.archive == Path("-") else args.archive.open("rb")
                    row["blockers"].clear()
                    with source as stream:
                        root = unpack(stream, row["workload"], scratch, pins)
                    row["inventory_sha256"] = report["manifest_sha256"]
                    survey_options(row, root / row["workload"] / "rsp")
                if row["status"] != "inputs inventoried":
                    print(row["workload"], row["status"], row.get("diagnostic", ""), flush=True)
                    continue
                row["status"] = "blocked"
                row["blockers"].pop("no sealed final link")
                row["option_hints"] = row["blockers"]
                row["blockers"] = {}
                phase = "capture"
                frozen, pin, manifest = seal_workload(row, args, root, scratch, pins, report["linker_sha256"])
                phase = "replay"
                result = row["replay"] = replay(row["application"], frozen, pin, args)
                row["blockers"].update(result["blockers"])
                if result["status"] != "verified":
                    row["status"] = result["status"]
                else:
                    phase = "negative control"
                    control = row["control"] = stale_startup(frozen, manifest, args)
                    if control["status"] != "contradiction" or "unrelocated byte" not in control["diagnostic"]:
                        row["blockers"]["expected stale startup byte contradiction"] = "high"
                    if not row["blockers"]:
                        row["status"] = "verified"
        except (OSError, RuntimeError, ValueError, EOFError, tarfile.TarError, NotElf, struct.error, IndexError) as error:
            row.update(status="blocked", diagnostic=str(error))
            row["blockers"][f"failed {phase}"] = "high"
        detail = row.get("diagnostic") or ", ".join(row["blockers"]) or "stale startup rejected"
        print(row["workload"], row["status"], detail, flush=True)
    if sha256_file(args.linker) != report["linker_sha256"] or sha256_file(args.snapshot) != report["snapshot_sha256"]:
        raise RuntimeError("linker or snapshot tool changed during measurement")
    report.pop("in_progress")
    report.update(workload_blockers=ranked(selected), workload_results=Counter(r["status"] for r in selected))


def scorecard(report):
    """Count requested sequences separately from their links and negative controls."""
    records = {}
    for entry in [*report["workloads"], *report.get("captures", [])]:
        original = "workload" in entry
        name = entry["workload"] if original else entry["application"]
        if original and name not in report.get("requested", []):
            continue
        row = entry.get("replay", {}) if original else entry
        proof = row.get("verdict", {})
        complete = entry["status"] == "verified" and not entry["blockers"]
        records[name] = dict(
            status=entry["status"], complete=complete, attempted=bool(row),
            planned_links=row.get("planned_links", 1), verified_links=proof.get("verified_links"),
            pins=proof.get("capture_sha256"), established=proof.get("established", []),
            counts=proof.get("counts"), excluded=proof.get("excluded"), stages=proof.get("stages"),
            measurements={k: row["samples"][k] for k in ("median_ms", "peak_rss_kib") if k in row.get("samples", {})},
        )
    rows = list(records.values())
    return dict(schema="bald.corpus.v1", sequences=records, planned=len(rows),
                attempted=sum(r["attempted"] for r in rows), complete=sum(r["complete"] for r in rows),
                planned_links=sum(r["planned_links"] for r in rows),
                verified_links=sum(r["verified_links"] or 0 for r in rows),
                unknown_progress=sum(r["attempted"] and r["verified_links"] is None for r in rows))


def compare(previous, current):
    """Only compare measurements of identical snapshots, including the predecessor chain."""
    lost, deltas = {}, {}
    for name, old in previous["sequences"].items():
        if not old["complete"]:
            continue
        new = current["sequences"].get(name)
        if not new or not new["complete"]:
            lost[name] = "missing or incomplete"
            continue
        if new["pins"] != old["pins"]:
            lost[name] = "changed captures"
            continue
        if (not set(old["established"]).issubset(new["established"])
                or any(new["counts"].get(k) != v or k not in new["counts"] for k, v in old["counts"].items())
                or new["excluded"] != old["excluded"]
                or old.get("stages") is not None and old["stages"] != new.get("stages")):
            lost[name] = "changed coverage"
        prior, now = old["measurements"], new["measurements"]
        if prior.keys() - now.keys():
            lost.setdefault(name, "missing measurements")
        deltas[name] = {k: now[k] - prior[k] for k in prior.keys() & now.keys()}
    return dict(review=lost, measurement_deltas=deltas)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--json", type=Path, required=True)
    parser.add_argument("--baseline", type=Path, help="fail on missing or changed previously verified coverage")
    inputs = parser.add_mutually_exclusive_group()
    inputs.add_argument("--inputs", type=Path, help="prepared Mold README corpus root")
    inputs.add_argument("--archive", type=Path, help="pinned bench.tar.gz file, or - for a single workload on stdin")
    parser.add_argument("--workload", action="append", choices=WORKLOADS)
    parser.add_argument("--capture", nargs=3, metavar=("NAME", "DIR", "SHA256"), action="append", default=[])
    parser.add_argument("--after", nargs=3, metavar=("NAME", "DIR", "SHA256"), action="append", default=[],
                        help="prior capture for NAME, repeat oldest first")
    parser.add_argument("--reduce-history", action="store_true",
                        help="replay shorter histories and record an argv reproducing the first contradiction")
    parser.add_argument("--linker", type=Path, help="run the pinned workload gate with this Bald executable")
    parser.add_argument("--snapshot", type=Path, help="link_snapshot example binary for --linker")
    parser.add_argument("--validator", type=Path)
    parser.add_argument("--runs", type=int, default=3, help="samples per metric, 0 to skip measurements")
    parser.add_argument("--timeout", type=int, default=120, help="seconds per replay")
    parser.add_argument("--max-ms", type=float, help="limit median wall time per capture")
    parser.add_argument("--max-rss-kib", type=int, help="limit peak RSS per capture")
    args = parser.parse_args()
    if args.archive == Path("-") and len(args.workload or []) != 1:
        parser.error("streaming from stdin requires exactly one --workload")
    if args.archive or args.linker or args.snapshot:
        if not ((args.inputs or args.archive) and args.linker and args.snapshot and args.validator):
            parser.error("workload replay requires --inputs or --archive, plus --linker, --snapshot and --validator")
    if args.reduce_history and not args.after:
        parser.error("--reduce-history requires --after")
    if args.capture and not args.validator:
        parser.error("--capture requires --validator")
    if args.workload and not (args.inputs or args.archive):
        parser.error("--workload requires --inputs or --archive")
    if args.runs < 0 or args.timeout < 1:
        parser.error("expected a nonnegative sample count and positive timeout")
    for value in (args.max_ms, args.max_rss_kib):
        if value is not None and (not math.isfinite(value) or value <= 0 or args.runs < 3
                                  or not (args.capture or args.linker)):
            parser.error("budgets require a positive limit and at least three samples per capture")
    names = [name for name, _, _ in args.capture]
    if len(set(names)) != len(names) or set(names).intersection(WORKLOADS):
        parser.error("use distinct capture labels outside the reserved benchmark workload names")

    histories = defaultdict(list)
    for name, directory, pin in args.after:
        if name not in names:
            parser.error("--after requires a matching --capture name")
        histories[name].append((Path(directory), pin))

    if args.baseline:
        if args.baseline.resolve() == args.json.resolve():
            parser.error("keep the reviewed baseline separate from the new report")
        previous = json.loads(args.baseline.read_bytes())
        if (previous.get("scorecard", {}).get("schema") != "bald.corpus.v1" or "in_progress" in previous
                or previous["scorecard"] != scorecard(previous)):
            parser.error("expected a completed corpus report with consistent totals")
    applications = inventory(args.inputs, args.workload or WORKLOADS)
    report = dict(archive_md5=corpus.ARCHIVE_MD5, manifest_sha256=sha256_file(corpus.MOLD_MANIFEST),
                  workloads=applications, workload_blockers=ranked(applications))
    captures = []
    if args.capture or args.linker:
        digest = sha256_file(args.validator)
        report.update(validator_sha256=digest, max_ms=args.max_ms, max_rss_kib=args.max_rss_kib)
        if args.linker:
            check_workloads(report, args)
        for name, directory, pin in args.capture:
            row = replay(name, Path(directory), pin, args, history=histories[name])
            if args.reduce_history and histories[name] and row.get("outcome") == "contradiction":
                chain = [*histories[name], (Path(directory), pin)]
                row["reduced_argv"] = reduce_history(args, chain, row["verdict"])
            captures.append(row)
            print(name, row["status"], row.get("samples", {}), flush=True)
        if sha256_file(args.validator) != digest:
            parser.error("validator changed during measurement")
        report.update(captures=captures, capture_blockers=ranked(captures))
    report["scorecard"] = scorecard(report)
    if args.baseline:
        report["comparison"] = compare(previous["scorecard"], report["scorecard"])
        report["comparison"]["validator_sha256"] = previous.get("validator_sha256")
    save_json(args.json, report)
    if args.baseline and report["comparison"]["review"]:
        print("Coverage requires review", report["comparison"]["review"], file=sys.stderr)
        return 1
    print(f"{sum('inventory_sha256' in r for r in applications)}/7 application input sets inventoried;"
          f" {sum(r['status'] == 'verified' for r in applications)}/7 workload checks passed;"
          f" {sum(r['status'] == 'verified' for r in captures)}/{len(captures)} local snapshots verified")
    if args.linker and report["workload_results"]["verified"] != len(report["requested"]):
        return 1
    if any(row["status"] == "blocked" for row in applications) or any(row["blockers"] for row in captures):
        return 1
    return 0 if args.inputs or args.archive or captures else 2


if __name__ == "__main__":
    raise SystemExit(main())
