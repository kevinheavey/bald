#!/usr/bin/env python3
"""Bind Linux deep validation steps and optional full Kani run to one release candidate."""
import argparse
import json
import os
from pathlib import Path
import subprocess

from script_support import save_json, sha256_file

PROFILES = ("release", "static", "archives", "hosted", "cargo", "cross", "histories", "differential")
BINARIES = ("bald", "bald-elf", "LinkReferenceCaptureMain", "LinkReferenceCompare", "examples/link_snapshot")
TOOLS = ("rustc", "cargo", "gcc", "clang", "ld", "ld.lld", "musl-gcc")


def output(*command):
    return subprocess.check_output(command, text=True, timeout=60).strip()


def identity():
    revision = output("git", "rev-parse", "HEAD")
    if revision != os.environ["GITHUB_SHA"] or output("git", "status", "--porcelain", "-uno"):
        raise ValueError("candidate requires a clean checkout of the workflow SHA")
    return dict(revision=revision, run=os.environ["GITHUB_RUN_ID"], attempt=os.environ["GITHUB_RUN_ATTEMPT"],
                binaries={name: sha256_file(Path("target/release") / name) for name in BINARIES},
                lto_helper=sha256_file(Path("target/ci-test/libbald-lto.so")),
                tools={name: output(name, "--version").splitlines()[0]
                       for name in TOOLS})


def proof_result(revision, run, jobs):
    # Only scheduled and full manual runs select --all. A green changed-path
    # push may have run no validator proofs at all.
    if (run["head_sha"] != revision or run["path"] != ".github/workflows/kani.yml"
            or run["event"] not in ("schedule", "workflow_dispatch")):
        return "ineligible"
    if run["status"] != "completed":
        return "pending"
    if run["conclusion"] != "success":
        return run["conclusion"]
    options = [] if any(name.startswith("mutations (") for name in jobs) else ["--proofs-only"]
    matrix = json.loads(output("python3", "scripts/kani-changes.py", "--matrix", "--all", *options))
    shards = {f"crates ({row['index']})" for row in matrix["include"] if row["kind"] == "crates"}
    if not shards or jobs.get("plan") != "success":
        return "incomplete"
    for name in sorted(shards):
        if jobs.get(name) != "success":
            return jobs.get(name) or "missing"
    return "success"


def run_jobs(run_id):
    base = f"repos/{os.environ['GITHUB_REPOSITORY']}/actions/runs/{int(run_id)}"
    run = json.loads(output("gh", "api", base))
    # Pin a single attempt. A rerun of only failed jobs is insufficient.
    attempt = run["run_attempt"]
    data = json.loads(output("gh", "api", f"{base}/attempts/{attempt}/jobs?per_page=100"))
    jobs = {job["name"]: job["conclusion"] for job in data["jobs"]}
    if len(jobs) != len(data["jobs"]) or len(jobs) != data["total_count"]:
        raise ValueError("duplicate or truncated workflow jobs")
    # GitHub copies successful siblings into a partial retry with new job IDs
    # and the old start times. They did not execute in the selected attempt.
    if attempt > 1 and run["conclusion"] == "success" and any(
            job["conclusion"] == "success" and job["started_at"] < run["run_started_at"]
            for job in data["jobs"]):
        raise ValueError("partial rerun includes jobs from an earlier attempt")
    return run, jobs


def proofs(run_id, revision):
    run, jobs = run_jobs(run_id)
    return dict(run=run_id, attempt=run["run_attempt"], revision=run["head_sha"], jobs=jobs,
                result=proof_result(revision, run, jobs))


def check(path, expected_digest):
    if not expected_digest or sha256_file(path) != expected_digest:
        raise ValueError("candidate manifest digest mismatch")
    if json.loads(path.read_bytes()) != identity():
        raise ValueError("candidate binaries, tools, checkout or workflow attempt changed")


def finish(path, profiles, expected_digest, run_id):
    report = dict(revision=os.environ["GITHUB_SHA"], run=os.environ["GITHUB_RUN_ID"],
                  attempt=os.environ["GITHUB_RUN_ATTEMPT"], profiles=profiles,
                  validation_job=os.environ.get("VALIDATION_JOB") or "missing",
                  excluded=["Windows", "macOS"], harness_profile="ci-test", candidate="missing", proofs=dict(result="missing"))
    try:
        if expected_digest and path.exists():
            report["candidate"] = "changed"
            if sha256_file(path) == expected_digest:
                original = json.loads(path.read_bytes())
                report["manifest_sha256"] = expected_digest
                report["manifest"] = original
                observed = identity()
                if original == observed:
                    report["candidate"] = "verified"
                else:
                    report["observed"] = observed
        if run_id:
            report["proofs"] = dict(run=run_id, result="unavailable")
            report["proofs"] = proofs(run_id, os.environ["GITHUB_SHA"])
    finally:
        # The validation job also checks identity after its five profiles finish.
        complete = (report["candidate"] == "verified" and report["validation_job"] == "success"
                    and profiles == dict.fromkeys(PROFILES, "success"))
        report["accepted"] = complete and report["proofs"]["result"] == "success"
        save_json(path, report)
    # A regular deep dispatch collects evidence even without a proof run.
    # A candidate dispatch with a run ID requires all evidence to pass.
    return report["accepted"] if run_id else complete


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("path", type=Path)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--start", action="store_true")
    mode.add_argument("--check", action="store_true")
    args = parser.parse_args()
    if args.start:
        save_json(args.path, identity())
        print(sha256_file(args.path))
    elif args.check:
        check(args.path, os.environ.get("MANIFEST_SHA256"))
    else:
        profiles = {name: os.environ.get("PROFILE_" + name.upper()) or "missing" for name in PROFILES}
        if not finish(args.path, profiles, os.environ.get("MANIFEST_SHA256"), os.environ.get("KANI_RUN")):
            raise SystemExit("incomplete release candidate evidence, see the validator artifact")


if __name__ == "__main__":
    main()
