"""Join completed Linux and Kani evidence without building or running the binaries."""
import argparse
import hashlib
import io
import json
import os
from pathlib import Path
import re
import subprocess
import zipfile

from script_support import load_script, save_json

candidate = load_script("verify-validator-candidate.py")
THEOREM_JOBS = tuple(f"relr-theorem ({suite})" for suite in (
    "static", "dynamic", "formats pe", "formats wasm macho", "machines"))
LINUX_JOBS = ("release", "validation", "validation-cargo", "histories-cargo", "histories-native", "histories-pe",
              "differential", "candidate")


def linux_report(run):
    """Read only the report from the selected run's latest successful attempt."""
    name = f"validator-candidate-{run['head_sha']}-{run['run_attempt']}"
    base = f"repos/{os.environ['GITHUB_REPOSITORY']}/actions"
    data = json.loads(candidate.output("gh", "api", f"{base}/runs/{run['id']}/artifacts?name={name}"))
    if data["total_count"] != 1 or len(data["artifacts"]) != 1:
        raise ValueError("missing or ambiguous Linux candidate artifact")
    artifact = data["artifacts"][0]
    if (artifact["name"] != name or artifact["expired"] or artifact["workflow_run"]["id"] != run["id"]
            or artifact["workflow_run"]["head_sha"] != run["head_sha"]):
        raise ValueError("wrong or expired Linux candidate artifact")
    archive = subprocess.check_output(["gh", "api", f"{base}/artifacts/{artifact['id']}/zip"], timeout=60)
    if artifact["digest"] != "sha256:" + hashlib.sha256(archive).hexdigest():
        raise ValueError("Linux candidate artifact digest mismatch")
    with zipfile.ZipFile(io.BytesIO(archive)) as bundle:
        if bundle.namelist() != ["candidate.json"]:
            raise ValueError("expected only candidate.json in the Linux report")
        report = json.loads(bundle.read("candidate.json"))
    return report, dict(id=artifact["id"], digest=artifact["digest"])


def check_report(report, run):
    identity = dict(revision=run["head_sha"], run=str(run["id"]), attempt=str(run["run_attempt"]))
    manifest = report["manifest"]
    for record in (report, manifest):
        if any(record.get(key) != value for key, value in identity.items()):
            raise ValueError("Linux evidence is for a different revision, run or attempt")
    if (report["candidate"] != "verified" or report["validation_job"] != "success"
            or report["profiles"] != dict.fromkeys(candidate.PROFILES, "success")):
        raise ValueError("incomplete Linux validation")
    # Reconstruct the original manifest bytes written by script_support.save_json.
    content = (json.dumps(manifest, indent=2) + "\n").encode()
    if hashlib.sha256(content).hexdigest() != report["manifest_sha256"]:
        raise ValueError("Linux manifest digest mismatch")
    if (set(manifest["binaries"]) != set(candidate.BINARIES)
            or not all(re.fullmatch("[0-9a-f]{64}", value)
                       for value in [*manifest["binaries"].values(), manifest["lto_helper"]])
            or not all(manifest["tools"].get(tool) for tool in candidate.TOOLS)):
        raise ValueError("incomplete Linux candidate manifest")


def accept(linux_id, kani_id, revision):
    linux, jobs = candidate.run_jobs(linux_id)
    repository = os.environ["GITHUB_REPOSITORY"]
    if (linux["path"] != ".github/workflows/deep-validation.yml" or linux["event"] != "workflow_dispatch"
            or linux["head_repository"]["full_name"] != repository or linux["head_branch"] != os.environ["GITHUB_REF_NAME"]
            or linux["head_sha"] != revision or linux["status"] != "completed" or linux["conclusion"] != "success"
            or any(jobs.get(name) != "success" for name in LINUX_JOBS)):
        raise ValueError("expected successful Linux deep validation on this branch and revision")
    report, artifact = linux_report(linux)
    check_report(report, linux)
    kani, shards = candidate.run_jobs(kani_id)
    if (kani["head_repository"]["full_name"] != repository
            or any(shards.get(name) != "success" for name in THEOREM_JOBS)
            or candidate.proof_result(revision, kani, shards) != "success"):
        raise ValueError("expected a successful full Kani run on the Linux revision")
    report["proofs"] = dict(run=str(kani["id"]), attempt=kani["run_attempt"], revision=revision,
                            jobs=shards, result="success")
    report["linux_artifact"] = artifact
    report["verification"] = dict(run=os.environ["GITHUB_RUN_ID"], attempt=os.environ["GITHUB_RUN_ATTEMPT"],
                                  revision=os.environ["GITHUB_SHA"])
    report["accepted"] = True
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("path", type=Path)
    args = parser.parse_args()
    revision = candidate.output("git", "rev-parse", "HEAD")
    report = accept(os.environ["LINUX_RUN"], os.environ["KANI_RUN"], revision)
    save_json(args.path, report)


if __name__ == "__main__":
    main()
