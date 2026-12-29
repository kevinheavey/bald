"""Trusted main workflow. Collect, check and upload are separate steps on two runners."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import dataset
from corpus_store import DATASET, PACK, ask_hub, sha256

CHECKED = dataset.ROOT / "checked"
REPO = dataset.REPOSITORY
PROBE = re.compile(r"vcpkg-corpus-results-(x64|arm64)-dynamic-probe-system")


def api(path):
    return json.loads(subprocess.check_output(["gh", "api", f"repos/{REPO}/actions/{path}"]))


def trusted(run):
    # One port that does not build or that differs makes a run fail. The links of its other ports are still whole.
    return (run["path"] == ".github/workflows/vcpkg-corpus.yml" and run["head_branch"] == "main"
            and run["head_repository"]["full_name"] == REPO and run["event"] == "workflow_dispatch"
            and run["conclusion"] in ("success", "failure"))


def artifacts(number):
    data = api(f"runs/{number}/artifacts?per_page=100")
    if data["total_count"] > 100:
        sys.exit("too many artifacts for one capture")
    return {a["name"] for a in data["artifacts"] if not a["expired"]}


def download(number, *patterns):
    command = ["gh", "run", "download", str(number), "--repo", REPO, "--dir", dataset.ROOT / "captures" / str(number)]
    for pattern in patterns:
        command.extend(["--pattern", pattern])
    subprocess.run(command, check=True)


def collect():
    numbers = os.environ["RUNS"].split()
    if not numbers or not all(n.isdecimal() for n in numbers):
        sys.exit("expected numeric run IDs")
    probes = set()
    for number in dict.fromkeys(numbers):
        if not trusted(api(f"runs/{number}")):
            sys.exit(f"not a finished main capture: {number}")
        names = artifacts(number)
        if any(name.startswith("vcpkg-corpus-links-") for name in names):
            download(number, "vcpkg-corpus-links-*", "vcpkg-corpus-results-*")
            probes.update(name for name in names if PROBE.fullmatch(name))
    if not (dataset.ROOT / "captures").exists():
        print("no capture artifacts")
        return
    if len(probes) < 2:
        runs = api("workflows/vcpkg-corpus.yml/runs?branch=main&status=success&per_page=50")
        for run in runs["workflow_runs"]:
            if not trusted(run):
                continue
            found = {name for name in artifacts(run["id"]) if PROBE.fullmatch(name)} - probes
            if found:
                download(run["id"], *sorted(found))
                probes.update(found)
            if len(probes) == 2:
                break


def current():
    revision = json.loads(ask_hub(f"api/datasets/{DATASET}")[0])["sha"]
    sums = ask_hub(f"datasets/{DATASET}/resolve/{revision}/vcpkg/SHA256SUMS")[0]
    return revision, sums


def prepare():
    if not (dataset.ROOT / "captures").exists():
        return
    import check
    machines, _, _ = dataset.microsoft()
    for (triplet, _), (_, capture, _) in dataset.captured()[0].items():
        tools = dataset.tools_of(capture)
        inventory = machines[dataset.machine_of(triplet)]
        if not any(all(row[k] == tools[k] for k in ("sdk", "toolset")) for row in inventory.values()):
            sys.exit("capture needs a matching probe:system run")
    # Always extend the live corpus. The replay pin in Git may be several publications behind.
    revision, sums = current()
    dataset.CORPUS.pin = dataset.ROOT / "base.json"
    dataset.CORPUS.pin.write_text(json.dumps(dict(revision=revision, sums=hashlib.sha256(sums).hexdigest())))
    CHECKED.mkdir()
    dataset.publish(CHECKED)
    if not (CHECKED / "data").exists():
        print("no new objects to publish")
        return
    check.check(CHECKED)
    with open(os.environ["GITHUB_OUTPUT"], "a") as outputs:
        print("base=" + hashlib.sha256(sums).hexdigest(), file=outputs)


def payload(old):
    def entries(data):
        return dict(reversed(line.split("  ", 1)) for line in data.decode().splitlines())

    sums = entries((CHECKED / "SHA256SUMS").read_bytes())
    previous = entries(old)
    required = {*dataset.TABLES, "README.md", "LICENSES.md"}
    files = {p.relative_to(CHECKED).as_posix() for p in CHECKED.rglob("*") if p.is_file()}
    if not required <= files or files - {"SHA256SUMS"} - sums.keys():
        sys.exit("incomplete or unexpected files")
    for name, digest in previous.items():
        if re.fullmatch(PACK, name) and sums.get(name) != digest:
            sys.exit("would change an existing pack")
    for name, digest in sums.items():
        if name not in required and not re.fullmatch(PACK, name):
            sys.exit("unexpected upload path")
        if name in files:
            if sha256(CHECKED / name) != digest:
                sys.exit("artifact checksum mismatch")
        elif previous.get(name) != digest:
            sys.exit("missing new pack")
    return sorted(files)


def upload():
    if not os.environ.get("HF_TOKEN"):
        sys.exit("set HF_TOKEN in the vcpkg-publish environment")
    from huggingface_hub import CommitOperationAdd, HfApi
    revision, old = current()
    if hashlib.sha256(old).hexdigest() != os.environ["BASE"]:
        sys.exit("vcpkg changed during preparation, rerun from the beginning")
    changes = [CommitOperationAdd(path_in_repo="vcpkg/" + name, path_or_fileobj=CHECKED / name) for name in payload(old)]
    result = HfApi().create_commit(repo_id=DATASET, repo_type="dataset", operations=changes, parent_commit=revision,
                                   commit_message="Add checked Windows linker captures")
    sums = ask_hub(f"datasets/{DATASET}/resolve/{result.oid}/vcpkg/SHA256SUMS")[0]
    if sums != (CHECKED / "SHA256SUMS").read_bytes():
        sys.exit("uploaded manifest mismatch")
    pin = dict(revision=result.oid, sums=hashlib.sha256(sums).hexdigest())
    dataset.CORPUS.pin.write_text(json.dumps(pin, indent=1) + "\n")
    print(f"Published vcpkg at {result.oid}")


if __name__ == "__main__":
    {"collect": collect, "prepare": prepare, "upload": upload}[sys.argv[1]]()
