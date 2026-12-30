#!/usr/bin/env python3
"""Dispatch a plan.py queue on one host. Build offline and verify before completion."""

import argparse
from concurrent.futures import ThreadPoolExecutor
from contextlib import contextmanager
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
from types import SimpleNamespace
from urllib.parse import quote

import inventory
import plan
from restore_worker import verify, WORKERS
from select_debug import source_index
from validate import PINS

HERE = Path(__file__).resolve().parent


def checkpoint(queue, worker, action, job=None):
    return plan.checkpoint(SimpleNamespace(out=queue, worker=worker, action=action,
                                           cpv=job and job["cpv"], attempt=job and job["attempt"]))


def dispatch(queue, worker, output, build, limit):
    failures = 0
    for _ in range(limit):
        job = checkpoint(queue, worker, "claim")
        if job is None:
            break
        cpv = job["cpv"]
        attempt = output / worker / str(job["attempt"])
        directory = attempt / cpv.replace("/", "__")
        directory.mkdir(parents=True, exist_ok=False)
        (directory / "claim.json").write_text(json.dumps(job, indent=2) + "\n")
        # A controller failure leaves the claim live. Never steal or overwrite it.
        try:
            build(job, directory)
            state = "completed"
        except (subprocess.CalledProcessError, subprocess.TimeoutExpired, ValueError) as error:
            (directory / "failure.txt").write_text(str(error) + "\n")
            state = "failed"
            failures += 1
        checkpoint(queue, worker, state, job)
        print(worker, cpv, job["attempt"], state, flush=True)
    return failures


def seed(job, sources, directory, cache, offline):
    cpv = job["cpv"]
    files = sources[cpv]
    if not files or len(files) != job["files"] or sum(r["size"] for r in files.values()) != job["bytes"]:
        raise ValueError(f"source index mismatch for {cpv}")
    dist = directory / "distfiles"
    dist.mkdir(parents=True)
    for name, row in files.items():
        path = cache / row["sha256"]
        if not path.exists():
            if offline:
                raise FileNotFoundError(path)
            url = f"{inventory.HUB}/datasets/{plan.DATASET}-sources/resolve/{plan.SOURCES}/"
            with tempfile.TemporaryDirectory(dir=cache) as tmp:
                temp = Path(tmp) / "download"
                inventory.download(url + quote(row["file"]), temp)
                verify(temp, row["sha256"])
                temp.replace(path)
        verify(path, row["sha256"])
        shutil.copyfile(path, dist / name)
    for name, digest in PINS["bald_scripts"].items():
        verify(HERE.parent / name, digest)
        shutil.copyfile(HERE.parent / name, directory / name)
    for name in ("configure.sh", "compile.sh", "capture.sh"):
        path = WORKERS / "recovery" / name
        shutil.copyfile(path if path.exists() else WORKERS / "common" / name, directory / name)
    (directory / "packages").write_text(cpv + "\n")


def review_rows(report, cpv):
    if report.get("ok") is not True or report["cpv"] != cpv or not report["evidence"]:
        raise ValueError("no passing replay")
    rows = []
    for case in report["evidence"].values():
        if (case["status"] != "identical" or case["exit"] != 0 or case["actual"] != case["reference"]
                or case["gcc_lto"] not in (None, "unused")):
            raise ValueError("ineligible replay")
        rows.append(dict(capture_sha256=case["capture_sha256"], verified=True, linker="ref-bfd",
                         linker_sha256=PINS["linker_sha256"], base_tar_sha256=PINS["base_tar_sha256"],
                         reference_exit=0, exit=0, status="identical", output_sha256=case["actual"]))
    return rows


def build(args, sources, image, job, directory):
    cpv = job["cpv"]
    with tempfile.TemporaryDirectory(dir=directory) as tmp, (directory / "build.log").open("xb") as log:
        source = Path(tmp) / "seed"
        seed(job, sources, source, args.cache, args.offline)
        subprocess.run(["bash", HERE / "worker.sh", image, args.tree, source, directory / "corpus", cpv],
                       stdout=log, stderr=subprocess.STDOUT, check=True)
    with (directory / "replay.json").open("xb") as report, (directory / "check.log").open("xb") as err:
        subprocess.run([sys.executable, "-I", HERE / "check_capture.py", "--base", args.base,
                        "--corpus", directory / "corpus", "--cpv", cpv], stdout=report, stderr=err, check=True)
    rows = review_rows(json.loads((directory / "replay.json").read_text()), cpv)
    (directory / "replay-review.json").write_text(json.dumps(rows, indent=2) + "\n")


@contextmanager
def filtered_image(archive):
    verify(archive, PINS["base_tar_sha256"])
    options = subprocess.check_output(["docker", "info", "--format", "{{json .SecurityOptions}}"], text=True)
    if not any(item == "name=rootless" for item in json.loads(options)):
        raise ValueError("use a rootless Docker daemon")
    with subprocess.Popen([sys.executable, WORKERS / "common/filter.py", archive], stdout=subprocess.PIPE) as src:
        image = subprocess.check_output(["docker", "import", "-"], stdin=src.stdout, text=True).strip()
    try:
        if src.returncode:
            raise ValueError("base filter failed")
        yield image
    finally:
        subprocess.run(["docker", "image", "rm", image], check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("queue", "release", "cache", "archive", "tree", "base", "out"):
        parser.add_argument("--" + name, type=lambda s: Path(s).resolve(), required=True)
    parser.add_argument("--jobs", type=int, required=True, help="maximum concurrent workers")
    parser.add_argument("--limit", type=int, default=1, help="maximum attempts per queue lane")
    parser.add_argument("--worker", action="append", help="restrict to these lanes, e.g. w001")
    parser.add_argument("--offline", action="store_true", help="only use cached source archives")
    args = parser.parse_args()
    lanes = json.loads((args.queue / "manifest.json").read_text())["workers"]
    workers = args.worker or list(lanes)
    if args.jobs < 1 or args.limit < 1 or len(set(workers)) != len(workers) or set(workers) - lanes.keys():
        parser.error("invalid jobs, limit or workers")
    for lane in workers:
        if checkpoint(args.queue, lane, "resume"):
            parser.error(f"{lane} has an active claim, inspect before continuing")
    args.cache.mkdir(parents=True, exist_ok=True)
    sources = source_index(args.release)
    with filtered_image(args.archive) as image:
        def run(worker):
            return dispatch(args.queue, worker, args.out,
                            lambda job, directory: build(args, sources, image, job, directory), args.limit)
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            return int(sum(pool.map(run, workers)) > 0)


if __name__ == "__main__":
    os.umask(0o077)
    sys.exit(main())
