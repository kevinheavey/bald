"""Offline W35Music builds and GNU BFD replays in fresh Docker guests. See README.md."""
import argparse
from contextlib import contextmanager
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

import stage


def docker(*args, **kwargs):
    # No client credentials, proxy injection, remote daemon or implicit pulls.
    with tempfile.TemporaryDirectory() as empty:
        return subprocess.run(["docker", "--host=unix:///var/run/docker.sock", *args],
                              env={"HOME": empty, "DOCKER_CONFIG": empty, "PATH": os.environ["PATH"]},
                              check=True, **kwargs)


@contextmanager
def image_from(base):
    with subprocess.Popen([sys.executable, "-B", stage.HERE / "base.py", base],
                          stdout=subprocess.PIPE) as stream:
        image = docker("import", "--platform", "linux/amd64", "-", stdin=stream.stdout,
                       stdout=subprocess.PIPE).stdout.decode().strip()
    try:
        if stream.returncode:
            raise ValueError("base filtering failed")
        yield image
    finally:
        docker("image", "rm", image, stdout=subprocess.DEVNULL)


@contextmanager
def guest(image):
    cid = docker("create", "--pull", "never", "--network", "none", "--hostname", "corpus",
                 "--pids-limit", "512", "--security-opt", "no-new-privileges", image,
                 "/bin/bash", "-lc", "sleep 28800", stdout=subprocess.PIPE).stdout.decode().strip()
    try:
        fmt = "{{.HostConfig.NetworkMode}} {{len .Mounts}} {{len .Config.Env}}"
        if docker("inspect", "--format", fmt, cid, stdout=subprocess.PIPE).stdout.strip() != b"none 0 0":
            raise ValueError("expected network none, no mounts and no supplied environment")
        docker("start", cid, stdout=subprocess.DEVNULL)
        yield cid
    finally:
        docker("rm", "-f", cid, stdout=subprocess.DEVNULL)


def build(image, seed, raw, log):
    raw.mkdir()
    with guest(image) as cid, log.open("xb") as output:
        docker("exec", cid, "mkdir", "-p", "/var/db/repos/gentoo")
        docker("cp", f"{seed.parent}/tree/.", f"{cid}:/var/db/repos/gentoo/")
        docker("cp", seed, f"{cid}:/seed")
        try:
            docker("exec", cid, "/bin/bash", "-lc", "bash /seed/guest.sh",
                   stdout=output, stderr=subprocess.STDOUT)
        except subprocess.CalledProcessError:
            print(f"Build failed. See {log}", file=sys.stderr)
            raise
        docker("cp", f"{cid}:/corpus/.", f"{raw}/")


def verify(image, seed, raw, dest):
    with guest(image) as cid:
        docker("exec", cid, "mkdir", "-p", "/check", "/capture")
        docker("cp", f"{raw}/.", f"{cid}:/capture/")
        docker("cp", seed / "plan.json", f"{cid}:/plan.json")
        for script in [stage.HERE / "verify.py", stage.DEBUG / "check_capture.py",
                       stage.DEBUG.parent / "replay.py"]:
            docker("cp", script, f"{cid}:/check/")
        result = docker("exec", cid, "/bin/bash", "-lc", "LC_ALL=C python3 -B /check/verify.py",
                        stdout=subprocess.PIPE).stdout
    report = json.loads(result)
    dest.write_bytes(result)
    units = sum(link["units"] for link in report["links"])
    print(report["cpv"], "identical BFD links", len(report["links"]),
          "debug units", units, "excluded probes", len(report["excluded"]), flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cache", type=Path)
    parser.add_argument("out", type=Path, help="fresh private directory outside Git")
    parser.add_argument("cpv", nargs="*")
    parser.add_argument("--replay-from", type=Path, help="existing recaptured directory, skip compilation")
    args = parser.parse_args()
    targets = stage.targets(parser, args.cpv)
    os.umask(0o077)
    out = args.out.resolve()
    out.mkdir()
    captures = args.replay_from.resolve(strict=True) if args.replay_from else out / "recaptured"
    if not args.replay_from:
        captures.mkdir()
    cache = args.cache.resolve(strict=True)
    stage.prepare(cache, targets, out / "seeds")
    failed = False
    with image_from(cache / "base.tar") as image:
        for cpv in targets:
            name = cpv.replace("/", "__")
            seed = out / "seeds" / name
            try:
                if not args.replay_from:
                    print("Building", cpv, flush=True)
                    build(image, seed, captures / name, out / f"{name}.log")
                print("Verifying", cpv, flush=True)
                verify(image, seed, captures / name, out / f"{name}.json")
            except (OSError, ValueError, subprocess.CalledProcessError) as exc:
                print(f"{cpv}: {exc}", file=sys.stderr)
                failed = True
    return int(failed)


if __name__ == "__main__":
    sys.exit(main())
