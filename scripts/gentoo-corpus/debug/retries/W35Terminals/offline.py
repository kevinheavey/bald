"""Run only from a verified offline stage, with disposable local Docker guests."""

from contextlib import contextmanager
import json
from pathlib import Path
import subprocess as sp
import sys

HERE = Path(__file__).resolve().parent
DEBUG = HERE.parents[1]


def docker_command(config):
    # An empty client config prevents registry auth and configured proxy injection.
    return ["env", "-i", "PATH=/usr/local/bin:/usr/bin:/bin", "HOME=" + str(config),
            "docker", "--config", str(config), "--host=unix:///var/run/docker.sock"]


@contextmanager
def base_image(docker, base, script):
    with sp.Popen([sys.executable, "-I", "-B", script, base], env={}, stdout=sp.PIPE) as proc:
        image = sp.check_output([*docker, "import", "-"], stdin=proc.stdout, text=True).strip()
    try:
        if proc.returncode:
            raise ValueError("base filter failed")
        yield image
    finally:
        sp.run([*docker, "image", "rm", image], check=True, stdout=sp.DEVNULL)


@contextmanager
def guest(docker, image, command):
    cid = sp.check_output([*docker, "create", "--pull=never", "--network=none",
                           "--hostname=corpus", "--pids-limit=512", "--memory=6g",
                           "--security-opt=no-new-privileges", image, "/bin/bash", "-lc",
                           command], text=True).strip()
    try:
        fmt = "{{.HostConfig.NetworkMode}} {{len .Mounts}} {{len .Config.Env}}"
        if sp.check_output([*docker, "inspect", "--format", fmt, cid]).strip() != b"none 0 0":
            raise ValueError("unexpected networking, mount or inherited environment")
        for src in (HERE / "verify.py", DEBUG / "check_capture.py", DEBUG.parent / "replay.py"):
            sp.run([*docker, "cp", src, f"{cid}:/{src.name}"], check=True)
        yield cid
    finally:
        sp.run([*docker, "rm", "-f", cid], check=True, stdout=sp.DEVNULL)


def start(docker, cid, log, stdout=None):
    proc = sp.run([*docker, "start", "-a", cid], stdout=stdout or log, stderr=log)
    result = sp.check_output([*docker, "inspect", "--format", "{{.State.ExitCode}}", cid])
    return proc.returncode == 0 and result.strip() == b"0"


def build(docker, image, seed, dest):
    with guest(docker, image, "exec bash /seed/guest.sh") as cid:
        sp.run([*docker, "cp", seed.parent / "tree", f"{cid}:/tree"], check=True)
        sp.run([*docker, "cp", seed, f"{cid}:/seed"], check=True)
        sp.run([*docker, "cp", HERE / "guest.sh", f"{cid}:/seed/guest.sh"], check=True)
        with (dest / "build.log").open("wb") as log:
            ok = start(docker, cid, log)
        sp.run([*docker, "cp", f"{cid}:/corpus", dest / "corpus"], check=True)
        if not ok:
            raise ValueError(f"build failed, see {dest / 'build.log'}")


def check(docker, image, seed, dest, corpus):
    with guest(docker, image, "exec python3 -B /verify.py verify") as cid:
        sp.run([*docker, "cp", seed / "retry.json", f"{cid}:/retry.json"], check=True)
        sp.run([*docker, "cp", f"{corpus}/.", f"{cid}:/corpus/"], check=True)
        result = dest / "evidence.partial"
        with (dest / "verify.log").open("wb") as log, result.open("wb") as out:
            if not start(docker, cid, log, out):
                raise ValueError(f"verification failed, see {dest / 'verify.log'}")
        evidence = json.loads(result.read_bytes())
        if evidence["ok"] is not True or not evidence["evidence"]:
            raise ValueError("empty or failed replay")
        result.rename(dest / "evidence.json")
        for name, item in evidence["evidence"].items():
            print(name, len(item["direct_objects"]), "direct objects, identical", item["actual"],
                  flush=True)


def run(cache, out, targets, previous=None):
    config = out / "docker-config"
    config.mkdir()
    docker = docker_command(config)
    failed = []
    with base_image(docker, cache / "base.tar", out / "filter.py") as image:
        for cpv in targets:
            seed = out / cpv.replace("/", "__")
            dest = out / "results" / cpv
            dest.mkdir(parents=True)
            try:
                if previous is None:
                    print("Building", cpv, flush=True)
                    build(docker, image, seed, dest)
                print("Replaying", cpv, flush=True)
                corpus = (previous or out) / "results" / cpv / "corpus"
                check(docker, image, seed, dest, corpus)
            except (OSError, ValueError, sp.CalledProcessError) as exc:
                print(cpv, exc, file=sys.stderr, flush=True)
                failed.append(cpv)
    if failed:
        raise SystemExit("Failed: " + ", ".join(failed))
