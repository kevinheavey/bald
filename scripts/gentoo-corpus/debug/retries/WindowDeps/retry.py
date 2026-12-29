"""Stage verified public files or run offline WindowDeps captures."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
from pathlib import Path
import shutil
import subprocess as sp
import sys
import tarfile

HERE = Path(__file__).resolve().parent
DEBUG = HERE.parents[1]
PINS = json.loads((HERE / "pins.json").read_text())
URL = "https://huggingface.co/datasets/kheavey/gentoo-linker-corpus/resolve/74401795299e7be1654b8dd0f72a8b41ab0f639e/"
PILOT = URL + "gentoo-debug/recovery-20261230/w001/part-01/"
XORG = "https://xorg.freedesktop.org/archive/individual/"


def check(path, sha, md5=None):
    for algo, expected in (("sha256", sha), ("md5", md5)):
        if expected:
            with path.open("rb") as stream:
                if hashlib.file_digest(stream, algo).hexdigest() != expected:
                    raise ValueError(f"{path}: {algo} mismatch")
    return path


def fetch(path, url, sha, online, spec=None):
    if online and not path.exists():
        tmp = path.with_suffix(".partial")
        args = ["curl", "-qfsSL", "--retry", "3", "--proto", "=https"]
        if spec:
            start, size = spec["offset"], spec["stored_size"]
            blob = path.with_suffix(".zst")
            sp.run([*args, "-r", f"{start}-{start+size-1}", "--max-filesize", str(size),
                    url, "-o", blob], check=True)
            if blob.stat().st_size != size:
                raise ValueError("short range")
            with tmp.open("wb") as out:
                sp.run(["zstd", "-dc", "--long=27", blob], stdout=out, check=True)
            blob.unlink()
        else:
            sp.run([*args, url, "-o", tmp], check=True)
        check(tmp, sha).rename(path)
    return check(path, sha, spec.get("md5") if spec else None)


def sources(work, stage, online):
    if online and not stage.exists():
        sp.run([sys.executable, DEBUG / "sources.py", "--cache", work / "cache",
                "--out", stage, *PINS["targets"]], check=True)
    recipes = {}
    for cpv, sha in PINS["targets"].items():
        recipes[cpv] = json.loads(check(stage / cpv / "recipe.json", sha).read_bytes())
    return recipes


def prepare(work, seed, online):
    dist = seed / "distfiles"
    dist.mkdir(parents=True)
    for name, sha in PINS["tools"].items():
        prefix = "" if name == "provenance.json" else "build/"
        path = fetch(work / name, PILOT + prefix + name, sha, online)
        if name.endswith(".sh"):
            shutil.copyfile(path, seed / name)
    ref = json.loads((work / "provenance.json").read_bytes())
    for name, digest in ref["bald_scripts"].items():
        shutil.copyfile(check(DEBUG.parent / name, digest), seed / name)
    for path in [HERE / "start.sh", HERE / "overrides", HERE / "stalonetray.patch",
                 HERE / "evidence.py", DEBUG / "check_capture.py", DEBUG.parent / "replay.py"]:
        shutil.copyfile(path, seed / path.name)
    tree = fetch(work / "tree.tgz", "https://codeload.github.com/gentoo/gentoo/tar.gz/" +
                 ref["tree"], ref["tree_archive_sha256"], online)
    shutil.copyfile(tree, seed / tree.name)
    stage = work / "stage"
    recipes = sources(work, stage, online)
    expected = {}
    for cpv, recipe in recipes.items():
        for name, digest in recipe["files"].items():
            expected[name] = check(stage / cpv / "tree" / name, digest)
        for item in recipe["archives"]:
            name = item["file"]
            src = stage / cpv / "build/distfiles" / name
            shutil.copyfile(check(src, item["sha256"]), dist / name)
    with tarfile.open(tree, "r|gz") as archive:
        for member in archive:
            name = member.name.removeprefix("gentoo-" + ref["tree"] + "/")
            if name in expected:
                staged = expected.pop(name).read_bytes()
                # The source mirror has thick Manifests, Git has DIST records only.
                if name.endswith("/Manifest"):
                    staged = b"".join(x for x in staged.splitlines(True) if x.startswith(b"DIST "))
                if archive.extractfile(member).read() != staged:
                    raise ValueError(name)
    if expected:
        raise ValueError(f"missing tree files: {list(expected)}")
    (seed / "recipes.json").write_text(json.dumps(recipes))
    (seed / "packages").write_text("".join(c + "\n" for c in recipes))
    for name, digest in PINS["support"].items():
        folder = "proto/" if name.startswith("xorgproto") else "app/" if name.startswith("xmessage") else "util/"
        shutil.copyfile(fetch(work / name, XORG + folder + name, digest, online), dist / name)

    def dependency(spec):
        name = spec["sha256"] + ".gpkg"
        src = fetch(work / name, URL + spec["pack"], spec["sha256"], online, spec)
        shutil.copyfile(src, seed / name)

    with ThreadPoolExecutor(4) as pool:
        list(pool.map(dependency, PINS["binary"].values()))
    return fetch(work / "base.tar", URL + "data/pack-00004.tar", ref["base_tar_sha256"],
                 online, dict(offset=512, stored_size=492624410))


def run(base, seed, output, targets):
    with sp.Popen([sys.executable, "-I", base.parent / "filter.py", base], stdout=sp.PIPE) as proc:
        image = sp.check_output(["docker", "import", "-"], stdin=proc.stdout, text=True).strip()
    try:
        if proc.returncode:
            raise ValueError("base filtering failed")
        cid = sp.check_output(["docker", "run", "-d", "--network=none", "--hostname=corpus",
                               "--security-opt=no-new-privileges", "--pids-limit=512", image,
                               "/bin/bash", "-lc", "sleep 7200"], text=True).strip()
        try:
            sp.run(["docker", "cp", seed, cid + ":/seed"], check=True)
            guest = ["docker", "exec", cid, "/bin/bash", "-lc"]
            with (output / "prepare.log").open("wb") as log:
                sp.run([*guest, "bash /seed/start.sh"], stdout=log, stderr=sp.STDOUT, check=True)
            failed = []
            for cpv in targets:
                dest = output / cpv
                dest.mkdir(parents=True)
                with (dest / "build.log").open("wb") as log:
                    build = sp.run([*guest, 'bash /seed/capture.sh "$1"', "bash", cpv],
                                   stdout=log, stderr=sp.STDOUT)
                    with (dest / "evidence.json").open("wb") as out:
                        result = sp.run(["docker", "exec", cid, "python3", "/seed/evidence.py",
                                         "/corpus", cpv], stdout=out, stderr=log)
                sp.run(["docker", "cp", cid + ":/corpus", dest], check=True)
                status = "build failed" if build.returncode else "rejected" if result.returncode else "candidate"
                print(cpv, status, flush=True)
                if status != "candidate":
                    failed.append(cpv)
            return int(bool(failed))
        finally:
            sp.run(["docker", "rm", "-f", cid], check=True)
    finally:
        sp.run(["docker", "image", "rm", image], check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=["fetch", "plan", "run"])
    parser.add_argument("work", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--cpv", action="append", choices=PINS["targets"])
    args = parser.parse_args()
    args.work.mkdir(exist_ok=True)
    args.output.mkdir()
    seed = args.output / "seed"
    base = prepare(args.work, seed, args.mode == "fetch")
    if args.mode == "run":
        return run(base, seed, args.output, dict.fromkeys(args.cpv or PINS["targets"]))
    print("Verified inputs only", seed)


if __name__ == "__main__":
    sys.exit(main())
