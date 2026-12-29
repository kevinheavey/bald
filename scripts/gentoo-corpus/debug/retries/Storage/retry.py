"""Fetch public Storage inputs, or verify and stage them offline."""
import argparse
import hashlib
import json
from pathlib import Path
import shutil
import subprocess

HERE = Path(__file__).resolve().parent
LOCK = json.loads((HERE / "inputs.json").read_text())
RELEASE = "https://huggingface.co/datasets/kheavey/gentoo-linker-corpus/resolve/74401795299e7be1654b8dd0f72a8b41ab0f639e/"
PILOT = RELEASE + "gentoo-debug/recovery-20261230/w001/part-01/"
SUMS = "a9c4350180b91655b6780ee17637626efb24df9d73ed35070d5d9c892d0a94fd"


FLAGS = {
    "dev-db/libiodbc-3.52.15-r1": "-O0 -g -pipe -std=gnu17",
    "mail-filter/spamprobe-1.4d-r3": "-O0 -g -pipe",
    "sys-apps/duc-1.4.5": "-O0 -g -pipe -g3 -fno-eliminate-unused-debug-symbols -fno-eliminate-unused-debug-types",
}


def compile_helper(script, cpv):
    baseline = 'debug) flags="-O0 -g -pipe"'
    if script.count(baseline) != 1:
        raise ValueError("unexpected pilot compile helper")
    return script.replace(baseline, f'debug) flags="{FLAGS[cpv]}"')


def check(path, digest, algorithm="sha256"):
    with path.open("rb") as f:
        if hashlib.file_digest(f, algorithm).hexdigest() != digest:
            raise ValueError(f"wrong {algorithm} for {path}")
    return path


def obtain(path, url, digest, fetch, span=None):
    if fetch and not path.exists():
        tmp = path.with_suffix(".part")
        cmd = ["curl", "-qfsSL", "--retry", "3", url]
        if span:
            start, length = span
            cmd.extend(["--range", f"{start}-{start+length-1}", "--max-filesize", str(length)])
            blob = subprocess.check_output(cmd)
            if len(blob) != length:
                raise ValueError("short binary package range")
            with tmp.open("wb") as out:
                subprocess.run(["zstd", "-dc"], input=blob, stdout=out, check=True)
        else:
            subprocess.run([*cmd, "-o", tmp], check=True)
        check(tmp, digest).replace(path)
    return check(path, digest)


def prepare(cache, out):
    fetch = out is None
    cache.mkdir(exist_ok=True, parents=True)
    sums = obtain(cache / "SHA256SUMS", PILOT + "SHA256SUMS", SUMS, fetch)
    hashes = {name: h for h, name in map(str.split, sums.read_text().splitlines())}
    pins = json.loads(obtain(cache / "provenance.json", PILOT + "provenance.json",
                             hashes["provenance.json"], fetch).read_bytes())
    tree = obtain(cache / "tree.tgz", "https://codeload.github.com/gentoo/gentoo/tar.gz/"
                  + pins["tree"], pins["tree_archive_sha256"], fetch)
    scripts = [check(HERE.parents[2] / k, v) for k, v in pins["bald_scripts"].items()]
    for name in ("filter.py", "capture.sh", "configure.sh", "compile.sh"):
        scripts.append(obtain(cache / name, PILOT + "build/" + name, hashes["build/" + name], fetch))
    if fetch and not (cache / "base.tar").exists():
        pack = "data/pack-00004.tar"
        tar = obtain(cache / "runtime.tar", RELEASE + pack, pins["release_files"][pack], True)
        tmp = cache / "base.part"
        with subprocess.Popen(["tar", "xOf", tar, pins["base_tar_sha256"] + ".zst"],
                              stdout=subprocess.PIPE) as producer, tmp.open("wb") as dest:
            subprocess.run(["zstd", "-dc", "--long=27"], stdin=producer.stdout, stdout=dest, check=True)
            if producer.wait():
                raise ValueError("base extraction failed")
        check(tmp, pins["base_tar_sha256"]).replace(cache / "base.tar")
    check(cache / "base.tar", pins["base_tar_sha256"])
    if out:
        out.mkdir()
        shutil.copy(cache / "filter.py", out)
        (out / "tree").mkdir()
        prefix = "gentoo-" + pins["tree"] + "/"
        paths = ["profiles", "eclass", "licenses", "metadata/layout.conf",
                 "dev-db/tokyocabinet", "sys-libs/db"]
        for recipe in LOCK.values():
            paths.extend(recipe["files"])
        subprocess.run(["tar", "-xzf", tree, "-C", out / "tree", "--strip-components=1",
                        "--no-same-owner", *(prefix + p for p in paths)], check=True)
    for cpv, recipe in LOCK.items():
        src = recipe["archive"]
        archive = obtain(cache / src["file"], src["url"], src["sha256"], fetch)
        dep = recipe.get("binary")
        if dep:
            binary = obtain(cache / dep["sha256"], RELEASE + dep["pack"], dep["sha256"],
                            fetch, (dep["offset"], dep["length"]))
            check(binary, dep["md5"], "md5")
        if out:
            for name, sha in recipe["files"].items():
                check(out / "tree" / name, sha)
            seed = out / cpv.replace("/", "__")
            (seed / "distfiles").mkdir(parents=True)
            shutil.copy(archive, seed / "distfiles")
            if dep:
                shutil.copy(binary, seed / "dep.gpkg.tar")
                (seed / "dependency").write_text(dep["cpv"] + "\n")
            (seed / "packages").write_text(cpv + "\n")
            for script in scripts:
                if script.name == "compile.sh":
                    (seed / script.name).write_text(compile_helper(script.read_text(), cpv))
                elif script.name != "filter.py":
                    shutil.copy(script, seed)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cache", type=Path)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--fetch", action="store_true")
    mode.add_argument("--stage", type=Path)
    args = parser.parse_args()
    prepare(args.cache, args.stage)
