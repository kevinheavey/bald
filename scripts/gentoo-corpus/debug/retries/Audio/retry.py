"""Fetch verified Audio retry inputs or stage a fresh offline capture directory."""
import argparse
import hashlib
import json
import re
from pathlib import Path
import shutil
import subprocess
import tarfile

HERE = Path(__file__).resolve().parent
LOCK = json.loads((HERE / "inputs.json").read_text())
ROOT = "https://huggingface.co/datasets/kheavey/gentoo-linker-corpus/resolve/"
RELEASE = ROOT + "ccdc15369331c3f30017552b19ee2e2250848f6e/"
SHARD = RELEASE + "gentoo-debug/recovery-20261229-b/w001/part-01/"
SUMS = "007cee97735b379933ba6a0880298b8872a81e5b8722f694b1a46fe5d8af035f"


def check(path, digest, algorithm="sha256"):
    with path.open("rb") as f:
        if hashlib.file_digest(f, algorithm).hexdigest() != digest:
            raise ValueError(f"{algorithm} mismatch for {path}")


def download(path, url, *args):
    subprocess.run(["curl", "-qfsSL", "--retry", "3", *args, url, "-o", path], check=True)


def obtain(path, url, digest, online):
    if online and not path.exists():
        tmp = path.with_suffix(".part")
        download(tmp, url)
        check(tmp, digest)
        tmp.replace(path)
    check(path, digest)
    return path


def binary(cache, dep, online):
    path = cache / dep["sha256"]
    if online and not path.exists():
        start, length = dep["offset"], dep["size"]
        compressed = path.with_suffix(".zst")
        download(compressed, RELEASE + dep["pack"], "--range", f"{start}-{start+length-1}",
                 "--max-filesize", str(length))
        if compressed.stat().st_size != length:
            raise ValueError(f"short range for {path}")
        tmp = path.with_suffix(".part")
        with tmp.open("wb") as f:
            subprocess.run(["zstd", "-dc", compressed], stdout=f, check=True)
        check(tmp, dep["sha256"])
        tmp.replace(path)
        compressed.unlink()
    check(path, dep["sha256"])
    check(path, dep["md5"], "md5")  # Cross-check packages.parquet BINPKGMD5.
    return path


def prepare(cache, out, targets, online):
    cache.mkdir(parents=True, exist_ok=True)
    sums = obtain(cache / "SHA256SUMS", SHARD + "SHA256SUMS", SUMS, online)
    hashes = {name: h for h, name in map(str.split, sums.read_text().splitlines())}
    pins = json.loads(obtain(cache / "provenance.json", SHARD + "provenance.json",
                             hashes["provenance.json"], online).read_text())
    tree = obtain(cache / "tree.tgz", "https://codeload.github.com/gentoo/gentoo/tar.gz/"
                  + pins["tree"], pins["tree_archive_sha256"], online)
    scripts = {}
    for name in ("configure.sh", "capture.sh", "compile.sh", "filter.py"):
        scripts[name] = obtain(cache / name, SHARD + "build/" + name, hashes["build/" + name], online)
    for name, h in pins["bald_scripts"].items():
        url = f"https://raw.githubusercontent.com/kevinheavey/bald/{pins['bald']}/scripts/gentoo-corpus/"
        scripts[name] = obtain(cache / name, url + name, h, online)
    archives, binaries = {}, {}
    for cpv in targets:
        recipe = LOCK["packages"][cpv]
        src = recipe["archive"]
        archives[cpv] = obtain(cache / src["file"], src["url"], src["sha256"], online)
        for name in recipe["dependencies"]:
            if name not in binaries:
                binaries[name] = binary(cache, LOCK["objects"][name], online)
    if out is None:
        return
    check(cache / "base.tar", pins["base_tar_sha256"])
    out.mkdir()
    shutil.copyfile(scripts["filter.py"], out / "filter.py")
    # Keep the profile and eclasses but avoid copying the entire tree per CPV.
    files = {k: v for c in targets for k, v in LOCK["packages"][c]["files"].items()}
    for cpv in targets:
        recipe = LOCK["packages"][cpv]
        manifest = next(k for k in recipe["files"] if k.endswith("/Manifest"))
        files[manifest] = recipe["tree_manifest_sha256"]
    shared = ("profiles/", "eclass/", "licenses/", "metadata/layout.conf")
    dep_dirs = tuple(re.split(r"-[0-9]", name, 1)[0] + "/" for name in binaries)
    with tarfile.open(tree, "r|gz") as src:
        for member in src:
            member.name = member.name.partition("/")[2]
            if member.name in files or member.name.startswith(shared + dep_dirs):
                src.extract(member, out / "tree", filter="data")
    for name, h in files.items():
        check(out / "tree" / name, h)
    for cpv in targets:
        seed = out / cpv.replace("/", "__")
        (seed / "distfiles").mkdir(parents=True)
        shutil.copy(archives[cpv], seed / "distfiles")
        for name, path in scripts.items():
            if name != "filter.py":
                shutil.copy(path, seed)
        (seed / "packages").write_text(cpv + "\n")
        recipe = LOCK["packages"][cpv]
        # Change the staged capture helper only. The release ebuild is untouched.
        compile_script = seed / "compile.sh"
        baseline = 'debug) flags="-O0 -g -pipe"'
        text = compile_script.read_text()
        if text.count(baseline) != 1:
            raise ValueError("unexpected shard compile helper")
        compile_script.write_text(text.replace(baseline, f'debug) flags="{recipe["flags"]}"'))
        deps = {name: LOCK["objects"][name] for name in recipe["dependencies"]}
        for name in deps:
            dest = seed / "binpkgs" / (name + ".gpkg.tar")
            dest.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy(binaries[name], dest)
        (seed / "retry.json").write_text(json.dumps(dict(recipe, objects=deps), indent=2) + "\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cache", type=Path)
    parser.add_argument("cpv", nargs="*")
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--fetch", action="store_true")
    mode.add_argument("--stage", type=Path)
    args = parser.parse_args()
    targets = args.cpv or list(LOCK["packages"])
    if set(targets) - LOCK["packages"].keys() or len(set(targets)) != len(targets):
        parser.error("supply distinct exact Audio CPVs")
    prepare(args.cache, args.stage, targets, args.fetch)
