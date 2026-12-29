"""Run both Optimization captures from a verified local cache."""
import argparse
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
DEBUG = HERE.parents[1]
sys.path.insert(0, str(DEBUG))

TREE = "57dec8dc002a965c647f8d7acd4ffb459e7a31fc"
GMP = "dev-libs/gmp-6.3.0-r2"
PPS = "net-misc/pps-tools-1.0.3"
DEPS = {
    GMP: "052bfc8a5775abe651ccbd3a7dae4e9e55d5915665897c0148896ca11029a580",
    PPS: "0516cf29426cb17bc7b410205c41cd225e18a3148cdffadf860f20d9454eb4d3",
}
TOOLS = {
    "configure.sh": "389ed4c2d5223bbc7ecd2a205ccd4aad78db23eb88008c315c3899ef4cbeab90",
    "capture.sh": "d29b805ad21eea40e7f3c1336c2f95223a3a1e5c92b759075bb02efdf439fda3",
    "compile.sh": "17de6068b048797e8996bcba560f26866984bfd0513fe49a6577ee1b0e0c6d62",
    "filter.py": "b1dbc26c24ffd8f6348fe1bb7ec96617b81b3ed56944912fda7e050a1970d92f",
    "collect.py": "ac1c5f2dad9465950607204cf31451ed28a09c71c94a3ec8ed239376d4ff7139",
    "ld-capture.py": "cfff45c7fbd6406a2979b41e3e7947a31aa6a59b5c5632da4a81710b60702f80",
}


def checked(path, digest):
    import sources

    sources.verify(path, digest, None, path.name)
    return path


def prepare(cache, out):
    import pyarrow.parquet as pq
    import sources

    if sources.REV != "d816a027f196fc4fa25e17e3fa50815deac0e394":
        raise ValueError("unexpected sources revision")

    table = checked(cache / "packages.parquet",
                    "5a1cf236ec31604aab5a8f4d89249a40b5620f6223e36fd30e1b3c2541c05c51")
    rows = pq.read_table(table, filters=[("cpv", "in", list(DEPS))]).to_pylist()
    if sorted(r["cpv"] for r in rows) != sorted(DEPS):
        raise ValueError("missing or duplicate release rows")
    release = sources.Release(cache / "cache", offline=out is not None)
    if out:
        out.mkdir()
        seed = out / "seed"
        (seed / "distfiles").mkdir(parents=True)
        tree = out / "tree"
        tree.mkdir()
        archive = checked(cache / "tree.tgz",
                          "a7a45c78c6961a6fd90fae0e8f034ba3a60c0baaafbdd5ddaf88cd9af6ab6ce0")
        paths = ["profiles", "eclass", "licenses", "metadata/layout.conf", *(r["cp"] for r in rows)]
        subprocess.run(["tar", "-xzf", archive, "--strip-components=1", "--no-same-owner",
                        "-C", tree, *(f"gentoo-{TREE}/{p}" for p in paths)], check=True)
    deps = {}
    for row in rows:
        cpv = row["cpv"]
        if hashlib.sha256(row["dependencies"].encode()).hexdigest() != DEPS[cpv]:
            raise ValueError("dependency evidence mismatch")
        deps[cpv] = dict(json.loads(row["dependencies"]))
        # GMP's !cpudetection? ( bindist ) is inactive for this exact release USE.
        if (row["tree_commit"] != TREE or row["restrict"] or
                (cpv == GMP and "cpudetection" not in row["use"].split())):
            raise ValueError("unexpected release configuration")
        config, = [c for c in release.configs[cpv] if c["use"] == row["use"]]
        name, = config["files"]
        source = release.sources[cpv, name]
        dist = release.get(name, source["sha256"], source["size"])
        if not out:
            continue
        shutil.copyfile(dist, seed / "distfiles" / dist.name)
        recipe = config["ebuild"]
        checked(tree / recipe.removeprefix("gentoo/"), config["ebuild_sha256"])
        for path in release.recipe_files["gentoo/" + row["cp"]]:
            if not path.endswith("/Manifest"):
                checked(tree / path.removeprefix("gentoo/"), release.hashes[path])
        row.update(config=config, source=source, dependencies_sha256=DEPS[cpv])
    if not out:
        return
    # Release inventories include the newly installed target. Recover the
    # original GMP record from PPS, which was built on the same base.
    base = deps[PPS]
    del base[PPS]
    if {k: v for k, v in base.items() if k != GMP} != {
            k: v for k, v in deps[GMP].items() if k != GMP}:
        raise ValueError("inconsistent base inventories")
    (out / "release.json").write_text(json.dumps(rows, indent=2))
    (seed / "dependencies.json").write_text(json.dumps(list(base.items())))
    (seed / "packages").write_text("\n".join(DEPS) + "\n")
    for name, digest in TOOLS.items():
        root = DEBUG.parent if name in ("collect.py", "ld-capture.py") else cache
        shutil.copyfile(checked(root / name, digest), seed / name)
    shutil.copyfile(DEBUG / "retries/LegacyC/vdb.py", seed / "vdb.py")
    shutil.copyfile(HERE / "flags.sh", seed / "flags.sh")


def docker(*args, **kwargs):
    return subprocess.run(["docker", *args], check=True, **kwargs)


def capture(image, out, cpv):
    dest = out / cpv.split("/")[1]
    cid = docker("create", "--network=none", "--hostname=corpus", "--pids-limit=512",
                 "--security-opt=no-new-privileges", image, "/bin/bash", "-c", "sleep 1800",
                 capture_output=True, text=True).stdout.strip()
    try:
        docker("start", cid)
        docker("exec", cid, "mkdir", "-p", "/var/db/repos/gentoo")
        docker("cp", str(out / "tree") + "/.", cid + ":/var/db/repos/gentoo/")
        docker("cp", out / "seed", cid + ":/seed")
        with Path(str(dest) + ".log").open("wb") as log:
            docker("exec", cid, "/bin/bash", "-lec", """
                chmod -R a+rX /var/db/repos/gentoo /seed
                python3 /seed/vdb.py
                bash /seed/configure.sh
                cat /seed/flags.sh >> /etc/portage/bashrc
                bash /seed/capture.sh "$1"
            """, "optimization", cpv, stdout=log, stderr=subprocess.STDOUT, timeout=1500)
        docker("cp", cid + ":/corpus", dest)
    finally:
        docker("rm", "-f", cid)


def run(cache, out):
    base = checked(cache / "base.tar",
                   "856d1ed53415d68899494d9f240c66e08892ae1942998cd78337d65631590843")
    with subprocess.Popen([sys.executable, out / "seed/filter.py", base], stdout=subprocess.PIPE) as proc:
        image = docker("import", "-", stdin=proc.stdout, stdout=subprocess.PIPE,
                       text=True).stdout.strip()
    try:
        if proc.returncode:
            raise RuntimeError("base filtering failed")
        for cpv in (PPS, GMP):
            capture(image, out, cpv)
    finally:
        docker("image", "rm", image)
    subprocess.run([sys.executable, "-B", HERE / "evidence.py", out], check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cache", type=Path)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--fetch-sources", action="store_true")
    mode.add_argument("--run", type=Path)
    args = parser.parse_args()
    prepare(args.cache, args.run)
    if args.run:
        run(args.cache, args.run)
