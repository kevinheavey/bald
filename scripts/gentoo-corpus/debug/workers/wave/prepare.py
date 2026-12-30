"""Run in the downloaded subtree. Prepare only the assigned source subset."""
from pathlib import Path
import hashlib, json, re, subprocess, tarfile
import pyarrow.parquet as pq

def check(path, expected):
    with path.open("rb") as f:
        if hashlib.file_digest(f, "sha256").hexdigest() != expected:
            raise SystemExit(f"Checksum mismatch for {path}")

def fetch(path, url, digest):
    path.parent.mkdir(exist_ok=True, parents=True)
    if not path.is_file():
        subprocess.run(["curl", "-qfsSL", "--retry", "3", url, "-o", str(path)], check=True)
    check(path, digest)

pins = json.loads(Path("provenance.json").read_text())
fetch(Path("tree.tgz"), "https://codeload.github.com/gentoo/gentoo/tar.gz/" + pins["tree"], pins["tree_archive_sha256"])
packages = pq.read_table("packages.parquet").to_pylist()
prefix = tuple(s + "/" for s in [r["cp"] for r in packages] + pins["extra_tree_directories"] + ["profiles", "eclass", "licenses"])
with tarfile.open("tree.tgz", "r|gz") as src:
    for m in src:
        name = m.name.partition("/")[2]
        if name.startswith(prefix) or name == "metadata/layout.conf":
            m.name = name
            src.extract(m, "tree", filter="data")
    if src.pax_headers.get("comment") != pins["tree"]:
        raise SystemExit("Wrong tree")
for script, h in pins["bald_scripts"].items():
    fetch(Path("seed") / script, "https://raw.githubusercontent.com/kevinheavey/bald/" + pins["bald"] + "/scripts/gentoo-corpus/" + script, h)

import shutil,runpy,zstandard
for name in ("capture.sh","compile.sh","configure.sh","packages"):
    shutil.copyfile(Path("build") / name,Path("seed") / name)
for row in pq.read_table("sources.parquet").to_pylist():
    if row["cpv"] in {x["cpv"] for x in packages}:
        fetch(Path("seed/distfiles") / row["file"],row["url"],row["sha256"])
for pkg in packages:
    check(Path("tree") / pkg["cp"] / (pkg["cpv"].split("/")[1] + ".ebuild"),pkg["ebuild_sha256"])
for row in json.loads(Path("build-dependencies.json").read_text()).values():
    fetch(Path("extra") / row["file"],row["url"],row["sha256"])
base="https://huggingface.co/datasets/kheavey/gentoo-linker-corpus/resolve/"+pins["release"]
get=runpy.run_path("tools/fetch-case.py")["get"]
Path("deps").mkdir(exist_ok=True)
for c,r in json.loads(Path("dependencies.json").read_text()).items():
    p=Path("deps")/(c.split("/")[1]+".gpkg.tar")
    if not p.exists():
        b=get(base,r["pack"],r["offset"],r["stored_size"])
        p.write_bytes(zstandard.ZstdDecompressor().decompress(b,max_output_size=r["size"]))
    check(p,r["sha256"])
