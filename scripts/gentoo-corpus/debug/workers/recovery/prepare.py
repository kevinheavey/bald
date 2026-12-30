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
with tarfile.open("tree.tgz", "r|gz") as src:
    for m in src:
        if not m.name.partition("/")[2]:
            continue
        m.name = m.name.partition("/")[2]
        src.extract(m, "tree", filter="data")
    assert src.pax_headers.get("comment") == pins["tree"]
for script, h in pins["bald_scripts"].items():
    fetch(Path("build") / script, "https://raw.githubusercontent.com/kevinheavey/bald/" + pins["bald"] + "/scripts/gentoo-corpus/" + script, h)
targets = {p["cpv"] for p in packages}
for r in json.loads(Path("recipes.json").read_text()):
    for f, h in r["files"].items():
        check(Path("tree") / f, h)
for row in pq.read_table("sources.parquet").to_pylist():
    if row["cpv"] in targets:
        fetch(Path("build/distfiles") / row["file"], row["url"], row["sha256"])
