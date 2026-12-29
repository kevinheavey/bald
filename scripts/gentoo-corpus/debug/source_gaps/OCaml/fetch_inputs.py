"""Populate a fresh scratch directory with public indexes and pinned recipe files."""

from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import subprocess
import sys
import tarfile

from resolve import PUBLIC, SOURCE, TREE, inventory

REPO = "kheavey/gentoo-linker-corpus"


def download(url, dest):
    dest.parent.mkdir(parents=True, exist_ok=True)
    subprocess.run(["curl", "-q", "-fsSL", "--proto", "=https", "--retry", "2",
                    "--max-time", "600", url, "-o", str(dest)], check=True)


def main(root):
    root.mkdir(parents=True)
    listing = root / "release.json"
    download(f"https://huggingface.co/api/datasets/{REPO}/revision/{PUBLIC}", listing)
    paths = [row["rfilename"] for row in json.loads(listing.read_text())["siblings"]]
    shards = [p for p in paths if p.startswith("gentoo-debug/") and p.endswith("/invocations.parquet")]
    if len(shards) != 398 or any(".." in Path(p).parts for p in shards):
        raise ValueError("unexpected shard inventory")
    base = f"https://huggingface.co/datasets/{REPO}"
    tasks = [(f"{base}/resolve/{PUBLIC}/{p}", root / p)
             for p in ["invocations.parquet", "packages.parquet", *shards]]
    tasks.append((f"{base}-sources/resolve/{SOURCE}/sources.parquet", root / "src/sources.parquet"))
    tree = root / "gentoo.tar.gz"
    tasks.append((f"https://codeload.github.com/gentoo/gentoo/tar.gz/{TREE}", tree))
    with ThreadPoolExecutor(8) as pool:
        list(pool.map(lambda args: download(*args), tasks))
    with tarfile.open(tree) as archive:
        for entry in archive:
            if not entry.isfile() or not entry.name.startswith(f"gentoo-{TREE}/"):
                continue
            path = Path(entry.name).relative_to(f"gentoo-{TREE}")
            if ".." in path.parts or not (path.parts[0] == "dev-ml" or str(path) == "eclass/llvm.org.eclass"):
                continue
            target = root / path
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(archive.extractfile(entry).read())
    inventory(root)


if __name__ == "__main__":
    main(Path(sys.argv[1]))
