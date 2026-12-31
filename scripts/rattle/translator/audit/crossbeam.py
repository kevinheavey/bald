"""Run the native Crossbeam baseline with Bald's own Rayon and dependency versions."""
import json
from pathlib import Path
import shutil
import subprocess
import tempfile
import tomllib

REPO = Path(__file__).resolve().parents[4]
TARGET = "x86_64-unknown-linux-gnu"
CROSSBEAM = ["crossbeam-utils", "crossbeam-epoch", "crossbeam-deque"]
RAYON = ["bald-rayon-core", "bald-rayon"]


def baseline(root):
    # Standalone Rayon lockfiles can select older Crossbeam versions. Obtain
    # source locations from the locked application without editing its tree.
    metadata = json.loads(subprocess.check_output(
        ["cargo", "metadata", "--locked", "--format-version=1", "--filter-platform", TARGET], cwd=REPO))
    members = []
    patches = []
    versions = {}
    for name in CROSSBEAM + RAYON + ["either"]:
        package, = [p for p in metadata["packages"] if p["name"] == name]
        versions[name] = package["version"]
        if name == "either":
            continue
        src = Path(package["manifest_path"]).parent
        dest = name.removeprefix("bald-")
        shutil.copytree(src, root / dest, ignore=shutil.ignore_patterns("target", ".git"))
        members.append(dest)
        if name in CROSSBEAM:
            patches.append(f'{name} = {{ path = "{dest}" }}')
    manifest = ('[workspace]\nresolver = "3"\nmembers = ' + json.dumps(members)
                + '\n[patch.crates-io]\n' + '\n'.join(patches) + '\n')
    (root / "Cargo.toml").write_text(manifest)
    lock = root / "Cargo.lock"
    shutil.copyfile(REPO / "Cargo.lock", lock)
    # Only the scratch lock may change to accommodate the upstream test dependencies.
    options = ["--workspace", "--target", TARGET, "--no-default-features",
               "--features", "crossbeam-utils/default,crossbeam-epoch/std,crossbeam-deque/default"]
    tree = subprocess.check_output(
        ["cargo", "tree", *options, "--prefix", "none", "--format", "{p}|{f}"], cwd=root, text=True)
    for name, version in versions.items():
        matches = [p for p in tomllib.loads(lock.read_text())["package"] if p["name"] == name]
        if [p["version"] for p in matches] != [version]:
            raise RuntimeError(f"version mismatch for {name}")
        features = {line.split("|")[1].removesuffix(" (*)") for line in tree.splitlines()
                    if line.startswith(f"{name} v")}
        expected = ("alloc,std" if name == "crossbeam-epoch" else "default,std") if name in CROSSBEAM else ""
        if features != {expected}:
            raise RuntimeError(f"unexpected features for {name}: {features}")
        print(name, version, sorted(features), flush=True)
    subprocess.run(["cargo", "test", "--locked", "-j2", *options, "--lib", "--tests",
                    "--no-fail-fast", "--", "--test-threads=2"], cwd=root, check=True)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as scratch:
        baseline(Path(scratch))
