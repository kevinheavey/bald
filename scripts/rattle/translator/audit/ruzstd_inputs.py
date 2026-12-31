"""Restore upstream test data in an isolated, offline Cargo registry.

The published crate includes the tests but omits their data. Read a local
archive of the exact source revision from .cargo_vcs_info.json. Accept only
regular files from the three test directories, with a fixed tree digest.
"""
from hashlib import sha256
import json
import os
from pathlib import Path, PurePosixPath
import shutil
import sys
import tarfile
import tempfile

from verified import tree_hash

COMMIT = "1c7aafb8e668f9ea2f44e6155bb7429e2442a3c1"
PKG = "ruzstd-0.8.3"
SOURCE = "4189179c46b820dcfd97772ffdbfaf662f2f678d5704aa2bc964b5520df3dc83"
LOCK = "e2ab764b868bf8869d2e75ef45905760ae10e968aabc807ecfa2649beff1c70d"
MANIFEST = "86cbde9c531429007fa520d80328e500c94f5e3efb0c0e76da5e6de90929861c"
INPUTS = {
    "decodecorpus_files": "9943924cf40a22d38e24808b885595d5ddb1c5770d4a3f5be6cfdf723dfac233",
    "dict_tests": "0468210ef4ab47ee2d7baa9b86871e6d83cc92aae3d689b1fee6cad83e77beda",
    "fuzz/artifacts": "8c67b277cc4760dc5debac7dd42ebf82253b008d2dd7c914869327c437ef9490",
}


def home():
    return Path(os.getenv("CARGO_HOME", Path.home() / ".cargo")).resolve()


def locate(registry):
    pkg, = (registry / "src").glob("*/" + PKG)
    if (pkg.resolve() != pkg or any((pkg / item).is_symlink() for item in
                                   ("src", "Cargo.lock", "Cargo.toml", ".cargo_vcs_info.json"))
            or tree_hash(pkg / "src") != SOURCE
            or sha256((pkg / "Cargo.lock").read_bytes()).hexdigest() != LOCK
            or sha256((pkg / "Cargo.toml").read_bytes()).hexdigest() != MANIFEST
            or json.loads((pkg / ".cargo_vcs_info.json").read_bytes())["git"]["sha1"] != COMMIT):
        raise ValueError("review the dependency source revision and test files")
    return pkg


def checked():
    pkg = locate(home() / "registry")
    for part, digest in INPUTS.items():
        path = pkg / part
        if path.resolve() != path or tree_hash(path) != digest:
            raise ValueError(f"missing or different upstream data in {part}")
    return pkg


def recover(pkg, archive):
    # Check the immutable source and all inputs before creating any files.
    source = {p.relative_to(pkg): p.read_bytes() for p in (pkg / "src").rglob("*") if p.is_file()}
    data = {}
    seen = set()
    size = 0
    with tarfile.open(archive, "r:gz") as tar:
        for member in tar:
            name = PurePosixPath(member.name)
            if name.parts[:2] != (f"zstd-rs-{COMMIT}", "ruzstd") or member.isdir():
                continue
            rel = PurePosixPath(*name.parts[2:])
            if not rel.is_relative_to("src") and not any(rel.is_relative_to(d) for d in INPUTS):
                continue
            size += member.size
            if (not member.isfile() or member.size < 0 or size > 20_000_000 or ".." in rel.parts or rel in seen
                    or rel.is_absolute() or (pkg / rel).resolve() != pkg / rel):
                raise ValueError(f"invalid upstream resource {name}")
            seen.add(rel)
            raw = tar.extractfile(member).read()
            if rel.is_relative_to("src"):
                if source.pop(rel, None) != raw:
                    raise ValueError(f"published and upstream sources differ in {rel}")
            else:
                data[rel] = raw
    if source or len(data) != 664:
        raise ValueError("incomplete upstream source or test data")
    for part in INPUTS:
        folder = pkg / part
        if folder.exists() or folder.is_symlink():
            raise ValueError(f"expected a fresh private package without {part}")
    for rel, raw in data.items():
        path = pkg / rel
        path.parent.mkdir(exist_ok=True, parents=True)
        with path.open("xb") as f:
            f.write(raw)
    for part, digest in INPUTS.items():
        if tree_hash(pkg / part) != digest:
            raise ValueError(f"changed upstream data in {part}")


def prepare(archive, private):
    registry = home() / "registry"
    locate(registry)
    if private.resolve().is_relative_to(registry):
        raise ValueError("select a new directory outside the Cargo registry")
    private.mkdir(mode=0o700)
    # Publish the private registry only after every digest matches.
    # Keep credentials and Cargo configuration out of the test copy.
    destination = private.resolve() / "registry"
    with tempfile.TemporaryDirectory(dir=destination.parent) as tmp:
        copy = Path(tmp) / "registry"
        shutil.copytree(registry, copy, symlinks=True)
        recover(locate(copy), archive)
        copy.rename(destination)
    pkg = locate(destination)
    print(json.dumps(dict(cargo_home=str(private.resolve()), release=str(pkg), source=SOURCE,
                          commit=COMMIT, test_inputs=INPUTS)))


if __name__ == "__main__":
    prepare(Path(sys.argv[1]), Path(sys.argv[2]))
