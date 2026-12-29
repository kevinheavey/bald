"""Build a private Gentoo29Notices owners fragment from verified Pilot2 inputs."""

import argparse
import hashlib
import io
import json
from pathlib import Path
import subprocess
import tarfile

DATASET = "https://huggingface.co/datasets/kheavey/gentoo-linker-corpus"
SOURCE = "d816a027f196fc4fa25e17e3fa50815deac0e394"
PUBLIC = "ccdc15369331c3f30017552b19ee2e2250848f6e"
PART = "gentoo-debug/recovery-20261229-b/w001/part-01"
SOURCE_SUM = "4a59b7efeca172f5aa8ed7882ae812cd8c213084ab82fc4decba748fa8b1e7f3"
PART_SUM = "007cee97735b379933ba6a0880298b8872a81e5b8722f694b1a46fe5d8af035f"
TARGETS = json.loads(Path(__file__).with_name("targets.json").read_bytes())


def sha(data):
    return hashlib.sha256(data).hexdigest()


def verified(cache, url, name, digest, fetch):
    path = cache / name
    if fetch and not path.exists():
        data = subprocess.check_output(
            ["curl", "-q", "-fsSL", "--retry", "3", f"{url}/{name}"]
        )
        if sha(data) != digest:
            raise ValueError(f"download mismatch: {name}")
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(data)
    else:
        data = path.read_bytes()
    if sha(data) != digest:
        raise ValueError(f"cache mismatch: {name}")
    return data


def index(data):
    return dict(line.split("  ", 1)[::-1] for line in data.decode().splitlines())


def check_manifest(manifest, kind, name, data):
    rows = [line.split() for line in manifest.splitlines()]
    expected = [
        kind, name, str(len(data)),
        "BLAKE2B", hashlib.blake2b(data).hexdigest(),
        "SHA512", hashlib.sha512(data).hexdigest(),
    ]
    if expected not in rows:
        raise ValueError(f"Manifest mismatch: {name}")


def excerpt(archive, root, spec):
    name, _, span = spec.partition(":")
    member = archive.getmember(f"{root}/{name}")
    if not member.isfile():
        raise ValueError(f"expected regular member: {name}")
    data = archive.extractfile(member).read()
    if span:
        first, last = map(int, span.split("-"))
        lines = data.splitlines(keepends=True)
        if not 1 <= first <= last <= len(lines):
            raise ValueError(f"invalid range: {spec}")
        data = b"".join(lines[first - 1:last])
        name += f".lines-{span}.txt"
    return f"{root}/{name}", data


def build(cache, out, fetch=False):
    release = f"{DATASET}-sources/resolve/{SOURCE}"
    public = f"{DATASET}/resolve/{PUBLIC}/{PART}"
    sums = index(verified(cache, release, "SHA256SUMS", SOURCE_SUM, fetch))
    part = index(verified(cache / "part", public, "SHA256SUMS", PART_SUM, fetch))
    owners = {}
    provenance = {}
    files = {}

    def source(path):
        return verified(cache, release, path, sums[path], fetch)

    def record(path, data):
        files[path] = data
        return {"path": "pilot2/" + path, "sha256": sha(data)}

    for cpv, target in TARGETS.items():
        folder = "gentoo/app-admin/" + target["package"]
        recipe = cpv.split("/")[1] + ".ebuild"
        manifest = source(f"{folder}/Manifest").decode()
        ebuild = source(f"{folder}/{recipe}")
        check_manifest(manifest, "EBUILD", recipe, ebuild)
        expression = target["license"]
        if f'LICENSE="{expression}"' not in ebuild.decode().splitlines():
            raise ValueError(f"LICENSE mismatch: {cpv}")
        path = target["archive"]
        if sums[path] != target["sha256"]:
            raise ValueError(f"release mismatch: {path}")
        data = source(path)
        check_manifest(manifest, "DIST", Path(path).name, data)
        provenance[cpv] = {"path": path, "sha256": sums[path], "size": len(data)}
        with tarfile.open(fileobj=io.BytesIO(data)) as archive:
            upstream = [
                record(*excerpt(archive, target["root"], spec))
                for spec in target["members"]
            ]
        texts = {}
        for token in expression.split():
            if token not in {"||", "(", ")"}:
                name = f"notices/{token}.txt"
                text = verified(cache / "part", public, name, part[name], fetch)
                texts[token] = record(name, text)
        owners[cpv] = {
            "license": expression,
            "upstream": upstream,
            "texts": texts,
            "exceptions": [target["review"]],
        }

    out.mkdir(parents=True)
    for name, data in files.items():
        path = out / "sources" / "pilot2" / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(data)
    result = {
        "owners": owners,
        "archives": provenance,
        "source_revision": SOURCE,
        "public_revision": PUBLIC,
        "part": PART,
    }
    (out / "evidence.json").write_text(json.dumps(result, indent=2) + "\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cache", type=Path)
    parser.add_argument("out", type=Path)
    parser.add_argument("--fetch", action="store_true", help="download missing inputs")
    args = parser.parse_args()
    build(args.cache, args.out, args.fetch)
