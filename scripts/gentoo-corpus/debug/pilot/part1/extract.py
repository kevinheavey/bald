"""Prepare private Pilot1 owner evidence from verified release distfiles."""

import argparse
import hashlib
import io
import json
import re
import subprocess
import tarfile
from pathlib import Path

REV = "d816a027f196fc4fa25e17e3fa50815deac0e394"
URL = f"https://huggingface.co/datasets/kheavey/gentoo-linker-corpus-sources/resolve/{REV}"
SUMS = "4a59b7efeca172f5aa8ed7882ae812cd8c213084ab82fc4decba748fa8b1e7f3"
TARGETS = json.loads(Path(__file__).with_name("targets.json").read_bytes())


def sha(data):
    return hashlib.sha256(data).hexdigest()


def prepare(out, mirror=None):
    hashes = {"SHA256SUMS": SUMS}

    def read(name):
        digest = hashes[name]
        if mirror is None:
            data = subprocess.check_output(
                ["curl", "-qfsSL", "--retry", "3", "--proto", "=https", f"{URL}/{name}"]
            )
        else:
            data = (mirror / name).read_bytes()
        if sha(data) != digest:
            raise ValueError(f"SHA-256 mismatch for {name}")
        return data

    for line in read("SHA256SUMS").decode().splitlines():
        digest, path = line.split("  ", 1)
        hashes[path] = digest

    out.mkdir(parents=True)
    root = out / "sources"

    def save(name, data):
        path = root / name
        path.resolve().relative_to(root.resolve())
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(data)
        return {"path": name, "sha256": sha(data)}

    owners = {}
    texts = {}
    for cpv, target in TARGETS.items():
        pf = cpv.split("/")[1]
        package = re.sub(r"-r\d+$", "", pf)
        recipe = "gentoo/app-admin/" + package.rsplit("-", 1)[0]
        ebuild = read(f"{recipe}/{pf}.ebuild")
        expression = target["license"]
        if f'LICENSE="{expression}"'.encode() not in ebuild.splitlines():
            raise ValueError(f"unexpected LICENSE in {cpv}")
        archive = target["archive"]
        if hashes[archive] != target["sha256"]:
            raise ValueError(f"source index mismatch for {archive}")
        data = read(archive)
        dist = (
            f"DIST {Path(archive).name} {len(data)} BLAKE2B {hashlib.blake2b(data).hexdigest()} "
            f"SHA512 {hashlib.sha512(data).hexdigest()}"
        )
        if dist not in read(f"{recipe}/Manifest").decode().splitlines():
            raise ValueError(f"Manifest mismatch for {archive}")

        upstream = []
        with tarfile.open(fileobj=io.BytesIO(data), mode="r:gz") as tar:
            for member, span in target["members"].items():
                name = f"{package}/{member}"
                (item,) = [entry for entry in tar.getmembers() if entry.name == name]
                if not item.isfile():
                    raise ValueError(f"expected regular file {name}")
                content = tar.extractfile(item).read()
                if span:
                    first, last = span
                    lines = content.splitlines(keepends=True)
                    if not 1 <= first <= last <= len(lines):
                        raise ValueError(f"invalid lines for {name}")
                    content = b"".join(lines[first - 1 : last])
                    name += f".L{first}-{last}"
                upstream.append(save(name, content))

        local = {}
        for token in expression.split() + target.get("additional_texts", []):
            key = token.removesuffix("+")
            if key not in texts:
                path = f"gentoo/licenses/{key}"
                texts[key] = save(path, read(path))
            local[key] = texts[key]
        owners[cpv] = dict(
            license=expression, upstream=upstream, texts=local, exceptions=target["exceptions"]
        )

    result = {"owners": owners, "packages": {}}
    (out / "owners.json").write_text(json.dumps(result, indent=2) + "\n")
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("out", type=Path, help="new private directory")
    parser.add_argument("--mirror", type=Path, help="offline source repository root")
    args = parser.parse_args()
    prepare(args.out, args.mirror)
