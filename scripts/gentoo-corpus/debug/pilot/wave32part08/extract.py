"""Prepare private wave32part08 owner evidence from verified release distfiles."""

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


def spans(name, data):
    """Inclusive original lines for the pinned source files only."""
    if name == "src/renattach.h":
        yield 50, 50
    if name == "cocoa/Classes/IRCClientSession.h":
        yield 35, 54
        return
    for block in re.finditer(rb"/\*.*?\*/", data, re.S):
        if re.search(
            rb"copyright|special exception|public domain|permission to use|"
            rb"redistribution and use|free software|SPDX-License",
            block[0], re.I,
        ):
            yield (data.count(b"\n", 0, block.start()) + 1,
                   data.count(b"\n", 0, block.end()) + 1)


def collect(data, target, save):
    upstream = []
    records = {}
    prefix = target["root"] + "/"
    with tarfile.open(fileobj=io.BytesIO(data)) as tar:
        for item in tar:
            name = item.name.removeprefix(prefix)
            whole = name in target["whole"]
            helper = name in ("ar-lib", "compile", "config.guess", "config.sub",
                              "depcomp", "missing", "ylwrap")
            if not (whole or helper or name.endswith((".c", ".h", ".cpp", ".m", ".y", ".l", ".h.in"))):
                continue
            if item.issym() and not whole and name not in records:
                records[name] = {"symlink": item.linkname, "gap": "verify alias"}
                continue
            if not item.isfile() or name in records or not item.name.startswith(prefix):
                raise ValueError(f"unexpected member {item.name}")
            content = tar.extractfile(item).read()
            lines = content.splitlines(keepends=True)
            parts = []
            record = records[name] = {"sha256": sha(content), "parts": parts}
            if whole:
                parts.append(save(item.name, content))
            elif helper:
                # Preserve the complete introductory exception paragraph separately.
                for i, line in enumerate(lines):
                    if b"special exception" in line.lower():
                        end = next(j for j in range(i + 1, len(lines))
                                   if not lines[j].startswith(b"#") or lines[j].strip() == b"#")
                        parts.append(save(f"{item.name}.L1-{end}", b"".join(lines[:end])))
                record["scope"] = "build helper"
                continue
            else:
                for first, last in spans(name, content):
                    if not 1 <= first <= last <= len(lines):
                        raise ValueError(item.name)
                    parts.append(save(f"{item.name}.L{first}-{last}", b"".join(lines[first-1:last])))
                if not parts:
                    record["gap"] = "no selected notice"
                elif name == "src/renattach.h":
                    record["gap"] = "copyright macro only"
            upstream.extend(parts)
    if set(target["whole"]) - records.keys() or not upstream:
        raise ValueError("missing upstream evidence")
    digest = sha(json.dumps(records, sort_keys=True).encode())
    if digest != target["members_sha256"]:
        raise ValueError(f"member inventory mismatch for {prefix}")
    return upstream, records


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

    out.mkdir(parents=True, mode=0o700)
    root = out / "sources"

    def save(name, data):
        path = root / name
        path.resolve().relative_to(root.resolve())
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(data)
        return {"path": name, "sha256": sha(data)}

    members = {}
    owners = {}
    texts = {}
    for cpv, target in TARGETS.items():
        category, pf = cpv.split("/")
        package = re.sub(r"-r\d+$", "", pf)
        recipe = f"gentoo/{category}/" + package.rsplit("-", 1)[0]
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

        upstream, members[cpv] = collect(data, target, save)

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

    (out / "members.json").write_text(json.dumps(members, indent=2) + "\n")
    result = {"owners": owners, "packages": {}}
    (out / "owners.json").write_text(json.dumps(result, indent=2) + "\n")
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("out", type=Path, help="new private directory")
    parser.add_argument("--mirror", type=Path, help="offline source repository root")
    args = parser.parse_args()
    prepare(args.out, args.mirror)
