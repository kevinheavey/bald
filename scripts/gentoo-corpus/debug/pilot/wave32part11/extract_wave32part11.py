"""Prepare private wave 32 part 11 owner evidence from verified release distfiles."""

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


NOTE = "Linux-syscall-note"
NOTE_URL = "https://cdn.jsdelivr.net/gh/spdx/license-list-data@v3.26.0/text/Linux-syscall-note.txt"
NOTE_SHA = "5bcef4fedbfc08776630e65d5d0d074dd31208037eddb167ca46a9ec4f737764"
CODE = (".c", ".h", ".cc", ".hh", ".y", ".x", ".pl", ".h.in", ".c.t0", ".rl")
COMMENT = re.compile(
    rb"/\*.*?\*/|(?:^[ \t]*//[^\n]*(?:\n|$))+", re.MULTILINE | re.DOTALL
)
CREDIT = re.compile(
    rb"copyr(?:ight| )|\(c\)\s*\d{4}|written by|author:|public domain|\xc2\xa9",
    re.IGNORECASE,
)
TERMS = re.compile(
    rb"licen[sc]e|public domain|redistribution|permission (?:to use|is)|\b[LA]?GPL|freely distributed",
    re.IGNORECASE,
)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def members(data, root):
    files = {}
    with tarfile.open(fileobj=io.BytesIO(data)) as archive:
        for entry in archive:
            if entry.isdir():
                continue
            name = entry.name.removeprefix(root + "/")
            if entry.islnk() and name.startswith("distro/"):
                continue
            if (
                name == entry.name
                or name in files
                or not entry.isfile()
                or Path(name).is_absolute()
                or ".." in Path(name).parts
            ):
                raise ValueError(f"unexpected archive member: {entry.name}")
            files[name] = archive.extractfile(entry).read()
    return files


def candidates(files, scope):
    names = {
        n
        for n in files
        if n.endswith(CODE) and ("*" in scope or n.startswith(tuple(scope)))
    }
    # Knot's Redis module includes C implementations from outside src/redis.
    if "src/redis/" in scope:
        todo = list(names)
        while todo:
            parent = Path(todo.pop())
            for inc in re.findall(
                rb'^\s*#\s*include\s+"([^"]+)"', files[str(parent)], re.MULTILINE
            ):
                for base in (parent.parent, Path("src")):
                    child = str(base / inc.decode())
                    if child in files:
                        if child not in names:
                            names.add(child)
                            todo.append(child)
                        break
    return names


def notices(data):
    for match in COMMENT.finditer(data):
        block = match.group()
        if (
            CREDIT.search(block)
            or TERMS.search(block)
            or re.search(rb"fetchmail|chan_iax2|viewfax", block, re.IGNORECASE)
        ):
            yield match.start(), block


def helper_exceptions(data):
    # Keep build and packaging exceptions separate from the target notices.
    for match in re.finditer(rb"(?m)(?:^(?:#|dnl)[^\n]*(?:\n|$))+", data):
        block = match.group()
        if b"special exception" in block.lower():
            yield match.start(), block


def inventory(files, target):
    docs = set()
    for pattern in target["documents"]:
        found = {
            n
            for n in files
            if Path(n).match(pattern) and n.count("/") == pattern.count("/")
        }
        if not found:
            raise ValueError(f"missing document: {pattern}")
        docs.update(found)
    code = candidates(files, target["scope"])
    result = {}
    for name, data in sorted(files.items()):
        item = {"sha256": sha(data)}
        result[name] = item
        if name in docs:
            item["kind"] = "document"
        elif name in code:
            item["kind"] = "candidate"
            blocks = b"\n".join(block for _, block in notices(data))
            item["gaps"] = [
                key
                for key, regex in (("credit", CREDIT), ("terms", TERMS))
                if not regex.search(blocks)
            ]
        else:
            item["kind"] = "outside"
    return result


def prepare(out, mirror=None):
    hashes = {"SHA256SUMS": SUMS, NOTE: NOTE_SHA}

    def read(name):
        digest = hashes[name]
        if mirror is None:
            data = subprocess.check_output(
                [
                    "curl",
                    "-qfsSL",
                    "--retry",
                    "3",
                    "--proto",
                    "=https",
                    NOTE_URL if name == NOTE else f"{URL}/{name}",
                ]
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
        name = "wave32part11/" + name
        path = root / name
        path.resolve().relative_to(root.resolve())
        path.parent.mkdir(parents=True, exist_ok=True)
        with path.open("xb") as stream:
            stream.write(data)
        return {"path": name, "sha256": sha(data)}

    owners = {}
    audit = {}
    texts = {}
    for cpv, target in TARGETS.items():
        pf = cpv.split("/")[1]
        package = re.sub(r"-r\d+$", "", pf)
        recipe = "gentoo/" + cpv.split("/")[0] + "/" + package.rsplit("-", 1)[0]
        ebuild = read(f"{recipe}/{pf}.ebuild")
        expression = target["license"]
        if f'LICENSE="{expression}"'.encode() not in ebuild.splitlines():
            raise ValueError(f"unexpected LICENSE in {cpv}")
        archive = target["archive"]
        if hashes[archive] != target["sha256"]:
            raise ValueError(f"source index mismatch for {archive}")
        data = read(archive)
        if len(data) != target["size"]:
            raise ValueError(f"size mismatch for {archive}")
        dist = (
            f"DIST {Path(archive).name} {len(data)} BLAKE2B {hashlib.blake2b(data).hexdigest()} "
            f"SHA512 {hashlib.sha512(data).hexdigest()}"
        )
        if dist not in read(f"{recipe}/Manifest").decode().splitlines():
            raise ValueError(f"Manifest mismatch for {archive}")

        files = members(data, target["root"])
        rows = inventory(files, target)
        audit[cpv] = rows
        upstream = []
        for name, row in rows.items():
            raw = files[name]
            stem = cpv.replace("/", "__") + "/" + name.replace("/", "__")
            if row["kind"] == "document":
                row["document"] = save(stem, raw)
                upstream.append(row["document"])
            else:
                candidate = row["kind"] == "candidate"
                pieces = notices(raw) if candidate else helper_exceptions(raw)
                for start, block in pieces:
                    ref = save(f"{stem}.byte{start}", block)
                    row.setdefault("excerpts", []).append(
                        dict(ref, offset=start, length=len(block))
                    )
                    if candidate:
                        upstream.append(ref)
        pin = sha(json.dumps(rows, sort_keys=True, separators=(",", ":")).encode())
        if pin != target["members_sha256"]:
            raise ValueError(f"member or excerpt mismatch for {cpv}")
        local = {}
        for token in expression.split() + target["additional_texts"]:
            if token in ("||", "(", ")"):
                continue
            key = token.removesuffix("+")
            if key not in texts:
                path = NOTE if key == NOTE else f"gentoo/licenses/{key}"
                texts[key] = save(path, read(path))
            local[key] = texts[key]
        owners[cpv] = {
            "license": expression,
            "upstream": upstream,
            "texts": local,
            "exceptions": target["exceptions"],
        }

    (out / "members.json").write_text(json.dumps(audit, indent=2) + "\n")
    result = {"owners": owners, "packages": {}}
    (out / "owners.json").write_text(json.dumps(result, indent=2) + "\n")
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("out", type=Path, help="new private directory")
    parser.add_argument("--mirror", type=Path, help="offline source repository root")
    args = parser.parse_args()
    prepare(args.out, args.mirror)
