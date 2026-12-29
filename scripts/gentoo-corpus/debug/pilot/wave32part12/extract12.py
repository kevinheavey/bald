"""Prepare private target evidence for the nine wave 32 part 12 packages."""

import argparse
import io
import json
from pathlib import Path
import re
import sys
import tarfile

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from part2.extract import (
    DATASET,
    SOURCE,
    SOURCE_SUM,
    check_manifest,
    index,
    sha,
    verified,
)

PUBLIC = "74401795299e7be1654b8dd0f72a8b41ab0f639e"
PART = "gentoo-debug/recovery-20261230/w001/part-01"
PART_SUM = "a9c4350180b91655b6780ee17637626efb24df9d73ed35070d5d9c892d0a94fd"
TARGETS = json.loads(Path(__file__).with_name("targets.json").read_bytes())
CODE = (
    ".c",
    ".h",
    ".cc",
    ".cpp",
    ".cxx",
    ".hpp",
    ".hxx",
    ".inc",
    ".ph",
    ".l",
    ".y",
    ".rs",
    ".h.in",
    ".c.in",
    ".mm",
    ".m",
)
COMMENTS = re.compile(rb"/\*.*?\*/|(?:^[ \t]*//[^\n]*\n)+", re.M | re.S)
MARK = re.compile(
    rb"copyright|\(c\)\s*\d{4}|license|public domain|permission (?:is|to use)|"
    rb"redistribution and use|no copyright|author:|contributed by|written by|initial version:|taken from the hp2xx",
    re.I,
)
HELPERS = {"config.guess", "config.sub", "compile", "depcomp", "missing", "ar-lib"}


def collect(data, target):
    """Bind whole member hashes, byte offsets and deduplicated notice bytes."""
    explicit = target["members"]
    members = {}
    notices = {}
    helpers = {}
    prefix = target["root"] + "/"
    with tarfile.open(fileobj=io.BytesIO(data)) as archive:
        for item in archive:
            name = item.name.removeprefix(prefix)
            code = name.endswith(CODE)
            helper = Path(name).name in HELPERS
            if not (code or helper or name in explicit):
                continue
            if not item.name.startswith(prefix) or name in members or not item.isfile():
                raise ValueError(f"unexpected member: {item.name}")
            raw = archive.extractfile(item).read()
            spans = []
            if name in explicit:
                lines = raw.splitlines(keepends=True)
                first, last = explicit[name] or (1, len(lines))
                if not 1 <= first <= last <= len(lines):
                    raise ValueError(f"invalid range: {name}")
                spans.append(
                    (len(b"".join(lines[: first - 1])), len(b"".join(lines[:last])))
                )
            if code:
                spans.extend(
                    m.span() for m in COMMENTS.finditer(raw) if MARK.search(m[0])
                )
            if helper:
                # Keep build exceptions separate from target attribution.
                match = re.search(
                    rb"^# [^\n]*special exception.*?(?=^#[ \t]*$|^[^#])",
                    raw,
                    re.M | re.S,
                )
                if match:
                    spans.append(match.span())
            refs = []
            for start, end in spans:
                chunk = raw[start:end]
                digest = sha(chunk)
                group = helpers if helper else notices
                group.setdefault(digest, (name, chunk))
                refs.append([start, end, digest])
            members[name] = {"sha256": sha(raw), "spans": refs}
    if missing := explicit.keys() - members.keys():
        raise ValueError(f"missing members: {missing}")
    return members, notices, helpers


def build(cache, out, fetch=False):
    source = f"{DATASET}-sources/resolve/{SOURCE}"
    public = f"{DATASET}/resolve/{PUBLIC}/{PART}"
    sums = index(verified(cache, source, "SHA256SUMS", SOURCE_SUM, fetch))
    pilot = cache / "public"
    part = index(verified(pilot, public, "SHA256SUMS", PART_SUM, fetch))

    def load(name):
        return verified(cache, source, name, sums[name], fetch)

    owners = {}
    archives = {}
    files = {}

    def record(name, data):
        path = "wave32part12/" + name
        files[path] = data
        return {"path": path, "sha256": sha(data)}

    published = json.loads(
        verified(pilot, public, "recipes.json", part["recipes.json"], fetch)
    )
    if TARGETS.keys() & {row["cpv"] for row in published}:
        raise ValueError("pilot target overlap")
    for cpv, target in TARGETS.items():
        category, pf = cpv.split("/")
        package = re.split(r"-(?=\d)", pf, maxsplit=1)[0]
        folder = f"gentoo/{category}/{package}"
        recipe = pf + ".ebuild"
        manifest = load(folder + "/Manifest").decode()
        ebuild = load(f"{folder}/{recipe}")
        check_manifest(manifest, "EBUILD", recipe, ebuild)
        expression = target["license"]
        if f'LICENSE="{expression}"' not in ebuild.decode().splitlines():
            raise ValueError(f"LICENSE mismatch: {cpv}")
        path = target["archive"]
        data = load(path)
        if sha(data) != target["sha256"] or len(data) != target["size"]:
            raise ValueError(f"archive mismatch: {cpv}")
        check_manifest(manifest, "DIST", Path(path).name, data)
        members, notices, helpers = collect(data, target)
        fingerprint = sha(json.dumps(members, sort_keys=True).encode())
        if fingerprint != target["inventory"]:
            raise ValueError(f"member or excerpt mismatch: {cpv}")

        def save(group):
            return [
                record(f"{pf}/{digest[:16]}-{Path(name).name}", chunk)
                for digest, (name, chunk) in group.items()
            ]

        archives[cpv] = {
            "path": path,
            "sha256": sha(data),
            "size": len(data),
            "root": target["root"],
            "members": members,
            "build_exceptions": save(helpers),
            "gaps": sorted(n for n, m in members.items() if not m["spans"]),
        }
        token = expression.rstrip("+")
        text = load("gentoo/licenses/" + token)
        name = f"notices/{token}.txt"
        if verified(pilot, public, name, part[name], fetch) != text:
            raise ValueError(f"pilot text mismatch: {token}")
        owners[cpv] = {
            "license": expression,
            "texts": {token: record(name, text)},
            "upstream": save(notices),
            "exceptions": [target["review"]],
        }

    out.mkdir(mode=0o700, parents=True)
    for name, data in files.items():
        dest = out / "sources" / name
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(data)
    evidence = {
        "source_revision": SOURCE,
        "public_revision": PUBLIC,
        "part": PART,
        "archives": archives,
        "owners": owners,
    }
    (out / "evidence.json").write_text(json.dumps(evidence, indent=2) + "\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cache", type=Path)
    parser.add_argument("out", type=Path)
    parser.add_argument("--fetch", action="store_true")
    args = parser.parse_args()
    build(args.cache, args.out, args.fetch)
