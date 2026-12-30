#!/usr/bin/env python3
# /// script
# requires-python = ">=3.11"
# dependencies = ["pyarrow>=17"]
# ///
"""Prepare private wave 35 part 05 notice evidence without evaluating any recipes."""

import argparse
import json
from pathlib import Path
import re
import sys
import tarfile

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from attachment_review import CPV, MANIFEST, PILOT
from pilot.part2.extract import DATASET, check_manifest, index, sha, verified
from pilot.part3.extract_part3 import excerpts
from review_notices import decode
from sources import REV, SUMS, Release

PART = "gentoo-debug/recovery-20261230/w001/part-01"
TARGETS = decode(Path(__file__).with_name("targets.json").read_bytes())
CODE = (".c", ".h", ".cpp", ".cc", ".mm", ".h.in", ".h.cmake", ".java", ".ui")
COMMENT = re.compile(rb"/\*.*?\*/|^[ \t]*//[^\n]*(?:\n[ \t]*//[^\n]*)*", re.S | re.M)
CREDIT = re.compile(rb"copyright|\(c\)\s*\d{4}|authors?:|written by|created by|@author|\xc2\xa9", re.I)
TERMS = re.compile(
    rb"licen[cs]e|\b[la]?gpl\b|public[- ]domain|redistribut|terms of use|permission to use", re.I
)


def preamble(name, data):
    """Find a single banner in the pinned files. Additional notices use explicit ranges."""
    if name.endswith(".po"):
        # Include the translator and language-team fields of the initial entry.
        block = data.split(b"\n\n", 1)[0]
        return "1-" + str(block.count(b"\n") + 1)
    if name.endswith(".svg"):
        match = re.search(rb"<metadata\b.*?</metadata>", data, re.S)
        if not match or not re.search(rb"dc:(?:creator|rights)|cc:license", match[0]):
            return
    elif name.endswith(".ui"):
        match = re.search(rb"<(?:author|comment)>.*?</comment>", data, re.S)
        if not match:
            return
    elif name.endswith(CODE):
        for match in COMMENT.finditer(data):
            if data.count(b"\n", 0, match.start()) >= 10:
                return
            if TERMS.search(match[0]) or CREDIT.search(match[0]):
                break
        else:
            return
    else:
        return
    first = 1 + data.count(b"\n", 0, match.start())
    last = first + match[0].count(b"\n")
    return f"{first}-{last}"


def fingerprint(values):
    return sha(json.dumps(values, sort_keys=True).encode())


def selections(archive, target):
    """Read once in tar order. Bind even files without a selected notice."""
    root = target["root"]
    seen, hashes, spans, contents = set(), {}, {}, {}
    for entry in archive:
        full = entry.name
        if (not full.isprintable() or full.startswith("/") or ".." in Path(full).parts
                or Path(full).as_posix() != full or "\\" in full
                or not (full.startswith(root + "/") or (full == root and entry.isdir()))):
            raise ValueError(f"unexpected member path: {full}")
        if full in seen:
            raise ValueError(f"duplicate member: {full}")
        seen.add(full)
        if entry.isdir():
            continue
        if not entry.isfile():
            raise ValueError(f"expected regular member: {full}")
        name = full[len(root) + 1:]
        data = archive.extractfile(entry).read()
        hashes[name] = sha(data)
        contents[name] = data
    if fingerprint(hashes) != target["members_sha256"]:
        raise ValueError(f"member hash mismatch: {root}")

    for ranges, names in target["ranges"].items():
        for name in names.split():
            if name in spans or name not in hashes:
                raise ValueError(f"expected one regular member: {name}")
            spans[name] = ranges
    for name, data in contents.items():
        if name not in spans and (ranges := preamble(name, data)):
            spans[name] = ranges
    unselected = sorted(n for n in hashes if n.endswith(CODE) and n not in spans)
    return hashes, spans, contents, unselected


def notice_parts(data, ranges):
    """Use exact text fields from a few pinned PNG and TIFF members."""
    if not ranges.startswith("B"):
        yield from excerpts(data, ranges)
        return
    for span in ranges.split():
        match = re.fullmatch(r"B(\d+)-(\d+)\.[A-Za-z]+", span)
        if not match or not 0 <= int(match[1]) < int(match[2]) <= len(data):
            raise ValueError(f"invalid byte range: {span}")
        yield "." + span, data[int(match[1]):int(match[2])]


def collect(path, target, save):
    with tarfile.open(path) as archive:
        members, spans, contents, unselected = selections(archive, target)
    selected, no_terms, no_credit, linking = {}, [], [], {}
    for name, ranges in sorted(spans.items()):
        prefix = target["root"] + "/" + name
        parts = {}
        for suffix, content in notice_parts(contents[name], ranges):
            parts[suffix.removeprefix(".L").removeprefix(".") or "all"] = content
            save(prefix + suffix, content)
        selected[name] = {k: sha(v) for k, v in parts.items()}
        if name.endswith(CODE):
            notice = b"\n".join(parts.values())
            if not TERMS.search(notice):
                no_terms.append(name)
            if not CREDIT.search(notice):
                no_credit.append(name)
            # Record literal markers only. An executable may involve other files.
            lower = notice.lower()
            if b"as a special exception, the authors of sane" in lower:
                linking[name] = ["opening"]
                if b"if you submit changes" in lower:
                    linking[name].append("submission")
                if b"if you write modifications" in lower:
                    linking[name].append("modification")
            elif b"gpl + sane exception" in lower:
                linking[name] = ["reference only"]
    if fingerprint(selected) != target["excerpts_sha256"]:
        raise ValueError(f"excerpt hash mismatch: {path.name}")
    result = dict(root=target["root"], sha256=target["sha256"], size=target["size"],
                  members=members, excerpts=selected, unselected=unselected,
                  no_terms_marker=no_terms, no_credit_marker=no_credit)
    if linking:
        result["sane_exception_markers"] = linking
    return result


def check_license(data, expected, cpv):
    assignments = re.findall(r"(?m)^[ \t]*(?:export[ \t]+)?LICENSE\+?=.*$", data.decode())
    if assignments != [f'LICENSE="{expected}"']:
        raise ValueError(f"unexpected LICENSE for {cpv}")


def recipe(release, cpv, target, save):
    directory = "gentoo/" + CPV.fullmatch(cpv)[1]
    ebuild = directory + "/" + cpv.split("/")[1] + ".ebuild"
    configs = release.configs[cpv]
    uses = sorted(row["use"] for row in configs)
    if len(set(uses)) != len(configs) or len(uses) != target["configurations"]:
        raise ValueError(f"unexpected configurations for {cpv}")
    for row in configs:
        if (row["base_recipe"] or row["ebuild"] != ebuild
                or row["ebuild_sha256"] != release.hashes[ebuild]
                or sorted(row["files"]) != sorted(target["archives"])):
            raise ValueError(f"unexpected ebuild or distfiles for {cpv}")

    manifest_path = directory + "/Manifest"
    manifest = release.get(manifest_path).read_text()
    files = {manifest_path: release.hashes[manifest_path]}
    notices = {ebuild: "1-2"}
    for name, ranges in target.get("aux_ranges", {}).items():
        notices[directory + "/files/" + name] = ranges
    for path in [ebuild, *sorted(release.recipe_files[directory])]:
        if path == manifest_path:
            continue
        data = release.get(path).read_bytes()
        files[path] = sha(data)
        name = path.removeprefix(directory + "/")
        if path == ebuild:
            check_license(data, target["license"], cpv)
            kind = "EBUILD"
        elif name.startswith("files/"):
            kind, name = "AUX", name[6:]
        else:
            kind = "MISC"
        check_manifest(manifest, kind, name, data)
        if path in notices:
            for suffix, part in excerpts(data, notices[path]):
                save(path + suffix, part)
    if notices.keys() - files.keys():
        raise ValueError(f"missing Gentoo notice for {cpv}")
    return manifest, dict(revision=REV, sums=SUMS, use=uses, files=files, ranges=notices)


def pilot(cache, fetch):
    root = cache / PILOT / PART
    url = f"{DATASET}/resolve/{PILOT}/{PART}"
    sums = index(verified(root, url, "SHA256SUMS", MANIFEST, fetch))

    def read(name):
        return verified(root, url, name, sums[name], fetch)

    for name in ("recipes.json", "base-recipes.json"):
        if any(row["cpv"] in TARGETS for row in decode(read(name))):
            raise ValueError(f"unexpected target in pilot {name}")
    return {key: read(f"notices/{key}.txt")
            for key in ("BSD", "GPL-2", "GPL-3", "ISC", "LGPL-2.1")}


def prepare(cache, out, fetch=False):
    if out.exists():
        raise FileExistsError(out)
    release = Release(cache, offline=not fetch)
    shared = pilot(cache, fetch)
    owners, audit, pending = {}, {}, {}

    def save(name, data):
        if (name in pending or not name.isprintable() or ".." in Path(name).parts
                or Path(name).is_absolute() or not data.strip() or b"\0" in data
                or len(data) > 16 << 20):
            raise ValueError(f"duplicate or invalid notice: {name}")
        data.decode("utf-8")
        pending[name] = data
        return {"path": "wave35part05/" + name, "sha256": sha(data)}

    texts = {}
    for cpv, target in TARGETS.items():
        upstream = []

        def notice(name, data):
            # review_notices.py labels each excerpt with its basename only.
            upstream.append(save(name.replace("/", "__"), data))

        manifest, info = recipe(release, cpv, target, notice)
        info["archives"] = {}
        for name, archive in target["archives"].items():
            row = release.sources[cpv, name]
            if (row["license"] != target["license"] or row["sha256"] != archive["sha256"]
                    or row["size"] != archive["size"]):
                raise ValueError(f"unexpected source row for {cpv}: {name}")
            path = release.get(name, row["sha256"], row["size"])
            check_manifest(manifest, "DIST", path.name, path.read_bytes())
            info["archives"][name] = collect(path, archive, notice)

        keys = [term.removesuffix("+") for term in target["license"].split()]
        keys.extend(target["additional_texts"])
        for key in keys:
            if key not in texts:
                name = "gentoo/licenses/" + key
                data = release.get(name).read_bytes()
                if key in shared and shared[key] != data:
                    raise ValueError(f"pilot text mismatch: {key}")
                texts[key] = save(name, data)
        info["pilot"] = dict(revision=PILOT, part=PART, sums=MANIFEST,
                             matching_texts=sorted(set(keys) & shared.keys()))
        audit[cpv] = info
        owners[cpv] = dict(license=target["license"], upstream=upstream,
                           texts={key: texts[key] for key in keys}, exceptions=target["exceptions"])

    # Validate the complete batch before writing any evidence.
    evidence = {"owners": owners, "packages": {}}
    out.mkdir(mode=0o700, parents=True)
    root = out / "sources" / "wave35part05"
    for name, data in pending.items():
        dest = root / name
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(data)
    for name, value in [("members.json", audit), ("owners.json", evidence)]:
        (out / name).write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")
    return evidence


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cache", type=Path)
    parser.add_argument("out", type=Path)
    parser.add_argument("--fetch", action="store_true")
    args = parser.parse_args()
    prepare(args.cache, args.out, args.fetch)
