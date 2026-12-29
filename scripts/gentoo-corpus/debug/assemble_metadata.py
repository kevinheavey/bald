#!/usr/bin/env python3
"""Combine reviewed public attachments offline. Stdout is a file hash map only."""

import argparse
import json
import re
import sys
import tempfile
from pathlib import Path

import review_metadata as metadata
import review_notices as notices
import validate
from validate import require

BUILD = {"build/" + name for name in [*metadata.BUILD, "packages"]}
PUBLIC = (
    BUILD
    | {"tools/" + name for name in metadata.TOOLS}
    | {
        "recipes.json",
        "base-recipes.json",
        "provenance.json",
        "root-symlinks.json",
    }
)


def read_stage(root, hashes):
    # Callers whitelist names first. Read once so the bytes checked are the
    # bytes staged, even if an input changes during assembly.
    require(root.is_dir() and not root.is_symlink(), f"invalid stage {root}")
    files = {}
    for name, digest in hashes.items():
        path = root / name
        require(
            not path.parent.is_symlink() and not path.is_symlink() and path.is_file(),
            f"invalid attachment {name}",
        )
        data = path.read_bytes()
        require(
            data.strip() and b"\0" not in data and metadata.digest(data) == digest,
            f"empty, binary or changed attachment {name}",
        )
        files[name] = data
    return files


def check_recipes(files, owners):
    targets = validate.index(notices.decode(files["recipes.json"]))
    base = notices.decode(files["base-recipes.json"])
    installed = validate.index(base) if base != [] else {}
    require(
        not targets.keys() & installed.keys()
        and targets.keys() | installed.keys() == owners.keys(),
        "owner coverage",
    )
    require(
        sorted(files["build/packages"].decode().splitlines()) == sorted(targets),
        "build/packages coverage",
    )
    owner_names = list(owners)
    for cpv, row in (targets | installed).items():
        require(notices.CPV.fullmatch(cpv), f"invalid CPV {cpv}")
        flags = row["effective" if cpv in targets else "flags"]
        metadata.check_flags(cpv, flags, owner_names)
        require(flags["LICENSE"] == owners[cpv]["license"], f"license mismatch {cpv}")
        if cpv in installed:
            continue
        require(
            set(metadata.FLAGS[:6]) <= flags.keys() <= set(metadata.FLAGS)
            and all(isinstance(v, str) for v in flags.values()),
            f"effective fields {cpv}",
        )
        for field in ("CFLAGS", "CXXFLAGS"):
            tokens = flags[field].split()
            require(
                [t for t in tokens if t.startswith("-O")] == ["-O0"]
                and "-g" in tokens
                and "-g0" not in tokens,
                f"debug {field} {cpv}",
            )


def provenance(files, hashes, note):
    pins = notices.decode(files["provenance.json"])
    require(pins.pop("template_revision") == metadata.REVISION, "template revision")
    require(pins.pop("build_sha256") == {k: hashes[k] for k in BUILD}, "build hashes")
    require(
        pins.pop("flags")
        == "See effective CFLAGS and CXXFLAGS in recipes.json and build/compile.sh"
        and pins == validate.PINS,
        "unexpected provenance",
    )
    require(
        notices.decode(files["root-symlinks.json"]) == validate.ROOT_LINKS,
        "runtime symlinks",
    )
    # Report common options, without implying identical flags or order.
    pins["flags"] = (
        "Effective CFLAGS and CXXFLAGS include -O0 -g. "
        "See recipes.json for exact values and build/ for overrides."
    )
    if note:
        require(note.isprintable(), "invalid public build note")
        pins["flags"] += " " + note
    return metadata.encode(pins)


def legal(files, owners):
    text = files["LICENSES.md"].decode()
    require(validate.PINS["sources"] in text, "missing pinned sources")
    rows, literal, referenced = [], [], set()
    available = files.keys() - PUBLIC - {"LICENSES.md"}
    for cpv, owner in sorted(owners.items()):
        require(owner["redistributable"] is False, f"expected unapproved draft {cpv}")
        expression = owner["license"]
        require(re.fullmatch(r"[A-Za-z0-9+_.?!()| -]+", expression), f"license {cpv}")
        row = f"| {cpv} | {expression} |"
        rows.append(f"| {cpv} | {expression.replace('|', '&#124;')} |")
        if "|" in expression:
            literal.append(row)
        paths = owner["notices"]
        require(
            isinstance(paths, list)
            and paths
            and len(paths) == len(set(paths))
            and set(paths) <= available,
            f"notices {cpv}",
        )
        referenced.update(paths)
        attribution = "notices/" + cpv.replace("/", "__") + ".txt"
        reused = {"notices/" + n + ".txt" for n in notices.BASE_TEXTS.get(cpv, [])}
        require(
            attribution in paths or (reused and reused <= set(paths)),
            f"missing attribution {cpv}",
        )
        terms = set()
        for token in expression.split():
            if token in ("||", "(", ")") or token.endswith("?"):
                continue
            name = token if token.endswith("++") else token.removesuffix("+")
            require(
                notices.NAME.fullmatch(name) and f"notices/{name}.txt" in paths,
                f"missing license text {cpv} {token}",
            )
            terms.add(name)
            files[f"notices/{name}.txt"].decode()
        require(terms, f"no license terms {cpv}")

    require(referenced == available, "notice coverage")
    table = [line for line in text.splitlines() if line.startswith("|")]
    require(
        table == ["| Package | Gentoo expression |", "| --- | --- |", *rows],
        "draft license table mismatch",
    )
    tree = validate.PINS["tree"]
    text += f"\n[Pinned Gentoo tree](https://github.com/gentoo/gentoo/tree/{tree})\n"
    # Literal pipes in a GFM table create extra cells. Keep the rendered table
    # intact and provide validate.check_sources with the lossless rows too.
    if literal:
        text += (
            "\nLiteral Gentoo alternatives\n\n```text\n"
            + "\n".join(literal)
            + "\n```\n"
        )
    return text.encode()


def assemble(metadata_dir, hashes, notice_dir, draft, out, note=""):
    for root in (metadata_dir, notice_dir):
        require(
            not out.resolve().is_relative_to(root.resolve()),
            "output inside review stage",
        )
    require(not out.exists() and not out.is_symlink(), "destination exists")
    require(hashes.keys() == PUBLIC, "metadata file set")
    require(
        draft["review_required"] is True
        and draft["issues"] == []
        and draft["uncovered"] == {},
        "unresolved notice review",
    )
    names = draft["files"]
    require(
        "LICENSES.md" in names
        and all(
            re.fullmatch(r"notices/[\w+][\w.+-]*\.txt", n)
            for n in names.keys() - {"LICENSES.md"}
        ),
        "unexpected notice path",
    )
    files = read_stage(metadata_dir, hashes) | read_stage(notice_dir, names)
    check_recipes(files, draft["owners"])
    files["provenance.json"] = provenance(files, hashes, note)
    files["LICENSES.md"] = legal(files, draft["owners"])

    out.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=out.parent) as tmp:
        for name, data in files.items():
            path = Path(tmp) / name
            path.parent.mkdir(exist_ok=True)
            path.write_bytes(data)
        Path(tmp).rename(out)
    return {name: metadata.digest(data) for name, data in files.items()}


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("metadata", "metadata-files", "notices", "draft", "out"):
        parser.add_argument("--" + key, type=Path, required=True)
    parser.add_argument(
        "--public-build-note", default="", help="reviewed campaign detail"
    )
    args = parser.parse_args(argv)
    try:
        hashes = notices.decode(args.metadata_files.read_bytes())
        draft = notices.decode(args.draft.read_bytes())
        result = assemble(
            args.metadata, hashes, args.notices, draft, args.out, args.public_build_note
        )
    except (OSError, ValueError, KeyError, TypeError, AttributeError) as exc:
        print(f"assemble_metadata: {exc}", file=sys.stderr)
        return 1
    print(json.dumps(result, sort_keys=True, indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())
