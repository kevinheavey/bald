#!/usr/bin/env python3
"""Stage only notice attachments. Write a private, uncertified draft to stdout."""

import argparse
import hashlib
import json
import re
from pathlib import Path

# ccdc15369331c3f30017552b19ee2e2250848f6e, recovery-20261229-b/w001/part-01
MANIFEST = "007cee97735b379933ba6a0880298b8872a81e5b8722f694b1a46fe5d8af035f"
SOURCES = "d816a027f196fc4fa25e17e3fa50815deac0e394"
BASE_TEXTS = {
    "sys-libs/glibc-2.43-r7": [
        "glibc-2.43-COPYING.LESSERv2",
        "glibc-2.43-COPYING.LIB",
        "glibc-2.43-LICENSES",
    ],
    "sys-libs/ncurses-6.5_p20251220": ["ncurses-6.5-COPYING"],
    "sys-libs/zlib-1.4": ["zlib-1.4-LICENSE"],
}
NAME = re.compile(r"[A-Za-z0-9_+][A-Za-z0-9_.+-]*")
CPV = re.compile(
    r"[\w+][\w.+-]*/[\w+][\w.+-]*-\d+(?:\.\d+)*[a-z]?(?:_(?:alpha|beta|pre|rc|p)\d*)*(?:-r\d+)?",
    re.ASCII,
)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def unique(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            raise ValueError(f"duplicate key: {key}")
        result[key] = value
    return result


def decode(data):
    return json.loads(data, object_pairs_hook=unique)


def checked(root, name, digest):
    path = root / name
    if (
        not name
        or Path(name).is_absolute()
        or not name.isprintable()
        or ".." in Path(name).parts
    ):
        raise ValueError(f"unsafe path: {name}")
    path.resolve(strict=True).relative_to(root.resolve())
    if not path.is_file() or path.stat().st_size > 16 << 20:
        raise ValueError(f"expected small regular file: {name}")
    data = path.read_bytes()
    if sha(data) != digest or not data.strip() or b"\0" in data:
        raise ValueError(f"invalid text or SHA-256 mismatch: {name}")
    return data


def public_part(root):
    if root is None:
        return {}, {}
    manifest = checked(root, "SHA256SUMS", MANIFEST)
    hashes = unique(
        line.split("  ", 1)[::-1] for line in manifest.decode().splitlines()
    )
    recipes = decode(checked(root, "base-recipes.json", hashes["base-recipes.json"]))
    return hashes, {row["cpv"]: row for row in recipes}


def coverage(captures, packages, targets, base, issues):
    """Inspect the reviewed subset only, using the packer's raw JSON digest."""
    if packages.keys() - targets:
        raise ValueError("unexpected target in packages")
    inputs = {}
    for cpv in sorted(targets):
        approved = packages.get(cpv, {}).get("approved", {})
        if not approved:
            issues.append(f"{cpv}: no selected records")
            continue
        pending = set(approved)
        folder = captures / cpv.replace("/", "__") / "records/links-bfd"
        for path in sorted(folder.glob("*.json")):
            data = path.read_bytes()
            digest = sha(data)
            if digest not in approved:
                continue
            if digest not in pending:
                raise ValueError(f"duplicate record: {digest}")
            pending.remove(digest)
            record = decode(data)
            owners = approved[digest]["input_owners"]
            seen = set()
            label = f"{cpv} {digest}"
            if not record.get("inputs"):
                issues.append(f"{label}: no inputs")
            for group in ("inputs", "response_files"):
                for item in record.get(group, []):
                    name = item["path"]
                    seen.add(name)
                    owner = owners.get(name)
                    if owner != cpv and owner not in base:
                        issues.append(
                            f"{label}: uncovered {group} {name!r} owner={owner!r}"
                        )
                    else:
                        inputs.setdefault(owner, []).append([cpv, digest, group, name])
                    if item.get("error") or not re.fullmatch(
                        "[0-9a-f]{64}", item.get("sha256") or ""
                    ):
                        issues.append(f"{label}: incomplete {group} {name!r}")
            for name in sorted(owners.keys() - seen):
                issues.append(f"{label}: stale ownership {name!r}")
        for digest in sorted(pending):
            issues.append(f"{cpv}: missing capture {digest}")

    return inputs


def review(args):
    targets = decode(args.recipes.read_bytes())
    base = decode(args.base_recipes.read_bytes())
    rows = unique((r["cpv"], r) for r in targets + base)
    if not targets or not all(CPV.fullmatch(c) for c in rows):
        raise ValueError("expected targets and exact category/package-version CPVs")
    unique((cpv.replace("/", "__"), cpv) for cpv in rows)
    installed = {r["cpv"] for r in base}
    evidence = decode(args.evidence.read_bytes())
    reviewed = evidence["owners"]
    if reviewed.keys() - rows.keys():
        raise ValueError("unexpected CPV in reviewed owners")
    hashes, pinned = public_part(args.public_part)
    issues, warnings = [], []
    inputs = coverage(
        args.captures, evidence["packages"], rows.keys() - installed, installed, issues
    )
    owners, files, uncovered = {}, {}, {}
    lines = [
        "# Input licenses and attribution",
        "",
        (
            "Each file retains its upstream terms. See notices/ for attribution and license texts, "
            "tools/LICENSE for the helpers and invocations.parquet for ownership."
        ),
        "",
        "| Package | Gentoo expression |",
        "| --- | --- |",
    ]
    for cpv, row in sorted(rows.items()):
        before = len(issues)
        flags = row["flags" if cpv in installed else "effective"]
        expression = flags.get("LICENSE", "").strip()
        info = reviewed.get(cpv, {})
        if expression and not re.fullmatch(r"[A-Za-z0-9+_.?!()| -]+", expression):
            raise ValueError(f"{cpv}: invalid LICENSE characters")
        for note in info.get("exceptions", []):
            warnings.append(f"{cpv}: reviewed exception requires verification: {note}")
        if not expression or info.get("license") != expression:
            issues.append(f"{cpv}: missing or inconsistent reviewed LICENSE")
        lines.append(f"| {cpv} | {expression.replace('|', '&#124;')} |")
        restrictions = {flags.get("RESTRICT"), info.get("restrict")} - {None}
        if not restrictions:
            issues.append(f"{cpv}: unknown RESTRICT")
        if len(restrictions) > 1:
            issues.append(f"{cpv}: conflicting RESTRICT evidence")
        for value in sorted(restrictions):
            tokens = set(value.replace("(", " ").replace(")", " ").split())
            if tokens:
                report = issues if tokens & {"bindist", "mirror", "fetch"} else warnings
                report.append(f"{cpv}: RESTRICT {value}")

        paths = set()

        def add(name, data, paths=paths):
            path = f"notices/{name}.txt"
            if files.setdefault(path, data) != data:
                raise ValueError(f"conflicting notice: {path}")
            paths.add(path)

        def reuse(name):
            path = f"notices/{name}.txt"
            if path in hashes:
                add(name, checked(args.public_part, path, hashes[path]))
                return True
            return False

        def local(item):
            return checked(args.sources, item["path"], item["sha256"])

        upstream = info.get("upstream", [])
        if upstream:
            parts = [cpv.encode(), expression.encode()]
            for item in upstream:
                parts.extend([Path(item["path"]).name.encode(), local(item)])
            add(cpv.replace("/", "__"), b"\n\n".join(parts))
        elif cpv in installed and cpv in BASE_TEXTS and row == pinned.get(cpv):
            for name in BASE_TEXTS[cpv]:
                if not reuse(name):
                    issues.append(f"{cpv}: missing pinned {name}")
        else:
            issues.append(f"{cpv}: missing upstream attribution")

        if expression in {"BSD", "MIT", "ISC", "ZLIB", "public-domain"}:
            warnings.append(
                f"{cpv}: verify upstream attribution and precise {expression} variant"
            )
        terms = expression.split()
        if (
            len(terms) != 1
            or "?" in expression
            or "+" in expression
            or "|" in expression
        ):
            warnings.append(
                f"{cpv}: review alternatives, conditions and versions: {expression}"
            )
        names = set()
        for term in terms:
            if term in {"||", "(", ")"} or term.endswith("?"):
                continue
            name = re.sub(r"(?<=\d)\+$", "", term)
            if not NAME.fullmatch(name):
                issues.append(f"{cpv}: ambiguous license token {term!r}")
            else:
                names.add(name)
        if not names:
            issues.append(f"{cpv}: no license texts identified")
        if cpv.startswith("sys-devel/gcc-") and not cpv.startswith(
            "sys-devel/gcc-config-"
        ):
            warnings.append(
                f"{cpv}: GCC plugin and runtime exception eligibility require separate review"
            )
        texts = info.get("texts", {})
        for name in sorted(names | texts.keys()):
            if not NAME.fullmatch(name):
                raise ValueError(f"invalid license name: {name}")
            if "exception" in name.lower() or name not in names:
                warnings.append(f"{cpv}: verify exception or additional terms {name}")
            if name in texts:
                add(name, local(texts[name]))
            elif (
                "__" in name
                or name in {n for group in BASE_TEXTS.values() for n in group}
                or not reuse(name)
            ):
                issues.append(f"{cpv}: missing license text {name}")
        if len(issues) > before:
            uncovered[cpv] = inputs.get(cpv, [])
        owners[cpv] = {
            "license": expression,
            "redistributable": False,
            "notices": sorted(paths),
        }

    lines += [
        "",
        "## Source and build records",
        "",
        (
            "See sources.parquet for archive URLs, sizes and SHA-256 digests, including "
            f"[pinned sources](https://huggingface.co/datasets/kheavey/gentoo-linker-corpus-sources/tree/{SOURCES}) "
            "where available. See recipes.json for target flags and tree file hashes, "
            "base-recipes.json for installed recipes and build environments in the verified base.tar, "
            "and README.md for capture and replay instructions. The GCC runtime exception "
            "applies only to eligible uses and does not generally cover the linker plugin."
        ),
        "",
    ]
    files["LICENSES.md"] = "\n".join(lines).encode()
    args.out.mkdir(parents=True)
    (args.out / "notices").mkdir()
    for path, data in files.items():
        (args.out / path).write_bytes(data)
    return {
        "owners": owners,
        "files": {p: sha(d) for p, d in files.items()},
        "issues": issues,
        "uncovered": uncovered,
        "warnings": warnings,
        "review_required": True,
    }


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    for option in ("recipes", "base-recipes", "captures", "sources", "evidence", "out"):
        parser.add_argument("--" + option, type=Path, required=True)
    parser.add_argument("--public-part", type=Path)
    args = parser.parse_args(argv)
    try:
        result = review(args)
    except (OSError, ValueError, KeyError, TypeError, AttributeError) as exc:
        parser.error(str(exc))
    print(json.dumps(result, indent=2, sort_keys=True))
    return int(bool(result["issues"]))


if __name__ == "__main__":
    raise SystemExit(main())
