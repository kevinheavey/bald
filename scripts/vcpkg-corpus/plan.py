#!/usr/bin/env python3
"""Print candidate x64-dynamic jobs as JSON lines, one workflow input per line. Does not dispatch."""
import argparse
import json
import re
import sys
import tomllib

import dataset
import licences


def supports_x64(expression):
    """Evaluate the common vcpkg platform expressions for dynamic desktop MSVC."""
    if not expression:
        return True
    enabled = {"windows", "x64", "native"}
    value = re.sub(r"[a-z0-9-]+", lambda m: "1" if m[0] in enabled else "0", expression.replace(" ", ""))
    while True:
        before = value
        value = re.sub(r"\(([01])\)", r"\1", value)
        value = re.sub(r"!([01])", lambda m: "1" if m[1] == "0" else "0", value)
        if before != value:
            continue
        value = re.sub(r"[01]&[01]", lambda m: "1" if m[0] == "1&1" else "0", value)
        if before == value:
            value = re.sub(r"[01]\|[01]", lambda m: "0" if m[0] == "0|0" else "1", value)
        if before == value:
            return value == "1"


def candidates(tree, skip):
    for path in sorted((tree / "ports").glob("*/vcpkg.json")):
        name = path.parent.name
        if name in skip or not re.fullmatch("[a-z0-9][a-z0-9-]*", name):
            continue
        manifest = json.loads(path.read_bytes())
        if not licences.licence_is_free(manifest.get("license")):
            continue
        # Conservative shortlist. The runner still resolves the complete feature and platform expressions.
        if not supports_x64(manifest.get("supports")):
            continue
        recipe = (path.parent / "portfile.cmake").read_text()
        if re.search(r'header.only', str(manifest.get("description", "")), re.I) or '/debug"' in recipe:
            continue
        if re.search(r"ONLY_RELEASE|ONLY_STATIC_LIBRARY|VCPKG_BUILD_TYPE\s+release", recipe, re.I):
            continue
        if not re.search(r"vcpkg_(?:cmake_install|install_cmake|install_make|install_meson|msbuild_install|build_msbuild)\(", recipe):
            continue
        yield len(manifest.get("dependencies", [])), name


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--exclude", nargs="*", default=[], help="ports already requested or under review")
    parser.add_argument("--jobs", type=int, default=20, help="jobs of each run; a run has two artifacts for each, and the publisher reads 100")
    args = parser.parse_args()
    published = next(dataset.CORPUS.source().tables("units.jsonl.gz"))
    skip = {json.loads(line)["port"] for line in published.splitlines()}
    skip.update(tomllib.loads((dataset.HERE / "ports.toml").read_text()))
    skip.update(args.exclude)
    ports = [name for _, name in sorted(candidates(dataset.vcpkg_tree(), skip))]
    print(f"{len(ports)} candidates", file=sys.stderr)
    jobs = [" ".join(ports[i:i+6]) for i in range(0, len(ports), 6)]
    for i in range(0, len(jobs), args.jobs):
        print(json.dumps(jobs[i:i+args.jobs]))


if __name__ == "__main__":
    main()
