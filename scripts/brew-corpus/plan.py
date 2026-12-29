#!/usr/bin/env python3
"""Choose formulae whose links may be published, and split them into jobs. Reads text only and starts nothing.

  plan.py snapshot OUT                              # the formulae as Homebrew describes them now
  plan.py batches CORE ANALYTICS SNAPSHOT --count N  # one JSON list for the workflow's input `formulae`"""

import argparse
import json
from pathlib import Path
import re
import sys
import urllib.request

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parent/"vcpkg-corpus")]
from licences import licence_is_free

API = "https://formulae.brew.sh/api/formula.json"
FIELDS = ("name", "license", "homepage", "revision", "ruby_source_path", "tap_git_head", "deprecated", "disabled", "dependencies", "build_dependencies", "requirements")
# Their programs hold code of many packages, whose licences the formula does not name.
OTHER_LANGUAGES = re.compile(r"(rust|go|ghc|cabal-install|haskell-stack|node|deno|bun|zig|ocaml|opam|dune|dotnet|openjdk|gradle|maven|swift|ldc|dmd|crystal|nim|erlang|elixir|"
                             r"python|cython|perl|ruby|gcc|llvm|lld|bazel)(@.*)?$")


def snapshot(out):
    with urllib.request.urlopen(API, timeout=300) as answer:
        found = json.loads(answer.read())
    rows = [{**{key: row[key] for key in FIELDS}, "version": row["versions"]["stable"], "source": row["urls"].get("stable"),
             "bottles": sorted(((row["bottle"].get("stable") or {}).get("files") or {}))} for row in found]
    if len(rows) < 5000:
        sys.exit("that is not the list of all formulae")
    out.write_text(json.dumps(rows))


def fits(row, core):
    """Why a formula is not a candidate, or None."""
    if row["deprecated"] or row["disabled"] or not licence_is_free(row["license"]):
        return "licence or deprecated"
    source = row["source"] or {}
    if not source.get("checksum") or source.get("using"):
        return "no source archive with a checksum"
    if not any(name.startswith("arm64_tahoe") for name in row["bottles"]):
        return "nothing compiled for this macOS"
    if row["requirements"]:
        return "requirements"
    # Python and Perl as tools of a build are harmless, and so is what only the build of a C library runs.
    if any(OTHER_LANGUAGES.match(name) and not re.match("python|perl|cython|ruby", name) for name in row["build_dependencies"]+row["dependencies"]):
        return "another language"
    path = core/row["ruby_source_path"]
    if not path.is_file() or path.is_symlink():
        return "no recipe"
    recipe = path.read_text(errors="replace")
    build = re.split(r"^  test do", recipe, flags=re.M)[0]
    if re.search(r"^\s*resource\b", build, re.M):
        return "takes in other sources"
    if not re.search(r"cmake|configure|meson|\bmake\b", build):
        return "no C or C++ build"
    return None


def batches(core, analytics, rows, count, per_job, skip):
    installs = {name: sum(int(row["count"].replace(",", "")) for row in found) for name, found in json.loads(analytics.read_bytes())["formulae"].items()}
    names = [row["name"] for row in sorted(rows, key=lambda row: -installs.get(row["name"], 0)) if row["name"] not in skip and not fits(row, core)]
    print(f"{len(names)} candidates", file=sys.stderr)
    names = names[:count]
    jobs = -(-len(names)//per_job)
    # Each job gets popular and less popular ones, so that they take about as long.
    return [" ".join(names[i::jobs]) for i in range(jobs)]


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    commands = parser.add_subparsers(dest="command", required=True)
    one = commands.add_parser("snapshot")
    one.add_argument("out", type=Path)
    one = commands.add_parser("batches")
    one.add_argument("core", type=Path, help="a checkout of homebrew-core, read as text")
    one.add_argument("analytics", type=Path, help="https://formulae.brew.sh/api/analytics/install/homebrew-core/90d.json")
    one.add_argument("snapshot", type=Path)
    one.add_argument("--count", type=int, default=150)
    one.add_argument("--per-job", type=int, default=10)
    one.add_argument("--skip", nargs="*", default=[])
    args = parser.parse_args()
    if args.command == "snapshot":
        snapshot(args.out)
    else:
        print(json.dumps(batches(args.core, args.analytics, json.loads(args.snapshot.read_bytes()), args.count, args.per_job, set(args.skip))))


if __name__ == "__main__":
    main()
