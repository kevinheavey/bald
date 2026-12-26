#!/usr/bin/env python3
"""Compare inputs to a standalone, proof-only compile from the repository root.

  scripts/proof-inputs.py record "$(git rev-parse HEAD)" CliDriverReplay > /tmp/batch.json
  (cd verification && LEAN_PATH=$(mktemp -d) python3 ../scripts/compile-lean.py --deps CliDriverReplay)
  scripts/proof-inputs.py compare /tmp/batch.json CliDriverReplay

Record on the pinned checkout. Compare again after verification and on the
staged combination, using the same helper, Python and stable environment.
For separate worktrees use the same minimal environment (for example,
prefix each Python invocation with env -i PATH="$PATH", adding LEAN_PATH
only for the build, pointing to a fresh empty directory). Keep evidence outside Git.
Exit 0 for recorded or matching inputs, 1 for changes, 2 for unsupported
inputs or errors. This neither runs the batch nor attests to success.

Assumes trusted evidence, immutable installed Lean release and system tools,
ordinary declarative sources, and stable worktrees during each run. No
translations, native executables, caches, external packages or custom flags.
"""
import argparse
import ast
from graphlib import TopologicalSorter
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import shutil
import subprocess
import sys


MODULE = r"[A-Za-z][A-Za-z0-9_]*"
SCRIPTS = ("scripts/compile-lean.py", "scripts/check-lean-version.sh", "lean-toolchain")
OPTIONS = ["-DwarningAsError=true"]


def digest(data):
    return hashlib.sha256(data).hexdigest()


def encode(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":")).encode()


class Unsupported(Exception):
    pass


def require(condition, message):
    if not condition:
        raise Unsupported(message)


def output(*args, cwd=None):
    return subprocess.check_output(args, cwd=cwd, stderr=subprocess.DEVNULL)


def git(*args):
    return output("git", *args).decode().strip()


def staged():
    require(not git("rev-parse", "--show-prefix"), "run from the repository root")
    git("diff", "--quiet", "--no-ext-diff", "--ignore-submodules=none", "--")
    require(not git("ls-files", "--others", "--exclude-standard"), "untracked files")
    return git("write-tree")


def pinned(commit):
    require(isinstance(commit, str) and re.fullmatch("[0-9a-f]{40}", commit),
            "expected a full commit ID")
    require(git("cat-file", "-t", commit) == "commit", "expected a commit")
    return git("rev-parse", commit + "^{tree}")


def inputs(tree, roots):
    require(all(re.fullmatch(MODULE, name) for name in roots), "expected standalone module names")
    files = {}

    def read(path):
        file = Path(path)
        require(file.is_file() and not file.is_symlink() and not file.parent.is_symlink(),
                f"missing or indirect input: {path}")
        data = file.read_bytes()
        require(data == output("git", "cat-file", "blob", f"{tree}:{path}"),
                f"input differs from index: {path}")
        files[path] = digest(data)
        return data.decode()

    runner, _, pin = map(read, SCRIPTS)
    assignments = [node.value for node in ast.parse(runner).body if isinstance(node, ast.Assign)
                   and any(isinstance(t, ast.Name) and t.id == "OPTIONS" for t in node.targets)]
    require(len(assignments) == 1 and ast.literal_eval(assignments[0]) == OPTIONS,
            "unsupported compile-lean options")
    tools, library = runtime(pin.strip())
    graph = {}
    pending = list(roots)
    while pending:
        name = pending.pop()
        if name in graph:
            continue
        path = f"verification/{name}.lean"
        source = read(path)
        graph[name] = imports(source, path, library)
        pending.extend(graph[name])
    TopologicalSorter(graph).prepare()
    return {"files": files, "roots": roots, "flags": ["--deps", *OPTIONS],
            "helper": digest(Path(__file__).read_bytes()), **tools}


def runtime(pin):
    require(not any(os.getenv(key) for key in (
        "LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "BALD_LEAN_MODULES", "BALD_LEAN_OBJECTS",
        "LD_PRELOAD", "DYLD_INSERT_LIBRARIES", "PYTHONPATH", "PYTHONHOME",
    )), "unsupported search path, override or cache")
    require(re.fullmatch(r"leanprover/lean4:v\d+\.\d+\.\d+", pin), "unsupported toolchain")
    version = output("lean", "--version", cwd="verification")
    require(b"version " + pin.split(":v")[1].encode() + b"," in version, "wrong Lean version")
    prefix = Path(output("lean", "--print-prefix", cwd="verification").decode().strip())
    require(prefix.is_absolute() and prefix != Path.cwd(), "invalid Lean prefix")
    libraries = {}
    for lib in sorted((prefix / "lib/lean").glob("libleanshared*")):
        with lib.open("rb") as stream:
            libraries[lib.name] = hashlib.file_digest(stream, "sha256").hexdigest()
    # Hash the complete inherited environment together. Never serialize individual
    # keys, values, tool output or paths from the host into the evidence.
    return {
        "environment": digest(encode(dict(os.environ))),
        "platform": digest(encode([*platform.uname(), os.cpu_count()])),
        "python": digest(encode([sys.version, digest(Path(sys.executable).read_bytes())])),
        "lean": digest(version + (prefix / "bin/lean").read_bytes()),
        "lean_libraries": digest(encode(libraries)),
        "launcher": digest(Path(shutil.which("lean")).read_bytes()),
    }, (prefix / "src/lean").resolve()


def imports(source, path, library):
    # Restrict the syntax to compile-lean's grammar. Check its actual scan
    # against Lean's header parser too (comments, line breaks, escaped names).
    error = f"unsupported dependency in {path}"
    require(not re.search(r"\bAeneas\b|\belab(?:_rules)?\b|_elab\b|include_(?:str|bin)|\brun_(?:cmd|elab|meta)\b|"
                          r"#eval|\b(?:initialize|builtin_initialize|macro|macro_rules|unsafe|prelude)\b",
                          source), error)
    local = set()
    standard = {"Init"}
    for line in source.splitlines():
        if not re.search(r"\bimport\b", line):
            continue
        match = re.fullmatch(rf"[ \t]*import[ \t]+({MODULE}(?:\.{MODULE})*)[ \t]*", line)
        require(match, error)
        name = match[1]
        base = name.split(".")[0]
        if base in ("Init", "Lean", "Std"):
            require(not Path(f"verification/{base}.lean").exists(), error)
            standard.add(name)
        else:
            require("." not in name, error)
            local.add(name)

    require(set(re.findall(r"^\s*import\s+(\w+)", source, re.M)) - {"Init", "Lean", "Std"} == local,
            error)
    directory = Path("verification").resolve()
    deps = subprocess.check_output(
        ["lean", "--src-deps", Path(path).name], cwd=directory,
        env=dict(os.environ, LEAN_SRC_PATH=str(directory)), stderr=subprocess.DEVNULL)
    expected = {directory / f"{name}.lean" for name in local}
    expected.update(library / (name.replace(".", "/") + ".lean") for name in standard)
    require({Path(line).resolve() for line in deps.decode().splitlines()} == expected, error)
    return sorted(local)


def compare(record, current):
    require(isinstance(record, dict) and set(record) == {"commit", "tree", "inputs", "sha256"},
            "invalid evidence")
    checksum = record.pop("sha256")
    require(digest(encode(record)) == checksum and pinned(record["commit"]) == record["tree"],
            "invalid evidence or pin")
    previous = record["inputs"]
    require(isinstance(previous, dict) and previous.keys() == current.keys()
            and isinstance(previous["files"], dict), "invalid evidence fields")
    changed = sorted(key for key in current if key != "files" and current[key] != previous[key])
    for path in sorted(previous["files"].keys() | current["files"].keys()):
        require(path in SCRIPTS or re.fullmatch(rf"verification/{MODULE}\.lean", path),
                "invalid evidence path")
        if path in previous["files"]:
            blob = output("git", "cat-file", "blob", f"{record['tree']}:{path}")
            require(digest(blob) == previous["files"][path], "input inconsistent with pinned tree")
        if previous["files"].get(path) != current["files"].get(path):
            changed.append(path)
    print("Tested commit", record["commit"], "tree", record["tree"])
    if changed:
        print("Changed inputs:", *changed, sep="\n  ")
        return 1
    print("Standalone inputs match. Check passing results and remaining premises separately.")
    return 0


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("action", choices=["record", "compare"])
    parser.add_argument("commit_or_file")
    parser.add_argument("modules", nargs="+")
    args = parser.parse_args()
    tree = staged()
    if args.action == "record":
        require(pinned(args.commit_or_file) == tree and git("rev-parse", "HEAD") == args.commit_or_file,
                "checkout must match the pinned commit")
    current = inputs(tree, args.modules)
    require(tree == staged(), "candidate moved")
    if args.action == "record":
        record = {"commit": args.commit_or_file, "tree": tree, "inputs": current}
        record["sha256"] = digest(encode(record))
        print(json.dumps(record, indent=2, sort_keys=True))
        return 0
    print("Candidate tree", tree)
    return compare(json.loads(Path(args.commit_or_file).read_bytes()), current)


if __name__ == "__main__":
    try:
        sys.exit(main())
    except Unsupported as error:
        print("Cannot compare inputs:", error, file=sys.stderr)
        sys.exit(2)
    except (OSError, ValueError, SyntaxError, subprocess.SubprocessError, TypeError, RecursionError):
        print("Cannot read inputs. Check Git state, evidence and installed tools.", file=sys.stderr)
        sys.exit(2)
