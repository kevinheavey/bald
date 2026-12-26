#!/usr/bin/env python3
"""Compare inputs to a standalone, proof-only compile from the repository root.

  scripts/proof-inputs.py record "$(git rev-parse HEAD)" CliDriverReplay > /tmp/batch.json
  (cd verification && LEAN_PATH=$(mktemp -d) python3 ../scripts/compile-lean.py --deps CliDriverReplay)
  scripts/proof-inputs.py compare /tmp/batch.json CliDriverReplay
  scripts/proof-inputs.py compare-group --check /tmp/batch.json CliDriverReplay --check /tmp/source.json CliSource

Repeat --check FILE MODULE [MODULE ...] for independent records. The group
shares one staged scan and returns the highest individual status. Discard
all results if the snapshot changes. Use records from this helper version.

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
from concurrent.futures import ThreadPoolExecutor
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


def checked_bytes(path):
    file = Path(path)
    require(file.is_file() and not file.is_symlink() and not file.parent.is_symlink(),
            f"missing or indirect input: {path}")
    return file.read_bytes()


class Candidate:
    """Share validated reads for one tree, never a record's closure or verdict."""

    def __init__(self, tree, reader):
        self.reader = reader
        self.tree = tree
        self.blobs = {}
        self.shadows = set()
        self.files = {}
        self.modules = {}
        runner, _, pin = map(self.read, SCRIPTS)
        assignments = [node.value for node in ast.parse(runner).body if isinstance(node, ast.Assign)
                       and any(isinstance(t, ast.Name) and t.id == "OPTIONS" for t in node.targets)]
        require(len(assignments) == 1 and ast.literal_eval(assignments[0]) == OPTIONS,
                "unsupported compile-lean options")
        self.tools, self.library, self.prefix, self.installed = runtime(pin.strip())
        self.helper = digest(Path(__file__).read_bytes())

    def read_blob(self, tree, path):
        # Trees are full Git IDs and paths are fixed scripts or validated module names.
        self.reader.stdin.write(f"{tree}:{path}\n".encode())
        self.reader.stdin.flush()
        header = self.reader.stdout.readline().split()
        require(len(header) == 3 and header[1] == b"blob", f"missing blob: {path}")
        require(header[2].isdigit(), "invalid Git response")
        size = int(header[2])
        data = self.reader.stdout.read(size)
        require(len(data) == size and self.reader.stdout.read(1) == b"\n", "incomplete Git response")
        return data

    def blob(self, tree, path):
        if (tree, path) not in self.blobs:
            self.blobs[tree, path] = digest(self.read_blob(tree, path))
        return self.blobs[tree, path]

    def read(self, path):
        data = checked_bytes(path)
        require(data == self.read_blob(self.tree, path),
                f"input differs from index: {path}")
        self.files[path] = self.blobs[self.tree, path] = digest(data)
        return data.decode()

    def inputs(self, roots):
        require(roots and all(re.fullmatch(MODULE, name) for name in roots),
                "expected standalone module names")
        files = {path: self.files[path] for path in SCRIPTS}
        graph = {}
        fresh = {}
        pending = list(roots)
        while pending:
            name = pending.pop()
            if name in graph:
                continue
            path = f"verification/{name}.lean"
            if name in self.modules:
                graph[name] = self.modules[name]
            else:
                local, standard = imports(self.read(path), path, self.shadows)
                graph[name] = local
                fresh[name] = (path, local, standard)
            files[path] = self.files[path]
            pending.extend(graph[name])
        TopologicalSorter(graph).prepare()
        # The Lean parser checks are independent. Only cache a closure after
        # every check succeeds, even when the next group shares its imports.
        if fresh:
            with ThreadPoolExecutor(max_workers=min(4, os.cpu_count() or 1)) as pool:
                list(pool.map(lambda args: check_header(self.library, *args), fresh.values()))
            self.modules.update(graph)
        return {"files": files, "roots": roots, "flags": ["--deps", *OPTIONS],
                "helper": self.helper, **self.tools}

    def recheck(self):
        for shadow in self.shadows:
            require(not shadow.exists(), f"new local override: {shadow}")
        for path, checksum in self.files.items():
            require(digest(checked_bytes(path)) == checksum, f"input moved: {path}")
        require(digest(Path(__file__).read_bytes()) == self.helper, "helper moved")
        require(installed_files(self.prefix) == self.installed, "installed tools moved")
        require(self.tree == staged(), "candidate moved")


def installed_files(prefix):
    # Detect movement during a group without hashing large shared libraries twice.
    paths = [Path(sys.executable), Path(shutil.which("lean")), prefix / "bin/lean",
             *(prefix / "lib/lean").glob("libleanshared*")]
    snapshot = {}
    for path in paths:
        stat = path.stat()
        snapshot[path] = stat.st_dev, stat.st_ino, stat.st_size, stat.st_mtime_ns, stat.st_ctime_ns
    return snapshot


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
    installed = installed_files(prefix)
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
    }, (prefix / "src/lean").resolve(), prefix, installed


def imports(source, path, shadows):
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
            shadow = Path(f"verification/{base}.lean")
            require(not shadow.exists(), error)
            shadows.add(shadow)
            standard.add(name)
        else:
            require("." not in name, error)
            local.add(name)

    require(set(re.findall(r"^\s*import\s+(\w+)", source, re.M)) - {"Init", "Lean", "Std"} == local,
            error)
    return sorted(local), standard


def check_header(library, path, local, standard):
    directory = Path("verification").resolve()
    deps = subprocess.check_output(
        ["lean", "--src-deps", Path(path).name], cwd=directory,
        env=dict(os.environ, LEAN_SRC_PATH=str(directory)), stderr=subprocess.DEVNULL)
    expected = {directory / f"{name}.lean" for name in local}
    expected.update(library / (name.replace(".", "/") + ".lean") for name in standard)
    require({Path(line).resolve() for line in deps.decode().splitlines()} == expected,
            f"unsupported dependency in {path}")


def compare(record, current, blob):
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
            require(blob(record["tree"], path) == previous["files"][path], "input inconsistent with pinned tree")
        if previous["files"].get(path) != current["files"].get(path):
            changed.append(path)
    tested = f"Tested commit {record['commit']} tree {record['tree']}\n"
    if changed:
        return 1, tested + "Changed inputs:\n  " + "\n  ".join(changed)
    return 0, tested + "Standalone inputs match. Check passing results and remaining premises separately."


READ_ERRORS = (OSError, ValueError, SyntaxError, subprocess.SubprocessError, TypeError, RecursionError)
READ_MESSAGE = "Cannot read inputs. Check Git state, evidence and installed tools."


def compare_group(checks, reader):
    candidate = Candidate(staged(), reader)
    evidence = {}
    status = 0
    # Publish matches only after the entire snapshot has been checked again.
    report = [f"Candidate tree {candidate.tree}"]
    for index, (filename, *roots) in enumerate(checks, 1):
        report.append(f"Check {index}: {filename}")
        try:
            path = Path(filename)
            if path not in evidence:
                evidence[path] = path.read_bytes()
            record = json.loads(evidence[path])
            result, message = compare(record, candidate.inputs(roots), candidate.blob)
        except Unsupported as error:
            result, message = 2, f"Cannot compare inputs: {error}"
        except READ_ERRORS:
            result, message = 2, READ_MESSAGE
        report.append(message)
        status = max(status, result)
    for path, data in evidence.items():
        require(path.read_bytes() == data, "evidence moved")
    candidate.recheck()
    return status, "\n".join(report)


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    actions = parser.add_subparsers(dest="action", required=True)
    for action in ("record", "compare"):
        single = actions.add_parser(action)
        single.add_argument("commit_or_file")
        single.add_argument("modules", nargs="+")
    group = actions.add_parser("compare-group", allow_abbrev=False)
    group.add_argument("--check", action="append", nargs="+", required=True, metavar="FILE_OR_MODULE")
    args = parser.parse_args()
    with subprocess.Popen(["git", "cat-file", "--batch"], stdin=subprocess.PIPE,
                          stdout=subprocess.PIPE, stderr=subprocess.DEVNULL) as reader:
        status, report = run(args, reader)
    require(reader.returncode == 0, "Git batch read failed")
    print(report)
    return status


def run(args, reader):
    if args.action == "compare-group":
        return compare_group(args.check, reader)
    tree = staged()
    if args.action == "record":
        require(pinned(args.commit_or_file) == tree and git("rev-parse", "HEAD") == args.commit_or_file,
                "checkout must match the pinned commit")
    candidate = Candidate(tree, reader)
    current = candidate.inputs(args.modules)
    candidate.recheck()
    if args.action == "record":
        record = {"commit": args.commit_or_file, "tree": tree, "inputs": current}
        record["sha256"] = digest(encode(record))
        return 0, json.dumps(record, indent=2, sort_keys=True)
    status, message = compare(json.loads(Path(args.commit_or_file).read_bytes()), current, candidate.blob)
    return status, f"Candidate tree {tree}\n{message}"


if __name__ == "__main__":
    try:
        sys.exit(main())
    except Unsupported as error:
        print("Cannot compare inputs:", error, file=sys.stderr)
        sys.exit(2)
    except READ_ERRORS:
        print(READ_MESSAGE, file=sys.stderr)
        sys.exit(2)
