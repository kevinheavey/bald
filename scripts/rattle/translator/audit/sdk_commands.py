"""Check the actual SDK tool search and original process arguments on Linux."""
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

import application
import diagnostic_clients
import isolated
from native_release import compiler
import research
from verified import ROOT, WORKSPACE, package, tree_hash
import volatile_pool

SDK = "bald-pe-msvc-dirs"
UNIT = "bald_pe_msvc_dirs"
CLIENT = ROOT / "fixtures/reach/sdk_commands.rs"
SOURCE = ROOT.parents[2] / "crates" / SDK / "src"
PARAMETER = {"function": "::output", "index": 0, "result": "output", "unit": UNIT}
ARG = b"tool-\xff-argument"
ENV = "ProgramFiles(x86)"


def verify_source(path, original, provider, command):
    """Allow only the three process paths and the inherited forwarding module."""
    expected = original.replace(b"std::process::", b"::rt_command::")
    dependency = provider.name
    exports = (rb"\n#\[doc\(hidden\)\]\npub mod __bald_dispatch \{\n"
               rb"(?:pub use ::" + re.escape(dependency.encode()) + rb"::__bald_dispatch::\{[A-Za-z_, ]+\};\n)+\}\n")
    if (not re.fullmatch(re.escape(expected) + exports, (path / "src/lib.rs").read_bytes())
            or (path / "dispatch.json").read_bytes() != (provider / "dispatch.json").read_bytes()):
        raise ValueError("changed SDK source or inherited dispatch")
    edit = json.loads((path / "command-dependency.json").read_bytes())
    if (edit["library"] != command or edit["classification"] != "foreign" or edit["fixed_width"] is not True
            or edit["separate"] or edit["parameters"] != ([PARAMETER] if path.name == UNIT else [])):
        raise ValueError("unexpected SDK command dependency")
    return edit["sites"]


def inputs(reports, sdk, caller, reference):
    if (reports / "invocation.json").exists():
        manifest, read, entries, expected = application.survey(reports, {**isolated.GRAPH, SDK: [isolated.APP]})
        rustc = manifest["tools"]["rustc"]
        if reference is not None or entries[SDK]["label"] != sdk:
            raise ValueError("SDK label must come from the release survey")
        unit = expected[UNIT]
    else:
        # In the in-process environment test the SDK is a separate
        # client of a focused library closure.
        read, entries, expected, rustc = isolated.focused(reports)
        if reference is None:
            raise ValueError("missing focused SDK reference")
        unit = json.loads(reference.read_bytes())
    command = diagnostic_clients.command(read, entries)
    _, queue, _ = volatile_pool.check_dependencies(read, entries, rustc)
    env = package(entries[isolated.APP]["label"], "bald_env")
    lib = package(sdk, UNIT)
    driver = package(caller, "sdk_client")
    application.check_deps(lib, [entries[isolated.APP]["label"], command])
    application.check_deps(driver, [sdk, command])
    if (unit["features"] or unit["original_sha256"] != tree_hash(SOURCE)
            or set(p.relative_to(SOURCE) for p in SOURCE.rglob("*") if p.is_file()) != {Path("lib.rs")}):
        raise ValueError("unexpected SDK reference")
    original = (SOURCE / "lib.rs").read_bytes()
    library = verify_source(lib, original, env, command)
    if SDK in entries and json.loads((lib / "command-dependency.json").read_bytes()) not in entries[SDK]["transformations"]:
        raise ValueError("SDK call evidence differs from the release survey")
    if (original.count(b"std::process::") != 3
            or [s["method"] for s in library if "method" in s] != ["output", "get_program", "new", "args", "get_args", "output"]
            or [s["arguments"] for s in library if s.get("method") == "output"] != ["return"] * 2):
        raise ValueError("changed SDK retry or argument forwarding")
    source = CLIENT.read_bytes()
    sites = verify_source(driver, source, lib, command)
    transfers = [(s["callee"], s["received"], s["reborrow"]) for s in sites if "callee" in s]
    if transfers != [(PARAMETER, "err", False), (PARAMETER, "unwrap", False)]:
        raise ValueError("unexpected SDK command borrow or output extraction")
    return {**expected, UNIT: unit}, queue, command, source


def tool(path, name, exit_code):
    """The stand-in checks the OS bytes it was actually given."""
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(b"#!/bin/sh\n"
                     b"[ \"$#\" -eq 3 ] && [ -z \"$1\" ] && [ \"$2\" = '" + ARG + b"' ] && "
                     b"[ \"$3\" = last ] || exit 97\n"
                     + f"printf '{name}'\nprintf 'diagnostic' >&2\nexit {exit_code}\n".encode())
    path.chmod(0o700)


def install(root):
    # Numeric order differs from lexical order. Ignore nonnumeric and
    # overlong components. Only the highest accepted directory is tried.
    prefix = root / os.fsdecode(b"installation \xfe")
    kits = prefix / "Windows Kits/10/bin"
    tool(root / "direct", "local", 0)
    tool(root / "denied", "local", 0)
    (root / "denied").chmod(0o600)
    for version in ["10.0.9.0", "10.0.10.0", "10.0.11.0.1", "latest"]:
        tool(kits / version / "x64/mt.exe", version, 7)
    tool(kits / "10.0.9.0/x64/older", "old", 0)
    for name in ("direct", "denied"):
        tool(kits / "10.0.10.0/x64" / name, "unexpected", 0)
    return prefix


CASES = (
    ("./direct", True, b"result true local diagnostic\n"),
    ("./mt.exe", True, b"result false 10.0.10.0 diagnostic\n"),
    ("./older", True, b"error NotFound Some(2)\n"),
    ("./denied", True, b"error PermissionDenied Some(13)\n"),
    ("/dev/null/bad", True, b"error NotADirectory Some(20)\n"),
    ("./mt.exe", False, b"error NotFound None\n"),
)


def exercise(root, prefix, image):
    for name, enabled, wanted in CASES:
        env = {"LC_ALL": "C", "PATH": "/bin:/usr/bin"}
        if enabled:
            env[ENV] = os.fspath(prefix)
        args = [image, name, ARG]
        if wanted.startswith(b"error "):
            args.append("failure")
        result = subprocess.run(args, cwd=root, env=env, capture_output=True, timeout=30)
        if result.returncode or result.stdout != wanted or result.stderr:
            raise RuntimeError(f"{image} {name} {enabled} expected {wanted!r}, got {result}")


def run(reports, sdk, caller, reference):
    evidence = inputs(reports, sdk, caller, reference)
    expected, queue, command, source = evidence
    with (tempfile.TemporaryDirectory(dir=WORKSPACE, prefix="sdk_") as temp,
          tempfile.TemporaryDirectory() as work):
        root = Path(work)
        prefix = install(root)
        baseline = root / "reference.rs"
        baseline.write_bytes(source + isolated.MAIN)
        rust = root / "rust"
        args = compiler([SDK], [UNIT], expected=expected)
        subprocess.run([*args, baseline, "-o", rust], check=True)
        exercise(root, prefix, rust)
        research.bazel(command)
        check = research.bazel(queue, check=False)
        if not check.returncode:
            raise RuntimeError("review successful volatile proof")
        volatile_pool.check_proof(queue, check.stderr)
        image = research.trial(Path(temp), "sdk", b"fn main() { sdk_client::run(); }", [caller],
                               check.stderr, tree_hash(package(queue, "rt_volatile")), checked=queue, foreign=True)
        for binary in [image, image, rust]:
            exercise(root, prefix, binary)
    if inputs(reports, sdk, caller, reference) != evidence:
        raise ValueError("SDK inputs changed during comparison")
    print(json.dumps({"sdk": sdk, "caller": caller, "source_sha256": sha256(source).hexdigest(),
                      "cases": len(CASES), "repetitions": 2, "execution": "UNPROVED"}), flush=True)


if __name__ == "__main__":
    reports = Path(sys.argv[1]).resolve(strict=True)
    if len(sys.argv) == 3:
        label = json.loads((reports / "plan.json").read_bytes())["packages"][SDK]["label"]
        run(reports, label, sys.argv[2], None)
    else:
        run(reports, sys.argv[2], sys.argv[3], Path(sys.argv[4]))
