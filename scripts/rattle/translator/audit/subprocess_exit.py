"""Check early exit in the translated Linux subprocess library."""
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

import cleanup_bindings
import execution_graph
import exit_calls
import exit_pages
import native_release
import output_cleanup
from processes import subreaper
import release_client
from verified import ROOT, package

NAME = "bald-subprocess"
GRAPH = {**output_cleanup.GRAPH,
         NAME: ["bald-output-stage", "bald-process-lifetime", "libc", "nix", "rustix"]}
CLIENT = ROOT / "fixtures/reach/exit_client.rs"
PROGRAM = "subprocess_check"
RULE = "raw descriptor transfer"
ADAPTER = ROOT / "src/raw_fd/adapter.rs"


def transfers(original, edit):
    sites = edit["sites"]
    if (len(sites) != 2 or len(edit["wrapped_implementations"]) != 2
            or not edit["original_implementation"].startswith("std:")
            or any(not name.startswith("bald_subprocess:") for name in edit["wrapped_implementations"])
            or edit["unread_location_files"] != ["windows.rs"]):
        raise ValueError("changed descriptor conversions or file selection")
    if any(len({s[key] for s in sites}) != count for key, count in
           [("method", 1), ("target", 1), ("source", 2)]):
        raise ValueError("expected one conversion, one callee and two constants")
    projected = edit["projected_constants"]
    if (set(projected) != {s["source"] for s in sites} or len(set(projected.values())) != 2
            or any(not name.startswith("libc:") or name in projected for name in projected.values())):
        raise ValueError("expected two different identities in the rebuilt declaration provider")
    for site, symbol, number in zip(sites, ("STDOUT_FILENO", "STDERR_FILENO"), (1, 2)):
        path = "libc::new::common::posix::unistd::" + symbol
        if site["constant"] != {"path": path, "value": number}:
            raise ValueError("changed descriptor constant path or number")
    result = original
    for site, arg in reversed(list(zip(sites, ("libc::STDOUT_FILENO", "libc::STDERR_FILENO")))):
        value = arg.encode()
        full = b"close(" + value + b")"
        if original.count(full) != 1:
            raise ValueError("unexpected fallback call")
        start = original.index(full) + len(b"close(")
        if (site["file"] != "lib.rs" or site["argument"] != arg or site["start"] != start
                or site["end"] != start + len(value) or not site["method"].startswith("std:")
                or not site["target"].startswith("nix:") or not site["source"].startswith("libc:")):
            raise ValueError("changed descriptor operand or method")
        result = result.replace(full, b"close(crate::__BaldRawFd(" + value + b"))")
    return result + b"\n" + ADAPTER.read_bytes()


def sources(directory, folder, changes):
    rules = {edit["rule"]: edit for edit in changes}
    if len(changes) != 4 or rules.keys() != {
            RULE, "packed integer records", "resolved method forwarding", "application binding re-export"}:
        raise ValueError("review subprocess source changes")
    forward = rules["resolved method forwarding"]
    if (forward["files"] or forward["native"] or forward["deferred"] or forward["materialized_text_invocations"]
            or forward["unread_location_files"] != ["windows.rs"] or rules["packed integer records"]["sites"]):
        raise ValueError("unexpected edits outside descriptor calls")
    for root in (directory, folder):
        if {p.name for p in root.iterdir()} != {"lib.rs", "release.rs", "windows.rs"}:
            raise ValueError("changed subprocess modules")
    for key in ("windows.rs", "release.rs"):
        if (directory / key).read_bytes() != (folder / key).read_bytes():
            raise ValueError(f"unexpected edits to {key}")
    expected = transfers((directory / "lib.rs").read_bytes(), rules[RULE])
    actual = (folder / "lib.rs").read_bytes()
    if not actual.startswith(expected) or not re.fullmatch(
            rb"\n#\[doc\(hidden\)\]\npub mod __bald_dispatch \{\n"
            rb"(?:pub use ::bald_output_stage::__bald_dispatch::\{[A-Za-z0-9_, ]+\};\n)+\}\n",
            actual[len(expected):]):
        raise ValueError("expected just the two constructors, adapter and inherited method exports")


def checked(run):
    result = execution_graph.checked(run, GRAPH, output_cleanup.HELPERS)
    status, read, entries, units, abi, relays, labels, _, archive = result
    cleanup_bindings.signatures(abi)
    exit_pages.signatures(abi)
    directory = Path(units["bald_subprocess"]["source"]).parent
    folder = package(labels[NAME], "bald_subprocess")
    sources(directory, folder / "src", entries[NAME]["transformations"])
    original = (directory.parent / "tests/fork.rs").read_bytes()
    return read, (status, labels, units, relays, archive, original, CLIENT.read_bytes(), exit_pages.HEADERS.read_bytes())


def observe(binary):
    first = exit_calls.cases(binary), exit_pages.observe(binary)
    if (exit_calls.cases(binary), exit_pages.observe(binary)) != first:
        raise ValueError("subprocess behavior changed on repetition")
    return first


def compare(run):
    read, inputs = checked(run)
    status, labels, units, relays, archive, original, source, headers = inputs
    with tempfile.TemporaryDirectory() as tmp, subreaper():
        suite, artifacts = native_release.exact_reference(Path(tmp), PROGRAM, original, units)
        release_client.cargo_configuration(read, units, suite.parent, artifacts)
        control = subprocess.run([suite], check=True, capture_output=True, cwd=tmp, timeout=30)
        if control.stdout != b"fork: 7 checks passed\n" or control.stderr != b"bald: link process killed by signal 9\n":
            raise ValueError("unexpected results from the original Rust fork test")
    with tempfile.TemporaryDirectory() as tmp:
        rust, artifacts = native_release.exact_reference(Path(tmp), PROGRAM, source, units)
        release_client.cargo_configuration(read, units, rust.parent, artifacts)
        expected, rust_pages = observe(rust)
    deps = [labels[NAME], labels["bald-process-lifetime"], labels["nix"]]
    actual, pages = release_client.translated_dependencies(deps, source, PROGRAM, observe)
    if actual != expected or checked(run)[1] != inputs:
        raise ValueError("different exit behavior or changed release inputs")
    print(json.dumps(dict(capture=run.name, capture_status=status, library=labels[NAME], dependencies=len(units)-1,
                          checked_replays=relays, queue_archive=archive, client_sha256=sha256(source).hexdigest(),
                          fork_test_sha256=sha256(original).hexdigest(), headers_sha256=sha256(headers).hexdigest(),
                          execution="UNPROVED", cases=actual, repetitions=2,
                          released_ranges=dict(rust=rust_pages, rattle=pages)), sort_keys=True))


if __name__ == "__main__":
    compare(Path(sys.argv[1]).resolve(strict=True))
