"""Run both sides of the isolated request protocol, including mixed processes."""
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

import application
import automatic_iterators
from native_release import compiler
import research
from verified import ROOT, WORKSPACE, package, tree_hash
import volatile_pool

APP = "bald-env"
GRAPH = {**automatic_iterators.GRAPH, APP: ["bald-par"]}
CLIENT = ROOT / "fixtures/reach/isolated.rs"
MAIN = b"\nfn main() { run() }\n"


def focused(reports):
    def read(name):
        return json.loads((reports / name).read_bytes())
    entries, expected = application.validate_units(read, GRAPH, "bald-wasm", [APP], "succeeded")
    return read, entries, expected, subprocess.check_output(["rustc", "-Vv"], text=True).strip()


def check(reports, caller):
    if (reports / "invocation.json").exists():
        manifest, read, entries, expected = application.survey(reports, GRAPH)
        rustc = manifest["tools"]["rustc"]
    else:
        # The integration test calls reach::run in-process. It has no CLI
        # manifest and must cover precisely the focused closure.
        read, entries, expected, rustc = focused(reports)
    report = read("report.json")
    lib = report["libraries"][APP]
    if (report["libraries"]["crossbeam_utils"].get("layout_validated") is not True
            or lib["decision"] != "application subset" or len(lib["candidates"]) != 1
            or lib["candidates"][0]["reason"] != "unused process environment mutation"):
        raise ValueError("incomplete environment application capture")
    helper = read("command-probe.json")
    label = helper["label"]
    folder = package(label, "rt_command")
    if helper["status"] != {"stage": "passed MIR"}:
        raise ValueError("missing command probe")
    driver = package(caller, "wire_client")
    source = CLIENT.read_bytes()
    provider = package(entries[APP]["label"], "bald_env")
    translated = source.replace(b"std::process::Command", b"::rt_command::Command")
    # The caller inherits the provider's forwarding traits. No other
    # generated code or edits to the wire protocol belong in this test.
    exports = (rb"\n#\[doc\(hidden\)\]\npub mod __bald_dispatch \{\n"
               rb"(?:pub use ::bald_env::__bald_dispatch::\{[A-Za-z_, ]+\};\n)+\}\n")
    if (source.count(b"std::process::Command") != 1
            or not re.fullmatch(re.escape(translated) + exports, (driver / "src/lib.rs").read_bytes())
            or (driver / "dispatch.json").read_bytes() != (provider / "dispatch.json").read_bytes()
            or entries[APP]["label"] not in (driver / "BUILD.bazel").read_text()):
        raise ValueError("changed wire client")
    provider_edit, driver_edit = (json.loads((d / "command-dependency.json").read_bytes())
                                  for d in (provider, driver))
    for edit in (provider_edit, driver_edit):
        if edit["library"] != label or edit["classification"] != "foreign":
            raise ValueError("separate command implementations")
        for path, field in [("host.rs", "host_sha256"), ("src/lib.rt", "source_sha256")]:
            data = (folder / path).read_bytes()
            if (sha256(data).hexdigest() != edit[field]
                    or data != (ROOT / "src/command" / Path(path).name).read_bytes()):
                raise ValueError("command inputs changed")
    param, = provider_edit["parameters"]
    actual = [s["callee"] for s in driver_edit["sites"] if "callee" in s]
    if (actual != [param] or param["unit"] != "bald_env" or not param["function"].endswith("::send")
            or param["index"] != 1):
        raise ValueError("unexpected mutable command borrow")
    _, volatile, _ = volatile_pool.check_dependencies(read, entries, rustc)
    return expected, volatile, label, source


def exercise(directory, parent, child):
    # The same bad inherited settings in both directions catch missing
    # overwrites. Absence, an empty value and invalid UTF-8 are distinct.
    result = os.fsencode(directory) + b"/out-\xff"
    settings = {"BALD_INTERNAL_LINK_" + k: "stale" for k in ("REQUEST", "PROGRAM", "RESULT")}
    for mode in ["elf", "macho", "coff", "wasm"]:
        for program in [None, b"", b"named-\xfe"]:
            args = [parent, child, result, mode]
            if program is None:
                kind, message = b"ok", b""
            else:
                args.append(program)
                kind, message = b"link", b"a\x00\xff"
            status = subprocess.run(args, cwd=directory, capture_output=True, timeout=30,
                                    env={**os.environ, **settings})
            if status.returncode or status.stdout or status.stderr:
                raise RuntimeError(f"request failed for {mode} {program!r}: {status!r}")
            expected = b"bald-link-result\x00" + kind + b"\x00" + len(message).to_bytes(8, "little") + message
            with open(result, "rb") as f:
                if f.read() != expected:
                    raise ValueError("incorrect binary result record")
            os.unlink(result)


def run(reports, caller):
    evidence = check(reports, caller)
    expected, volatile, label, source = evidence
    with (tempfile.TemporaryDirectory(dir=WORKSPACE, prefix="wire_") as temp,
          tempfile.TemporaryDirectory() as work):
        stage = Path(temp)
        root = Path(work)
        rust = root / "rust"
        ref = root / "reference.rs"
        ref.write_bytes(source + MAIN)
        args = compiler([APP], ["bald_env"], expected=expected)
        subprocess.run([*args, ref, "-o", rust], check=True)
        research.bazel(label)
        check_queue = research.bazel(volatile, check=False)
        if not check_queue.returncode:
            raise RuntimeError("review successful volatile proof")
        volatile_pool.check_proof(volatile, check_queue.stderr)
        rattle = research.trial(stage, "request", b"fn main() { wire_client::run(); }", [caller],
                                check_queue.stderr, tree_hash(package(volatile, "rt_volatile")),
                                checked=volatile, foreign=True)
        for _ in range(2):
            for parent in (rust, rattle):
                for child in (rust, rattle):
                    exercise(root, parent, child)
        if evidence != check(reports, caller):
            raise ValueError("wire inputs changed during execution")
    print(json.dumps({"client": caller, "formats": 4, "programs": 3, "process_pairs": 4, "repeats": 2,
                      "records": 96, "source_sha256": sha256(source).hexdigest(), "verdict": False}), flush=True)


if __name__ == "__main__":
    run(Path(sys.argv[1]).resolve(strict=True), sys.argv[2])
