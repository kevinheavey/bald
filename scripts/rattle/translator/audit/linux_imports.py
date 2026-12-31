"""Collect direct Rust imports independently of which packages Rattle can translate."""
from collections import Counter
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

import application
import linux_capture
import linux_std
from measure import digest
from verified import ROOT, TARGET, WORKSPACE, completed, tree_hash

REPO = ROOT.parents[2]
PROVIDER = "libc"
ADAPTER = ROOT / "compiler/resolve.rs"


def configuration(run):
    invocation, read = completed(run, ["reach", "bald", "--release"])
    tools = invocation["tools"]
    if (tools["rustc"] != subprocess.check_output(["rustc", "-Vv"], cwd=REPO, text=True).strip()
            or tools["cargo"] != subprocess.check_output(["cargo", "-V"], cwd=REPO, text=True).strip()):
        raise ValueError("build the release survey with the current toolchain")
    for source in ADAPTER.parent.glob("*.rs"):
        if source.stem == "reach":  # Separate compiler entry point.
            continue
        name = "adapter" if source == ADAPTER else source.stem
        if tools[f"{name}_sha256"] != digest(source):
            raise ValueError(f"compiler source changed since survey: {source.name}")
    report = read("report.json")
    if report["flags"] != ["--release", "--bin", "bald"]:
        raise ValueError("expected the release configuration")
    cargo = read("cargo-units.json")
    expected = report["expected_units"]
    units = application.target_units(cargo, expected)
    direct = linux_std.inventory(run, WORKSPACE / "build/rattle")["direct"]
    consumers = {}
    for name in direct["workspace_dependencies"]:
        key = name.replace("-", "_")
        unit = units[key]
        edge, = [e for e in unit["dependencies"] if cargo["units"][e["index"]] is units[PROVIDER]]
        consumers[key] = [unit["target"]["src_path"], edge["extern_crate_name"]]
    for unit in expected.values():
        if tree_hash(Path(unit["source"]).parent) != unit["original_sha256"]:
            raise ValueError(f"changed source directory: {unit['source']}")
    return direct, consumers, expected, report["source_date_epoch"]


def check_artifacts(folder, expected):
    """Match the target artifacts, including those behind unsupported Rattle dependencies."""
    seen = {}
    base = folder / "target" / TARGET / "release"
    with (folder / "artifacts").open() as log:
        for line in log:
            entry = json.loads(line)
            if entry["reason"] != "compiler-artifact":
                continue
            files = [Path(p) for p in entry["filenames"] if Path(p).is_relative_to(base)]
            if not files or entry["target"]["kind"] == ["custom-build"]:
                continue
            target = entry["target"]
            key = target["name"].replace("-", "_")
            unit = expected[key]
            profile = entry["profile"]
            if (key in seen or entry["fresh"] or target["kind"] != unit["kind"] or profile["test"]
                    or entry["features"] != unit["features"] or entry["package_id"] != unit["package_id"]
                    or target["src_path"] != unit["source"]
                    or any(profile[n] != unit["profile"][n] for n in
                           ("debug_assertions", "overflow_checks", "opt_level", "debuginfo"))):
                raise ValueError(f"changed check build for {key}")
            metadata, = [p for p in files if p.suffix == ".rmeta"]
            seen[key] = metadata.resolve(strict=True)
    if seen.keys() != expected.keys():
        raise ValueError("missing original check artifacts")
    return seen[PROVIDER]


def add_integer(known, fields):
    """Keep the actual Rust import, including its module and signedness."""
    _, module, name, ty, value = fields
    if not name or not re.fullmatch(r"[iu](8|16|32|64|size)", ty):
        raise ValueError("unrecognized integer constant")
    bits = 64 if ty[1:] == "size" else int(ty[1:])
    lower = -(1 << (bits - 1)) if ty[0] == "i" else 0
    number = int(value)
    key = f"{module}::{name}" if module else name
    if str(number) != value or not lower <= number < lower + (1 << bits) or key in known:
        raise ValueError(f"invalid or repeated integer constant {key}")
    # Keep the literal decimal text. Some readers round large integers.
    known[key] = {"type": ty, "value": value}


def parse(raw):
    """Only function records give a link name. Preserve refusals without guessing one."""
    rows = raw.decode().splitlines()
    if not rows or rows[-1] != "complete\tlibc":
        raise ValueError("incomplete Rust resolver result")
    constants = {}
    if rows == ["unloaded\tlibc", "complete\tlibc"]:
        return {"unloaded": True, "symbols": [], "unsupported": [], "kinds": {}, "constants": constants}
    names, unsupported, kinds = set(), set(), Counter()
    for row in rows[:-1]:
        fields = row.split("\t")
        tag = fields[0]
        kinds[tag] += 1
        if tag in {"function", "variadic", "linked"}:
            if len(fields) != (5 if tag == "function" else 6):
                raise ValueError(f"malformed {tag} record")
            symbol = fields[-1] if tag == "linked" else fields[2]
            if not re.fullmatch("[a-zA-Z_][a-zA-Z_0-9]*", symbol):
                raise ValueError(f"unexpected link name {symbol}")
            names.add(symbol)
        elif tag == "unsupported" and len(fields) == 2 and fields[1]:
            unsupported.add(fields[1])
        elif tag == "constant":
            add_integer(constants, fields)
        elif tag not in {"alias", "core-alias", "record", "record-trait", "wrapper", "sentinel", "expose"}:
            raise ValueError(f"unreviewed platform record {tag}")
    return {"unloaded": False, "symbols": sorted(names), "unsupported": sorted(unsupported),
            "kinds": dict(kinds), "constants": constants}


def inventory(folder, direct, expected):
    provider = check_artifacts(folder, expected)
    consumers = {}
    records = folder / "records"
    if {p.name for p in records.iterdir()} != {k.replace("-", "_") for k in direct["workspace_dependencies"]}:
        raise ValueError("missing or duplicate compiler inspections")
    for key in direct["workspace_dependencies"]:
        path = records / key.replace("-", "_")
        if not provider.samefile((path / "extern").read_text()):
            raise ValueError(f"different libc artifact for {key}")
        raw = (path / "records").read_bytes()
        entry = parse(raw)
        if entry["unloaded"] and (path / "withheld").read_bytes() != raw:
            raise ValueError(f"missing check with metadata withheld for {key}")
        projected = direct["workspace_consumers"].get(key)
        if (projected is not None and not set(entry["symbols"]) <= set(projected)
                or key in direct["workspace_inactive_dependencies"] and not entry["unloaded"]):
            raise ValueError(f"binding record disagrees with original imports for {key}")
        consumers[key] = dict(entry, records_sha256=sha256(raw).hexdigest())
    names = sorted({n for record in consumers.values() for n in record["symbols"]})
    return dict(workspace=consumers, symbols=names, exact_names=sorted(set(names) &
                linux_std.public_functions((WORKSPACE / "library/std/src/os/linux.rt").read_text())),
                without_binding_record=direct["workspace_dependencies_without_record"],
                scope=("Direct Rust demand in the original non-test target units. Excludes calls through other "
                       "libraries. A use may be compiled out. Unsupported records have no inferred link name."))


def build(folder, consumers, epoch):
    sysroot = Path(subprocess.check_output(["rustc", "--print", "sysroot"], cwd=REPO, text=True).strip())
    lib = sysroot / "lib"
    subprocess.run(["rustc", "--edition=2024", ADAPTER, "-L", lib, "-C",
                    f"link-arg=-Wl,-rpath,{lib}", "-o", folder / "resolve"], check=True, cwd=REPO,
                   env=dict(os.environ, RUSTC_BOOTSTRAP="1"))
    wrapper = linux_capture.setup(folder, TARGET, consumers, sysroot)
    args = ["cargo", "check", "--offline", "--locked", "--quiet", "-j", "2", "--target", TARGET, "-p", "bald",
            "--target-dir", folder / "target", "--message-format=json-render-diagnostics", "--release", "--bin", "bald"]
    with (folder / "artifacts").open("xb") as log:
        subprocess.run(args, cwd=REPO, env=dict(os.environ, CARGO_INCREMENTAL="0", SOURCE_DATE_EPOCH=epoch,
                       RUSTC_WORKSPACE_WRAPPER=str(wrapper)), check=True, stdout=log)


def main(run):
    inputs = configuration(run)
    direct, consumers, expected, epoch = inputs
    with tempfile.TemporaryDirectory() as name:
        folder = Path(name).resolve(strict=True)
        build(folder, consumers, epoch)
        report = inventory(folder, direct, expected)
    if configuration(run) != inputs:
        raise ValueError("changed survey or compiler inputs")
    print(json.dumps(dict(run=run.name, target_units=len(expected), **report), sort_keys=True, indent=2))


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve(strict=True))
