"""Compile a probe against the same Cargo artifacts as the ELF history driver."""
import json
import os
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent


def cargo_artifacts():
    # The proof driver already built this exact target in the current run.
    # Standalone probes still ask Cargo for a fresh build.
    if manifest := os.environ.get("BALD_ELF_ARTIFACTS"):
        events = Path(manifest).read_text()
    else:
        events = subprocess.run(
            ["cargo", "build", "--locked", "-p", "bald-elf", "--no-default-features",
             "--message-format=json-render-diagnostics"],
            cwd=HERE.parent, check=True, stdout=subprocess.PIPE, text=True,
        ).stdout
    return [e for e in map(json.loads, events.splitlines()) if e["reason"] == "compiler-artifact"]


def artifacts(names, *, consumer=None, events=None):
    candidates, deps, metadata = {}, set(), []
    for event in cargo_artifacts() if events is None else events:
        name = event["target"]["name"]
        for filename in event["filenames"]:
            deps.add(Path(filename).parent)
            if name == consumer and filename.endswith(".rmeta"):
                metadata.append(Path(filename))
            if filename.endswith(".rlib") and name in names:
                candidates.setdefault(name, []).append(filename)
    libs = {}
    for name, paths in candidates.items():
        if len(paths) > 1 and len(metadata) == 1:
            # Cargo may also build a host copy for build scripts. Require
            # exactly one crate suffix referenced by the target consumer.
            data = metadata[0].read_bytes()
            paths = [p for p in paths if ("-" + Path(p).stem.rsplit("-", 1)[1]).encode() in data]
        if len(paths) != 1:
            raise ValueError(f"ambiguous library {name}")
        libs[name] = paths[0]
    if libs.keys() != names:
        raise ValueError(f"missing libraries {names - libs.keys()}")
    return libs, deps


def build_probe(source, path, names, *, events=None):
    libs, deps = artifacts(names, events=events)
    flags = ["rustc", "--edition=2024", "-Cstrip=debuginfo", *(f"-Ldependency={d}" for d in sorted(deps))]
    for name, lib in libs.items():
        flags.extend(["--extern", f"{name}={lib}"])
        # Newer Cargo can leave only a metadata stub in the rlib. Give
        # rustc the matching full metadata as well as the compiled code.
        metadata = Path(lib).with_suffix(".rmeta")
        if metadata.is_file():
            flags.extend(["--extern", f"{name}={metadata}"])
    subprocess.run([*flags, source, "-o", path], check=True)
