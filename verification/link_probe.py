"""Compile a probe against the same Cargo artifacts as the ELF history driver."""
import json
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent


def artifacts(names, *, consumer=None):
    run = subprocess.run(
        ["cargo", "build", "--locked", "-p", "bald-elf", "--no-default-features",
         "--message-format=json-render-diagnostics"],
        cwd=HERE.parent, check=True, stdout=subprocess.PIPE, text=True,
    )
    candidates, deps, metadata = {}, set(), []
    for line in run.stdout.splitlines():
        event = json.loads(line)
        if event["reason"] == "compiler-artifact":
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


def build_probe(source, path, names):
    libs, deps = artifacts(names)
    flags = ["rustc", "--edition=2024", "-Cstrip=debuginfo", *(f"-Ldependency={d}" for d in sorted(deps))]
    for name, lib in libs.items():
        flags.extend(["--extern", f"{name}={lib}"])
    subprocess.run([*flags, source, "-o", path], check=True)
