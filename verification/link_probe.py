"""Compile a probe against the same Cargo artifacts as the ELF history driver."""
import json
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent


def build_probe(source, path, names):
    run = subprocess.run(
        ["cargo", "build", "--locked", "-p", "bald-elf", "--no-default-features",
         "--message-format=json-render-diagnostics"],
        cwd=HERE.parent, check=True, stdout=subprocess.PIPE, text=True,
    )
    libs, deps = {}, set()
    for line in run.stdout.splitlines():
        event = json.loads(line)
        if event["reason"] == "compiler-artifact":
            name = event["target"]["name"]
            for filename in event["filenames"]:
                deps.add(Path(filename).parent)
                if filename.endswith(".rlib") and name in names:
                    if name in libs:
                        raise ValueError(f"ambiguous library {name}")
                    libs[name] = filename
    if libs.keys() != names:
        raise ValueError(f"missing libraries {names - libs.keys()}")
    flags = ["rustc", "--edition=2024", "-Cstrip=debuginfo", *(f"-Ldependency={d}" for d in sorted(deps))]
    for name, lib in libs.items():
        flags.extend(["--extern", f"{name}={lib}"])
    subprocess.run([*flags, source, "-o", path], check=True)
