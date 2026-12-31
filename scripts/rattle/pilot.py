"""Generate disposable Bazel packages for simple internal dependencies."""

import argparse
import json
import os
import re
import shutil
import subprocess
import tempfile
import tomllib
from pathlib import Path

here = Path(__file__).resolve().parent
root = Path(os.getenv("RATTLE_ROOT", "/workspace/rattle/rattle")).resolve()


def stage_crate(stage, name):
    if not re.fullmatch("bald-[a-z0-9-]+", name):
        raise ValueError(f"unsupported dependency {name}")
    src = here.parents[1] / "crates" / name
    manifest = tomllib.loads((src / "Cargo.toml").read_text())
    if (
        manifest["package"]["name"] != name
        or not (src / "src/lib.rs").is_file()
        or (src / "build.rs").exists()
        or "features" in manifest
        or "target" in manifest
    ):
        raise ValueError(f"needs manual configuration: {name}")
    ident = name.replace("-", "_")
    pkg = stage / ident
    label = f"//{stage.name}/{ident}"
    if pkg.exists():
        return label
    pkg.mkdir()
    deps = ["//library/std"]
    for dep in sorted(manifest.get("dependencies", {})):
        deps.append(stage_crate(stage, dep))
    shutil.copytree(src / "src", pkg / "src")
    (pkg / "BUILD.bazel").write_text(
        'load("//bazel:rules.bzl", "rattle_library", "rattle_test")\n'
        'package(default_visibility = ["//visibility:public"])\n'
        f'rattle_library(name = "{ident}", const_eval = True, deps = {json.dumps(deps)})\n'
        f'rattle_test(name = "check", crate = ":{ident}")\n'
    )
    print(label, flush=True)
    return label


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("crates", nargs="*")
    parser.add_argument("--test", action="store_true")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(dir=root, prefix="bald_pilot_") as folder:
        stage = Path(folder)
        labels = [stage_crate(stage, n) for n in args.crates]
        if not labels:
            shutil.copytree(here / "offset", stage / "offset")
            labels = [f"//{stage.name}/offset"]
        elif args.test:
            labels = [s + ":check" for s in labels]
        cmd = "test" if args.test and args.crates else "build"
        subprocess.run(
            ["bazel", cmd, "--jobs=3", "--keep_going", *labels], cwd=root, check=True
        )


if __name__ == "__main__":
    main()
