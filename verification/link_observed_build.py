"""Build a test-only ELF executable with observations inside the production calls.

Recompile only the enclosing crates, in dependency order. All lower-level
services come from the Cargo build under test. No source tree is patched.
"""
import os
from pathlib import Path
import shutil
import subprocess
import tomllib

from link_probe import artifacts

ROOT = Path(__file__).resolve().parents[1]
OBSERVED = ("bald-link-outcome", "bald-native-runtime", "bald-elf-relink", "bald-elf-driver")
ORDER = (*OBSERVED, "bald-elf-frontend", "bald-elf")


def build(root, instrument):
    manifests = {}
    dependencies = {}
    for crate in ORDER:
        manifest = tomllib.loads((ROOT / "crates" / crate / "Cargo.toml").read_text())
        manifests[crate] = manifest
        direct = set(manifest["dependencies"])
        for target, table in manifest.get("target", {}).items():
            if target == 'cfg(target_os = "linux")':
                direct.update(table["dependencies"])
            elif target != "cfg(windows)":
                raise ValueError(f"unsupported target {target}")
        if crate == "bald-elf-driver":
            direct.add("bald-script-expr")
        dependencies[crate] = sorted(direct)
    original = set().union(*dependencies.values()).difference(ORDER)
    libs, dirs = artifacts({s.replace("-", "_") for s in original}, consumer="bald_native_runtime")
    common = ["rustc", "--edition=2024", "-Cstrip=debuginfo", "-Cmetadata=bald_observed",
              f"-Ldependency={root}", *(f"-Ldependency={d}" for d in sorted(dirs))]
    for crate in ORDER:
        name = crate.replace("-", "_")
        src = ROOT / "crates" / crate / "src"
        if crate in OBSERVED:
            src = shutil.copytree(src, root / crate)
            file = src / "lib.rs"
            file.write_text(instrument(crate, file.read_text()))
        flags = [*common, "--crate-name", name]
        for dep in dependencies[crate]:
            key = dep.replace("-", "_")
            flags.extend(["--extern", f"{key}={libs[key]}"])
        env = dict(os.environ, CARGO_PKG_VERSION=manifests[crate]["package"]["version"])
        if crate == "bald-elf":
            path = root / "ld.lld"
            subprocess.run([*flags, src / "main.rs", "-o", path], env=env, check=True)
            return path
        libs[name] = root / f"lib{name}.rlib"
        subprocess.run([*flags, "--crate-type=rlib", src / "lib.rs", "-o", libs[name]],
                       env=env, check=True)
