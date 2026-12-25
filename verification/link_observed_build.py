"""Recompile modified crates and all their callers in a private directory."""
from graphlib import TopologicalSorter
import os
from pathlib import Path
import shutil
import subprocess
import tomllib

from link_probe import artifacts, cargo_artifacts
import link_stores
import link_decision_capture

ROOT = Path(__file__).resolve().parents[1]
MOVES = "bald-elf-replace-moves"
ROOMS = {"bald-elf-replace-plan", "bald-elf-replace-spans"}
OBSERVED = {"bald-link-outcome", "bald-native-runtime", "bald-elf-relink", "bald-elf-driver",
            "bald-resolve-extract-pipeline", "bald-elf-archive-prepare", "bald-output-patch",
            link_decision_capture.CRATE, MOVES, *ROOMS, *link_stores.SITES}


def graph(events, changed):
    """Follow normal dependencies in the pinned Linux no-default-features build."""
    # The merge scanner uses an architecture-specific SIMD dependency.
    cfg = subprocess.check_output(["rustc", "--print", "cfg"], text=True).splitlines()
    arch = next(line for line in cfg if line.startswith("target_arch="))
    arch_target = "cfg(" + arch.replace("=", " = ") + ")"
    manifests = {}
    deps = {}
    for event in events:
        path = Path(event["manifest_path"])
        if path.parent.parent != ROOT / "crates" or event["target"]["kind"] not in (["lib"], ["bin"]):
            continue
        crate = path.parent.name
        manifest = tomllib.loads(path.read_text())
        manifests[crate] = (manifest["package"]["version"], event["features"])
        # An optional one belongs to a feature, and this build has none.
        direct = {name for name, spec in manifest.get("dependencies", {}).items() if not (isinstance(spec, dict) and spec.get("optional"))}
        for target, table in manifest.get("target", {}).items():
            if target in (arch_target, 'cfg(target_os = "linux")', 'cfg(unix)', 'cfg(not(target_os = "macos"))'):
                direct.update(table.get("dependencies", {}))
        if crate == "bald-elf-driver":
            direct.add("bald-script-expr")
        deps[crate] = direct
    order = {}
    for name in TopologicalSorter(deps).static_order():
        if name in deps and (name in changed or deps[name].intersection(order)):
            if manifests[name][1]:
                raise ValueError(f"unexpected features on {name}")
            order[name] = (manifests[name][0], sorted(deps[name]))
    if not changed <= order.keys() or "bald-elf" not in order:
        raise ValueError("incomplete private build graph")
    return order


def edited(crate, source, instrument):
    """The source of a crate with what this build adds to it. It fails if the code that it looks for is gone."""
    from link_rooms import instrument as rooms
    from link_rounds import instrument as rounds

    if crate == MOVES:
        return rounds(source)
    if crate in link_stores.SITES:
        return link_stores.instrument(crate, source)
    return rooms(crate, source) if crate in ROOMS else instrument(crate, source)


def stale(crates):
    """The crates of this build among `crates`, each with the reason why it can't be edited any more, if any."""
    from link_observe import instrument

    found = {}
    for crate in sorted(OBSERVED.intersection(crates)):
        try:
            edited(crate, (ROOT / "crates" / crate / "src/lib.rs").read_text(), instrument)
            found[crate] = None
        except ValueError as error:
            found[crate] = str(error)
    return found


def build(root, instrument, crates=OBSERVED):
    sources = {}
    for crate in crates:
        src = shutil.copytree(ROOT / "crates" / crate / "src", root / crate)
        sources[crate] = src
        file = src / "lib.rs"
        file.write_text(edited(crate, file.read_text(), instrument))
    return rebuild(root, sources)


def rebuild(root, sources):
    """Use replacement source directories and reuse only unaffected Cargo libraries."""
    events = cargo_artifacts()
    order = graph(events, sources.keys())
    external = {d.replace("-", "_") for _, deps in order.values() for d in deps if d not in order}
    libs, dirs = artifacts(external, consumer="bald_native_runtime", events=events)
    common = ["rustc", "--edition=2024", "-Cstrip=debuginfo", "-Cmetadata=bald_observed",
              f"-Ldependency={root}", *(f"-Ldependency={d}" for d in sorted(dirs))]
    for crate, (version, direct) in order.items():
        name = crate.replace("-", "_")
        src = sources.get(crate, ROOT / "crates" / crate / "src")
        flags = [*common, "--crate-name", name]
        for dep in direct:
            key = dep.replace("-", "_")
            flags.extend(["--extern", f"{key}={libs[key]}"])
        env = dict(os.environ, CARGO_PKG_VERSION=version)
        if crate == "bald-elf":
            path = root / "ld.lld"
            subprocess.run([*flags, src / "main.rs", "-o", path], env=env, check=True)
            return path
        libs[name] = root / f"lib{name}.rlib"
        subprocess.run([*flags, "--crate-type=rlib", src / "lib.rs", "-o", libs[name]],
                       env=env, check=True)
