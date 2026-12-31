"""Check independently built Rust clients against published Rattle packages."""
import json
from pathlib import Path
import re
import subprocess
import tempfile
import tomllib

from measure import digest
import native_release
from verified import TARGET, WORKSPACE, tree_hash


def cargo_configuration(read, selected, directory, artifacts):
    """Check host-only dependencies and compare the exact build-script outputs."""
    units = read("cargo-units.json")["units"]
    providers = {u["package_id"]: k for k, u in selected.items() if u.get("build_inputs")}
    helpers = {}
    for unit in units:
        if (unit["pkg_id"] in providers and unit["target"]["kind"] == ["custom-build"]
                and unit["platform"] == TARGET and unit["mode"] == "run-custom-build"):
            host, = unit["dependencies"]
            for dep in units[host["index"]]["dependencies"]:
                helper = units[dep["index"]]
                name = dep["extern_crate_name"]
                info = (helper["pkg_id"], helper["features"], helper["target"]["src_path"])
                if helpers.setdefault(name, info) != info:
                    raise ValueError("conflicting build dependencies")
    library_inputs = {}
    packages = {}
    for path, artifact in artifacts.items():
        if path.suffix != ".rlib":
            raise ValueError("unexpected native input")
        identity = artifact["package_id"]
        if native_release.target_rlib(path):
            if identity in providers:
                manifest = tomllib.loads(Path(artifact["manifest_path"]).read_text())
                name = manifest["package"]["name"]
                if (providers[identity] != artifact["target"]["name"] or identity in packages
                        or name in packages.values()):
                    raise ValueError("ambiguous release build script")
                packages[identity] = name
        else:
            name = artifact["target"]["name"]
            if name in library_inputs:
                raise ValueError("ambiguous host dependency")
            library_inputs[name] = (artifact["package_id"], artifact["features"], artifact["target"]["src_path"])
    scripts = [s for s in read("cargo-build.json")["scripts"] if s["target"] and s["package_id"] in providers]
    if packages.keys() != providers.keys():
        raise ValueError("missing release build script")
    expected = {packages[s["package_id"]]: s["stdout_sha256"] for s in scripts}
    logs = list((directory / "build").glob("*/*/run/stdout"))
    actual = {p.parents[2].name: digest(p) for p in logs}
    if (helpers != library_inputs or len(logs) != len(providers) or len(scripts) != len(providers)
            or expected.keys() != set(packages.values()) or expected != actual):
        raise ValueError("different host helpers or build configuration")
    paths = {p.parents[2].name: p.parents[1] / "out" for p in logs}
    for identity, name in packages.items():
        out = paths[name]
        expected_hash = selected[providers[identity]]["build_inputs"]["build_script"]["out_dir_sha256"]
        if out.is_symlink() or not out.is_dir() or tree_hash(out) != expected_hash:
            raise ValueError(f"different Cargo build outputs for {name}")


def translated(label, source, program, check):
    return translated_dependencies([label], source, program, check)


def translated_dependencies(labels, source, program, check):
    """Build only the client in a temporary package, using the published libraries unchanged."""
    if (not re.fullmatch(r"[a-z][a-z0-9_]*", program) or not labels or len(set(labels)) != len(labels)
            or any(not re.fullmatch(r"//bald_translated/[0-9a-f]{64}/[a-zA-Z_0-9]+", k) for k in labels)):
        raise ValueError("unexpected caller or dependency name")
    with tempfile.TemporaryDirectory(prefix=program + "_", dir=WORKSPACE) as name:
        folder = Path(name)
        (folder / "src").mkdir()
        (folder / "src/main.rs").write_bytes(source)
        (folder / "BUILD.bazel").write_text(
            'load("//bazel:rules.bzl", "rattle_binary")\n'
            f'rattle_binary(name="{program}", crate_edition="2024", const_eval=True,\n'
            '    debug_assertions=False, proved=False, fallback=False, o3=True, cc_deps=[],\n'
            f'    deps={json.dumps(["//library/std", *labels])})\n')
        initial = tree_hash(folder)
        target = f"//{folder.name}:{program}"
        subprocess.run(["bazel", "build", "--jobs=1", target], cwd=WORKSPACE, check=True)
        exe = WORKSPACE / "bazel-bin" / folder.name / program
        if not exe.with_suffix(".unproved").is_file() or exe.with_suffix(".verdict").exists():
            raise ValueError("expected explicitly unproved executable")
        result = check(exe)
        if tree_hash(folder) != initial:
            raise ValueError("changed generated driver")
        return result
