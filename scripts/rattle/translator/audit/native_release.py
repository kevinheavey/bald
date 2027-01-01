"""Use the locked release graph, including Bald's fork of Rayon."""
import json
from pathlib import Path
import re
import subprocess
import tomllib

from verified import ROOT, TARGET, tree_hash


def target_rlib(path):
    # Pinned Cargo puts dependencies in <profile>/build/<name>/<hash>/out,
    # and top-level products directly in <profile>. The host also supplies
    # rlibs for proc macros. Only the target graph belongs in expected_units.
    profile = path.parent
    if profile.name == "out" and profile.parents[2].name == "build":
        profile = profile.parents[3]
    elif profile.name == "deps":
        profile = profile.parent
    if profile.name != "release":
        raise ValueError(f"unknown Cargo release layout {path}")
    return profile.parent.name == TARGET


def compiler(packages, names, *, expected=None, features=()):
    return artifacts(packages, names, expected=expected, features=features)[0]


def artifacts(packages, names, *, expected=None, features=()):
    args, selected, _ = build(packages, names, expected=expected, features=features)
    return args, selected


def build(packages, names, *, expected=None, features=()):
    command = ["cargo", "build", "--release", "--lib", "--locked", "-j2",
               "--target", TARGET, "--message-format=json-render-diagnostics"]
    for name in packages:
        command.extend(["-p", name])
    if features:
        if not expected:
            raise ValueError("an explicit feature selection needs a captured reference graph")
        command.extend(["--features", ",".join(sorted(features))])
    return cargo_artifacts(command, names, expected)


def cargo_artifacts(command, names, expected, *, env=None):
    """Resolve the target artifacts from one Cargo JSON stream, including private test builds."""
    records = subprocess.check_output(command, cwd=ROOT.parents[2], text=True, env=env)
    directories = set()
    libraries = {}
    observed = {}
    selected = {}
    objects = {}
    for line in records.splitlines():
        item = json.loads(line)
        if item["reason"] != "compiler-artifact":
            continue
        for path in map(Path, item["filenames"]):
            if path.suffix in (".rlib", ".so"):
                directories.add(path.parent)
                objects[path] = item
            if path.suffix == ".rlib" and target_rlib(path):
                name = item["target"]["name"]
                libraries.setdefault(name, set()).add(path)
                if name in names:
                    if name in selected:
                        raise ValueError(f"ambiguous release library {name}")
                    selected[name] = item
                if expected is not None:
                    src = Path(item["target"]["src_path"]).parent
                    if name in observed:
                        raise ValueError(f"ambiguous release library {name}")
                    observed[name] = (item["package_id"], sorted(item["features"]), tree_hash(src))
    if expected is not None:
        wanted = {name: (u["package_id"], sorted(u["features"]), u["original_sha256"])
                  for name, u in expected.items()}
        if observed != wanted:
            raise ValueError("Cargo release dependencies or original sources changed")
    # The caller can run these arguments in a temporary directory outside
    # the checkout. Keep rustup's workspace selection across that change.
    sysroot = subprocess.check_output(["rustc", "--print", "sysroot"], text=True, cwd=ROOT.parents[2]).strip()
    args = [str(Path(sysroot) / "bin/rustc"), "--edition=2024", "--target", TARGET, "-O", "-Clto=thin", "-Ccodegen-units=1"]
    for directory in sorted(directories):
        args.extend(["-L", f"dependency={directory}"])
    for name in names:
        library, = libraries[name]
        args.extend(["--extern", f"{name}={library}"])
    return args, selected, objects


def private_reference(root, client, source, expected, dependencies, *, features=None):
    """Use a temporary Cargo binary to match the release application's feature union.

    The workspace supplies all paths and version requirements. Cargo resolves
    a private copy of the existing lockfile offline. Check every target rlib
    against the release capture before using the binary.
    """
    repo = ROOT.parents[2]
    settings = tomllib.loads((repo / "Cargo.toml").read_text())
    features = features or {}
    if not expected or set(features) - set(dependencies) or len(set(dependencies)) != len(dependencies):
        raise ValueError("incomplete reference or ambiguous direct dependencies")
    lines = []
    for name in dependencies:
        entry = settings["workspace"]["dependencies"][name]
        spec = {"version": entry} if isinstance(entry, str) else dict(entry)
        if "path" in spec:
            spec["path"] = str((repo / spec["path"]).resolve(strict=True))
        if name in features:
            spec["features"] = sorted(set(spec.get("features", [])) | set(features[name]))
        fields = ", ".join(f"{k} = {json.dumps(v)}" for k, v in spec.items())
        lines.append(f"{name} = {{ {fields} }}\n")
    return _private_binary(root, client, source, expected, lines)[0]


def exact_reference(root, client, source, expected, *, build_env=None):
    """Recreate a selected closure, including feature unions on transitive registry dependencies.

    Some target packages have no workspace dependency entry. Derive those
    requirements from the selected release package IDs. Recheck every
    resulting target library against the capture, including its source.
    """
    if not expected:
        raise ValueError("missing private reference inputs")
    lines = [_requirement(key, unit) for key, unit in sorted(expected.items())]
    return _private_binary(root, client, source, expected, lines, build_env=build_env)


def _requirement(key, unit):
    identity = unit["package_id"]
    if identity.startswith("path+file:"):
        directory = Path(unit["source"]).resolve(strict=True).parents[1]
        manifest = tomllib.loads((directory / "Cargo.toml").read_text())
        package = manifest["package"]["name"]
        # A path package can publish a different, explicit library target.
        # Keep the Cargo package in the manifest and verify the actual crate.
        target = manifest.get("lib", {}).get("name", package.replace("-", "_"))
        if (not directory.is_relative_to(ROOT.parents[2]) or not identity.startswith("path+" + directory.as_uri() + "#")):
            raise ValueError("unexpected path dependency")
        spec = {"path": str(directory)}
    else:
        match = re.fullmatch(r"registry\+https://github\.com/rust-lang/crates\.io-index#([\w-]+)@(\d+\.\d+\.\d+)",
                             identity, re.ASCII)
        if not match:
            raise ValueError("unexpected registry dependency")
        package, version = match.groups()
        target = package.replace("-", "_")
        spec = {"version": "=" + version}
    if (not re.fullmatch(r"[a-zA-Z_][a-zA-Z0-9_-]*", package) or target != key
            or not re.fullmatch(r"[a-zA-Z_][a-zA-Z0-9_]*", key)
            or not isinstance(unit["features"], list) or any(not isinstance(f, str) for f in unit["features"])):
        raise ValueError(f"unexpected private dependency {key}")
    spec.update({"default-features": False, "features": unit["features"]})
    fields = ", ".join(f"{k} = {json.dumps(v)}" for k, v in spec.items())
    return f"{package} = {{ {fields} }}\n"


def _private_binary(root, client, source, expected, lines, *, build_env=None):
    repo = ROOT.parents[2]
    profile = tomllib.loads((repo / "Cargo.toml").read_text())["profile"]["release"]
    release = "\n".join(f"{k} = {json.dumps(v)}" for k, v in profile.items())
    manifest = root / "Cargo.toml"
    manifest.write_text(
        '[workspace]\nresolver = "3"\n[package]\n'
        f'name = "{client}"\nversion = "0.0.0"\nedition = "2024"\n'
        f'[profile.release]\n{release}\n[dependencies]\n' + "".join(lines))
    (root / "src").mkdir()
    (root / "src/main.rs").write_bytes(source)
    (root / "Cargo.lock").write_bytes((repo / "Cargo.lock").read_bytes())
    options = ["--offline", "--manifest-path", manifest]
    subprocess.run(["cargo", "metadata", "--format-version=1", "--filter-platform", TARGET, *options],
                   cwd=repo, check=True, stdout=subprocess.DEVNULL)
    target = root / "target"
    command = ["cargo", "build", *options, "--locked", "--release", "--target", TARGET,
               "--target-dir", target, "--bin", client, "-j2", "--message-format=json-render-diagnostics"]
    _, _, artifacts = cargo_artifacts(command, [], expected, env=build_env)
    return target / TARGET / "release" / client, artifacts
