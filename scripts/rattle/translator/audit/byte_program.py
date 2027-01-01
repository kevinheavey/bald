#!/usr/bin/env python3
"""Link real files with two release builds of Bald. Both builds are Rust.

Only the second build uses the byte-string projections that passed the
application_metadata test. No Cargo manifest or package directory is edited.
"""
from hashlib import file_digest
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

from verified import ROOT, TARGET, tree_hash

TEST = "slice_owner::exported::tests::differential::application_metadata"
REPO = ROOT.parents[2]


def executable_hash(path):
    # A release executable with debug info can approach a gigabyte.
    with path.open("rb") as image:
        return file_digest(image, "sha256").hexdigest()


def option(args, flag):
    values = []
    for index, arg in enumerate(args):
        if arg == flag:
            if index + 1 == len(args):
                raise ValueError(f"missing {flag} argument")
            values.append(args[index + 1])
        elif arg.startswith(flag + "="):
            values.append(arg[len(flag) + 1:])
    return values


def redirect(root, records, args, *, tests=False):
    # Ignore Cargo's compiler queries, host tools and unchanged libraries.
    if option(args, "--target") != [TARGET] or not option(args, "--crate-name"):
        return
    name, = option(args, "--crate-name")
    if not (root / name).is_dir():
        return
    manifest = json.loads((root / "units.json").read_bytes())
    unit = manifest["units"][name]
    edit = unit["projection"]
    old = Path(edit["original"])
    new = root / name / edit["source"]
    sources = [(i, Path(a)) for i, a in enumerate(args) if a.endswith("/lib.rs")]
    (at, source), = sources
    features = sorted(json.loads(c.partition("=")[2]) for c in option(args, "--cfg")
                      if c.partition("=")[0].strip() == "feature")
    test = "--test" in args
    if ((test and (not tests or name not in manifest.get("test_configurations", [])))
            or args.count("--test") > 1 or option(args, "--crate-type") != ([] if test else ["lib"])
            or source.resolve() != old / "lib.rs"
            or features != sorted(unit["features"]) or not new.is_relative_to(root / name)
            or not (new / "lib.rs").is_file()
            or new.resolve() != new or tree_hash(old) != unit["original_sha256"]
            or tree_hash(root / name) != edit["projected_sha256"]):
        raise ValueError(f"unexpected Cargo invocation for {name}")
    args[at] = str(new / "lib.rs")
    args.append(f"--remap-path-prefix={new}={source.parent}")
    with (records / (name + (".test" if test else ""))).open("x") as record:
        print(edit["projected_sha256"], file=record)


def stage(path, test_clients=()):
    subprocess.run(["cargo", "test", "--locked", TEST, "--", "--ignored", "--exact", "--nocapture"],
                   cwd=ROOT, env=dict(os.environ, BALD_BYTE_PROGRAM=str(path),
                                      BALD_BYTE_UNIT_TESTS=json.dumps(sorted(test_clients))), check=True)
    return selected(path, test_clients)


def selected(path, test_clients=()):
    selection = json.loads((path / "units.json").read_bytes())
    units = selection["units"]
    changes = {k: u["projection"] for k, u in units.items() if "projection" in u}
    if (selection.get("test_configurations", []) != sorted(test_clients)
            or selection["target"] != TARGET or len(units) != 1556 or len(changes) != 19
            or not {"bstr", "bald_symbol_pattern", "bald_version_script"} <= changes.keys()
            or not units["bstr"]["package_id"].endswith("#bstr@1.13.1")
            or units["bstr"]["features"] != ["alloc", "std"]
            or {u["profile"] for u in units.values()} != {"release"}):
        raise ValueError("review the Cargo byte projection")
    for name, edit in changes.items():
        if (Path(edit["source"]).is_absolute() or ".." in Path(edit["source"]).parts
                or tree_hash(path / name) != edit["projected_sha256"]):
            raise ValueError(f"changed projection for {name}")
    return units


def verify_build(target_dir, messages, units, projected):
    observed = set()
    output = target_dir / TARGET / "release"
    program = output / "bald"
    finished = False
    for line in messages.read_bytes().splitlines():
        artifact = json.loads(line)
        if finished:
            raise ValueError("unexpected output after Cargo completion")
        if artifact["reason"] == "build-finished":
            if artifact.get("success") is not True:
                raise ValueError("failed Cargo build")
            finished = True
            continue
        if (artifact["reason"] != "compiler-artifact" or artifact["target"]["kind"] not in (["lib"], ["bin"])
                or not any(Path(p).is_relative_to(output) for p in artifact["filenames"])):
            continue
        target = artifact["target"]
        name = target["name"]
        unit = units[name]
        profile = artifact["profile"]
        if (name in observed or artifact["fresh"] or profile["debug_assertions"] or profile["overflow_checks"]
                or profile["test"] or profile["opt_level"] != "3" or artifact["package_id"] != unit["package_id"]
                or sorted(artifact["features"]) != sorted(unit["features"])
                or (name != "bald" and (target["kind"] != ["lib"] or artifact["executable"] is not None))
                or ("projection" in unit and Path(target["src_path"]) != Path(unit["projection"]["original"]) / "lib.rs")
                or tree_hash(Path(target["src_path"]).parent) != unit["original_sha256"]):
            raise ValueError(f"changed release artifact for {name}")
        if name == "bald" and (target["kind"] != ["bin"] or Path(artifact["executable"]) != program
                               or str(program) not in artifact["filenames"]):
            raise ValueError("wrong linker executable")
        observed.add(name)
    if observed != units.keys():
        raise ValueError(f"missing Cargo units {sorted(units.keys() - observed)}")
    if not finished or program.is_symlink() or not program.is_file() or not program.stat().st_size:
        raise ValueError("missing release executable or incomplete Cargo build")
    if projected:
        actual = {f.name: f.read_text().strip() for f in (target_dir / "projections").iterdir()}
        expected = {k: v["projection"]["projected_sha256"] for k, v in units.items() if "projection" in v}
        if expected != actual:
            raise ValueError("incomplete byte projections")
    print(json.dumps(dict(projected=projected, rust_units=len(observed), executable=executable_hash(program))),
          flush=True)
    return program


def build(target, units, projection=None):
    target.mkdir()
    env = dict(os.environ, CARGO_TARGET_DIR=str(target))
    if projection:
        (target / "projections").mkdir()
        env.update(RUSTC_WRAPPER=str(Path(__file__).resolve()), BALD_BYTE_RUSTC=str(projection), PYTHONDONTWRITEBYTECODE="1")
    messages = target / "artifacts.jsonl"
    with messages.open("xb") as output:
        subprocess.run(["cargo", "build", "--locked", "-j1", "--release", "--target", TARGET, "-p", "bald",
                        "--bin", "bald", "--message-format=json-render-diagnostics"], cwd=REPO, env=env,
                       check=True, stdout=output)
    if projection and selected(projection) != units:
        raise ValueError("byte inputs changed during build")
    return verify_build(target, messages, units, projection is not None)


if __name__ == "__main__":
    if "BALD_BYTE_RUSTC" in os.environ:
        rustc = sys.argv[1:]
        redirect(Path(os.environ["BALD_BYTE_RUSTC"]), Path(os.environ["CARGO_TARGET_DIR"]) / "projections", rustc,
                 tests=os.environ.get("BALD_BYTE_TESTS") == "1")
        os.execv(rustc[0], rustc)
    else:
        import byte_links
        with tempfile.TemporaryDirectory() as tmp:
            folder = Path(tmp)
            inputs = folder / "views"
            inventory = stage(inputs)
            # Only the verified executable is needed across builds. Keep
            # the same basename for diagnostics that include argv[0].
            with tempfile.TemporaryDirectory(dir=folder) as baseline:
                original = build(Path(baseline) / "original", inventory).replace(folder / "bald")
            translated = build(folder / "translated", inventory, inputs)
            byte_links.compare(original, translated)
