"""Compare the selected tempfile release using fresh, isolated files on Linux."""
from hashlib import sha256
import json
import os
from pathlib import Path
import stat
import subprocess
import sys
import tempfile

import gnu_words
import linux_calls
from native_release import compiler
import research
import rustix
from verified import TARGET, WORKSPACE, package, release_probe, tree_hash

REQUEST = "tempfile@3.27.0"
FEATURES = {
    **rustix.FEATURES, "cfg_if": [], "fastrand": ["alloc", "default", "std"], "getrandom": [],
    "libc": ["default", "extra_traits", "std"], "once_cell": ["alloc", "race", "std"],
    "tempfile": ["default", "getrandom"],
}
EDGES = {"getrandom": ["cfg_if", "libc"], "rustix": ["bitflags", "linux_raw_sys"],
         "tempfile": ["fastrand", "getrandom", "once_cell", "rustix"]}
OUTPUT = b"borrowed paths, cleanup, keep, collision and publication passed\n"
SURVIVORS = {b"new": b"publish", b"old": b"replacement", b"bad-\xff-\x80": b"raw file"}


def view(entry, base):
    reference = base / "rust-reference/src"
    change, = [c for c in entry["transformations"] if c.get("rule") == "standard unsized dereference"]
    file = "file/mod.rs"
    if (change["owner"] != "TempPath" or change["file"] != file or change["target"] != "Path"
            or change["form"] != "Path" or change["mutable"] is not False
            or change["rust_reference_sha256"] != tree_hash(reference)):
        raise ValueError("unexpected tempfile dereference")
    before = {p.relative_to(reference): p.read_bytes() for p in reference.rglob("*") if p.is_file()}
    after = {p.relative_to(base / "src"): p.read_bytes() for p in (base / "src").rglob("*") if p.is_file()}
    lt = change["lifetime"]
    old = b"impl Deref for TempPath {\n    type Target = Path;\n\n    fn deref(&self) -> &Path {"
    new = (f"impl<{lt}> ::core::ops::DerefUnsized<{lt}> for TempPath {{\n"
           f"    type Ref = &{lt} Path;\n\n    fn deref(&{lt} self) -> Self::Ref {{").encode()
    original = before[Path(file)]
    if original.count(old) != 1 or original.index(old) != change["byte"]:
        raise ValueError("changed dereference source")
    before[Path(file)] = original.replace(old, new)
    if before != after:
        raise ValueError("unaccounted target-only path change")


def inputs(run):
    manifest, read = release_probe(run, REQUEST)
    plan = read("plan.json")
    entries = plan["packages"]
    probes = {k: {"stage": "passed MIR"} for k in FEATURES}
    probes["libc"] = dict(stage="native declarations", label=entries["libc"]["label"], mir=True)
    cargo = read("cargo-units.json")
    units = cargo["units"]
    root, = cargo["roots"]
    if (manifest["status"] != "succeeded" or read("probes.json") != probes
            or plan["action"] != "probe" or plan["roots"] != ["tempfile"] or plan["target"] != TARGET
            or plan["cargo_flags"] != ["--release"] or set(entries) != set(FEATURES)
            or plan["source_forms"]["root_counts"] != {"rust_rs": 8, "rust_rt": 1}
            or units[root]["target"]["name"] != "tempfile"
            or not entries["tempfile"]["package_id"].endswith("#" + REQUEST)
            or not entries["getrandom"]["package_id"].endswith("#" + gnu_words.REQUEST)
            or not entries["rustix"]["package_id"].endswith("#" + linux_calls.REQUEST)):
        raise ValueError("review the tempfile release graph")
    original, labels, generated = {}, {}, {}
    for unit in units:
        if unit["target"]["kind"] != ["lib"]:
            continue
        key = unit["target"]["name"]
        entry = entries[key]
        deps = sorted(e["extern_crate_name"] for e in unit["dependencies"]
                      if units[e["index"]]["target"]["kind"] == ["lib"])
        if (unit["mode"] != "build" or unit["platform"] != TARGET or unit["profile"]["name"] != "release"
                or key in original or entry["eligible"] is not True or unit["profile"] != entry["cargo_profile"]
                or entry["package_id"] != unit["pkg_id"] or unit["features"] != FEATURES[key]
                or entry["features"] != FEATURES[key] or entry["dependencies"] != deps or deps != EDGES.get(key, [])):
            raise ValueError(f"changed release configuration for {key}")
        labels[key] = entry["label"]
        original[key] = Path(unit["target"]["src_path"]).parent
        generated[key] = package(entry["label"], key)
    if original.keys() != entries.keys():
        raise ValueError("incomplete release units")
    expected, _, _ = gnu_words.boundary(entries, original)
    rustix.check_edits(entries["rustix"])
    process = rustix.process(read, entries["rustix"])
    labels[Path(process).name] = process
    labels["rt_linux"], archive, _ = linux_calls.native_inputs(manifest, read, entries["rustix"], generated["rustix"])
    view(entries["tempfile"], generated["tempfile"])
    return labels, expected, archive, Path(__file__).with_suffix(".rs.in").read_bytes()


def outputs(directory):
    result = {}
    for path in directory.iterdir():
        info = path.lstat()
        if not stat.S_ISREG(info.st_mode) or info.st_nlink != 1 or stat.S_IMODE(info.st_mode) != 0o600:
            raise ValueError(f"unexpected temporary file, link or permissions for {path}")
        result[os.fsencode(path.name)] = path.read_bytes()
    if result != SURVIVORS:
        raise ValueError(f"unexpected files after temporary file publication {result}")


def exercise(binary):
    for _ in range(2):
        with tempfile.TemporaryDirectory() as folder:
            child = subprocess.run([binary], cwd=folder, capture_output=True, timeout=45,
                                   env=dict(os.environ, TMPDIR=folder), umask=0o077)
            if child.returncode or child.stdout != OUTPUT or child.stderr:
                raise ValueError((binary, child.returncode, child.stdout, child.stderr))
            outputs(Path(folder))


def main(run):
    snapshot = inputs(run)
    labels, expected, archive, source = snapshot
    with (tempfile.TemporaryDirectory() as work,
          tempfile.TemporaryDirectory(dir=WORKSPACE, prefix="paths_") as folder):
        reference = Path(work) / "original"
        flags = compiler([REQUEST], ["tempfile"], expected=expected)
        subprocess.run([*flags, "--crate-name", "temp_paths", "-", "-o", reference], input=source, check=True)
        exercise(reference)
        required, diagnostics = rustix.dependency(labels)
        binary = research.trial(Path(folder), "temp_paths", source, [labels["tempfile"]], diagnostics,
                                tree_hash(package(required, "linux_raw_sys")), checked=required, foreign=True)
        exercise(binary)
    if inputs(run) != snapshot:
        raise ValueError("temporary file inputs changed")
    print(json.dumps(dict(run=run.name, labels=labels, archive=archive, client_sha256=sha256(source).hexdigest(),
                          execution="UNPROVED", blocked_by=required, client_verdict_attempted=False,
                          repetitions=2, survivors={name.hex(): data.decode() for name, data in SURVIVORS.items()})))


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve(strict=True))
