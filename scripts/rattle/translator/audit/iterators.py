"""Test the reviewed iterator port against both Rust controls and the actual worker core.

The patches here belong to this experiment alone. In particular, the generated
package is left untouched and cannot acquire a successful probe or verdict from
this run. The queue restrictions from scheduler_probe still apply.
"""
import json
from pathlib import Path
import subprocess
import sys
import tempfile

import job_queue
from measure import digest, measure
from native_release import artifacts
from research import check_dependency_first
from scheduler_probe import prepare
from verified import ROOT, WORKSPACE, generation, package, tree_hash

CLIENT = ROOT / "fixtures/reach/iterators.rs"
PATCHES = ROOT / "audit/parallel"
EXPECTED = b"".join(
    f"workers={n} elements=65536 ordered stable chunks windows unzip extend drops once\n".encode()
    for n in (1, 2, 4)
)
ORIGINAL = {
    "rayon_core": "d7d51ddc7600b98c1c73b96ae6c74ce9437d541f17fea569c9e3357915724912",
    "rayon": "0e5196bf907142b92529ba9547e94edc29ed7695b1c003f360a2b9d3fc91c7dd",
    "bald_par": "f80fc6f35860c0f9b197172809a0099a8615ef0c75d738916862129b8b2057aa",
}
GENERATED = "e511e31251af45751cef4aa6fc47d887f1f60ea1f23b4d8b5aae190afbb85f0e"
COMMON = "45874ec2595ef74f13456ae24b94d6faf9dadf813e4a20071d58d23de994cef9"
DIALECT = "c5eb9ad8095ff76c160bda01322de11acd99e47e2ffe2ea7bac7dc8897c5e304"


def patch(crate, file):
    path = PATCHES / file
    subprocess.run(["patch", "--batch", "--forward", "-p1", "--fuzz=0", "-i", path],
                   cwd=crate, check=True)
    print(file, digest(path), flush=True)


def common(crate):
    src = crate / "src"
    if tree_hash(src) != GENERATED:
        raise ValueError("re-review the generated Rayon library before applying the manual port")
    patch(crate, "iterators.patch")
    # The blanket impl of par_iter_mut delegates directly to into_par_iter.
    # Spell out the mutable reborrow in both the default and its generated
    # impl. The latter is a long token stream containing many other methods.
    path = src / "slice/mod.rs"
    text = path.read_text()
    for original, replacement in [
        ("slice.par_iter_mut().enumerate()", "(&mut *slice).into_par_iter().enumerate()"),
        ("slice . par_iter_mut () . enumerate ()", "(&mut *slice).into_par_iter().enumerate()"),
    ]:
        if text.count(original) != 1:
            raise ValueError("unexpected cached-key sort implementation")
        text = text.replace(original, replacement)
    path.write_text(text)
    if tree_hash(src) != COMMON:
        raise ValueError("unexpected common iterator port")
    print("adapted Rust Rayon", COMMON, flush=True)


def reference(graph):
    unit = graph["either"]
    crate = package(unit["label"], "either")
    src = crate / "rust-reference"
    info = json.loads((crate / "dispatch-dependency.json").read_bytes())
    package(info["library"], "rt_dispatch")
    native, = [t["native"] for t in unit["transformations"] if t.get("native")]
    if (digest(src / "rt_dispatch.rs") != info["reference_sha256"]
            or tree_hash(src / "src") != native["rust_reference_sha256"]):
        raise ValueError("Either Rust control disagrees with the translator")
    return src


def native(graph, folder, root):
    ports = ["crossbeam_deque", "rayon_core", "either", "rayon", "bald_par"]
    args, units = artifacts(["bald-par"], [*job_queue.DEPS, *ports])
    for name, unit in units.items():
        wanted = graph["bald-par" if name == "bald_par" else name]
        if (unit["package_id"] != wanted["package_id"]
                or sorted(unit["features"]) != sorted(wanted["features"])
                or unit["target"]["edition"] != wanted["edition"]):
            raise ValueError(f"Cargo release mismatch for {name}")
        if name in ORIGINAL and tree_hash(Path(unit["target"]["src_path"]).parent) != ORIGINAL[name]:
            raise ValueError(f"re-review the original source for {name}")
    offset = -2 * len(ports)
    if (args[offset::2] != ["--extern"] * len(ports)
            or [s.partition("=")[0] for s in args[offset+1::2]] != ports):
        raise ValueError("unexpected Cargo externs")
    baseline, adapted = root / "original", root / "adapted"
    subprocess.run([*args, CLIENT, "-o", baseline], check=True)
    # The two upstream release libraries are unchanged. Recompile everything
    # from the queue onward so no stale transitive Rust rlib can be selected.
    build = [*args[:offset], "-L", f"dependency={root}"]
    rust = reference(graph)
    entry = {"rt_dispatch": rust / "rt_dispatch.rs", "either": rust / "src/lib.rs"}
    for name in ["rt_dispatch", *ports]:
        lib = root / f"lib{name}.rlib"
        unit = units.get(name)
        cmd = [a for a in build if a != "-Clto=thin"]
        if unit:
            cmd[cmd.index("--edition=2024")] = "--edition=" + unit["target"]["edition"]
            for feature in sorted(unit["features"]):
                cmd.extend(["--cfg", f'feature="{feature}"'])
        source = entry.get(name, folder / name / "src/lib.rs")
        subprocess.run([*cmd, "--crate-type=lib", "--crate-name", name, source, "-o", lib], check=True)
        build.extend(["--extern", f"{name}={lib}"])
    subprocess.run([*build, CLIENT, "-o", adapted], check=True)
    return {"original": baseline, "adapted": adapted}


def experiment(run, reach, root, folder):
    graph = generation(run, ["bald-par"])
    target = prepare(run, folder, reach)
    rayon = folder / "rayon"
    common(rayon)
    programs = native(graph, folder, root)
    # Cow has different generic arguments in the two languages. Rattle also
    # rejects the inline const in ArrayWindows. Retain the existing nonzero
    # assertion and only exercise positive widths here. Zero width loses a
    # Rust compile-time diagnostic, so this is not a general translation.
    patch(rayon, "dialect.patch")
    if tree_hash(rayon / "src") != DIALECT:
        raise ValueError("unexpected dialect iterator port")
    print("adapted Rattle Rayon", DIALECT, "client", digest(CLIENT), flush=True)
    core = f"//{folder.name}/rayon_core"
    translated, proved = check_dependency_first(
        folder, core, "iterators", CLIENT.read_bytes(), [target, f"//{folder.name}/rayon", core])
    programs["rattle" if proved else "rattle_unproved"] = translated
    measure(programs, EXPECTED, workers=4, repeats=12)


if __name__ == "__main__":
    with (tempfile.TemporaryDirectory() as tmp,
          tempfile.TemporaryDirectory(prefix="iterators_", dir=WORKSPACE) as scratch):
        experiment(Path(sys.argv[1]), Path(sys.argv[2]).resolve(strict=True), Path(tmp), Path(scratch))
