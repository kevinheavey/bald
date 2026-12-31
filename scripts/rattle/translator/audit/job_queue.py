"""One reviewed Deque port for the scheduler payload. No translator rules."""
from pathlib import Path
import shutil
import subprocess
import tempfile
import sys

from measure import digest, measure
from native_release import artifacts
from research import binary
from verified import ROOT, WORKSPACE, generation, package, report, tree_hash

QUEUE = ROOT / "audit/queue"
CLIENT = ROOT / "fixtures/reach/deque.rs"
LIBRARY = "crossbeam_deque"
SOURCE = "1d7b5035ff2d8a38093fc0fdb1290be157ae5d03def276c1a102cf48bbaf5e25"
GENERATED = "e53636f7e68eb2e3ad0cef1ecea2eda96769360412743d8e1b97d5fc76e1e35c"
REVIEWED = "b1c2c1ac0303eb54c00e9345a52fcbc15bdc7336895f8284706bff2d2d9670b4"
DEPS = ["crossbeam_utils", "crossbeam_epoch"]
EXPECTED = b"32768 paired jobs with lifo=true executed and dropped once\n" \
           b"32768 paired jobs with lifo=false executed and dropped once\n"


def adapt(original_src, generated, dest):
    source = package(generated[LIBRARY]["label"], LIBRARY) / "src"
    if tree_hash(original_src) != SOURCE or tree_hash(source) != GENERATED:
        raise ValueError("re-review the Deque source and representation")
    shutil.copytree(source, dest / "src")
    subprocess.run(["patch", "--batch", "--forward", "-p1", "--fuzz=0",
                    "-i", QUEUE / "job-words.patch"], check=True, cwd=dest)
    if tree_hash(dest / "src") != REVIEWED:
        raise ValueError("the reviewed queue implementation changed")
    print("reviewed Deque 0.8.8 patch", digest(QUEUE / "job-words.patch"),
          "produced", REVIEWED, flush=True)


def original(units=None):
    # The locked release dependency and its feature set. Cargo supplies
    # the two matching rlibs also used by the adapted Rust control.
    cmd, units_seen = artifacts(["bald-par"], [*DEPS, LIBRARY])
    item = units_seen[LIBRARY]
    if sorted(item["features"]) != ["default", "std"] or not item["package_id"].endswith("#crossbeam-deque@0.8.8"):
        raise ValueError("different Cargo dependency or features")
    source = Path(item["target"]["src_path"])
    if units is not None:
        for dep in DEPS:
            item = units_seen[dep]
            unit = units[dep]
            if (item["package_id"] != unit["package_id"] or sorted(item["features"]) != sorted(unit["features"])
                    or item["target"]["src_path"] != unit["source"]):
                raise ValueError("different dependencies of adapted and original queue")
    return source.parent, cmd


def compile_port(root, source, cmd):
    # The final --extern in the command is the original library.
    if cmd[-2] != "--extern" or not cmd[-1].startswith(LIBRARY + "="):
        raise ValueError("unexpected compiler arguments")
    lib = root / f"lib{LIBRARY}.rlib"
    deps = cmd[:-2]
    build = [arg for arg in deps if arg != "-Clto=thin"]
    build[build.index("--edition=2024")] = "--edition=2021"
    subprocess.run([*build, "--crate-type=lib", "--crate-name", LIBRARY, "--cfg", 'feature="default"',
                    "--cfg", 'feature="std"', "--cap-lints=allow", source / "lib.rs", "-o", lib], check=True)
    return [*deps, "--extern", f"{LIBRARY}={lib}"]


def native(root, source, cmd, driver):
    base = root / "baseline"
    adapted = root / "adapted"
    subprocess.run([*cmd, CLIENT, "-o", base], check=True)
    args = compile_port(root, source, cmd)
    pair = root / "deque.rs"
    pair.write_bytes(driver)
    subprocess.run([*args, pair, "-o", adapted], check=True)
    for ty in ["()", "usize", "[u8;16]", "(u8,usize)"]:
        negative = f"fn main() {{ let _ = crossbeam_deque::Worker::<{ty}>::new_fifo(); }}"
        run = subprocess.run([*args, "--emit=metadata", "-", "-o", root / "control.rmeta"],
                             input=negative, capture_output=True, text=True)
        if not run.returncode or "JobWords" not in run.stderr:
            raise RuntimeError((ty, run))
    return {"original": base, "adapted": adapted}


def experiment(run, root, folder, reach):
    result = report(reach, "reach")
    source, cmd = original(result["expected_units"])
    lib = folder / LIBRARY
    adapt(source, generation(run, ["bald-par"]), lib)
    labels = []
    for dep in DEPS:
        if result["expected_units"][dep]["profile"]["name"] != "release":
            raise ValueError("a release reach run is required")
        label = result["labels"][dep]
        package(label, dep)
        labels.append(label)
    (lib / "BUILD.bazel").write_text(
        'load("//bazel:rules.bzl", "rattle_library")\n'
        'rattle_library(name="crossbeam_deque", crate_edition="2021", '
        'crate_features=["default", "std"], debug_assertions=False, const_eval=True, '
        'visibility=["//visibility:public"], deps=["//library/std", '
        + ", ".join(f'"{d}"' for d in labels) + '])\n')
    driver = CLIENT.read_bytes() + (QUEUE / "work.rs").read_bytes()
    programs = native(root, lib / "src", cmd, driver)
    translated, proved = binary(folder, "deque", driver, [f"//{folder.name}/{LIBRARY}"])
    programs["rattle" if proved else "rattle_unproved"] = translated
    measure(programs, EXPECTED, workers=4, repeats=24)
    measure(programs, b"checked 262144 ordered pairs of jobs\n", args=["ordered"])
    measure(programs, EXPECTED * 4, args=["stress", "parallel"], workers=4)


if __name__ == "__main__":
    with (tempfile.TemporaryDirectory() as tmp,
          tempfile.TemporaryDirectory(prefix="queue_", dir=WORKSPACE) as scratch):
        experiment(Path(sys.argv[1]), Path(tmp), Path(scratch), Path(sys.argv[2]).resolve(strict=True))
