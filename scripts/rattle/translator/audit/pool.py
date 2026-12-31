"""Run the generated worker pool against the audited, job-only Deque port."""
from pathlib import Path
import subprocess
import sys
import tempfile

import job_queue
from measure import measure
from native_release import artifacts
from research import binary
from scheduler_probe import prepare
from verified import ROOT, WORKSPACE, generation, tree_hash

CLIENT = ROOT / "fixtures/reach/pool.rs"
CORE = "rayon_core"
EXPECTED = b"".join(f"workers={n} executed=4096 dropped=4096\n".encode() for n in [1, 2, 4])


def native(run, folder, root):
    queue = job_queue.LIBRARY
    args, units = artifacts(["bald-par"], [*job_queue.DEPS, queue, CORE])
    graph = generation(run, ["bald-par"])
    for name in units:
        unit, wanted = units[name], graph[name]
        if (unit["package_id"] != wanted["package_id"]
                or sorted(unit["features"]) != sorted(wanted["features"])):
            raise ValueError(f"Cargo release mismatch for {name}")
    library = Path(units[CORE]["target"]["src_path"]).parent
    if (library != ROOT.parents[2] / "third-party/rayon-core/src"
            or tree_hash(library) != "d7d51ddc7600b98c1c73b96ae6c74ce9437d541f17fea569c9e3357915724912"
            or units[CORE]["features"]):
        raise ValueError("re-review the worker pool")
    if (args[-4::2] != ["--extern", "--extern"] or not args[-3].startswith(queue + "=")
            or not args[-1].startswith(CORE + "=")):
        raise ValueError("unexpected externs")
    original, adapted = root / "baseline", root / "adapted"
    subprocess.run([*args, CLIENT, "-o", original], check=True)
    common = [*args[:-4], "-L", f"dependency={root}"]
    build = [arg for arg in common if arg != "-Clto=thin"]
    build[build.index("--edition=2024")] = "--edition=2021"
    for name in [queue, CORE]:
        path = root / f"lib{name}.rlib"
        features = [arg for feature in sorted(units[name]["features"])
                    for arg in ("--cfg", f'feature="{feature}"')]
        subprocess.run([*build, "--crate-name", name, "--crate-type=lib", *features,
                        folder / name / "src/lib.rs", "-o", path], check=True)
        build.extend(["--extern", f"{name}={path}"])
    subprocess.run([*common, "--extern", f"{CORE}={path}", CLIENT, "-o", adapted], check=True)
    return {"original": original, "adapted": adapted}


def experiment(run, reach, root, folder):
    prepare(run, folder, reach)
    programs = native(run, folder, root)
    translated, proved = binary(folder, "pool", CLIENT.read_bytes(), [f"//{folder.name}/{CORE}"])
    programs["rattle" if proved else "rattle_unproved"] = translated
    # The deliberate 10 ms sleep exercises wakeup. These timings are not a
    # measure of throughput. A subprocess deadline bounds a failed steal.
    measure(programs, EXPECTED, workers=4, repeats=24)


if __name__ == "__main__":
    with (tempfile.TemporaryDirectory() as tmp,
          tempfile.TemporaryDirectory(prefix="pool_", dir=WORKSPACE) as scratch):
        experiment(Path(sys.argv[1]), Path(sys.argv[2]).resolve(strict=True), Path(tmp), Path(scratch))
