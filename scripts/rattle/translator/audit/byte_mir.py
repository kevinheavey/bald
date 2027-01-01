"""Bind a driver's stock MIR files to the exact release labels used by its Rust control."""

from hashlib import sha256
import json
from pathlib import Path
import shutil
import subprocess
import tempfile

from verified import WORKSPACE, completed, package, tree_hash

RULE = Path(__file__).with_suffix(".bzl")
STANDARD = ("core", "os", "access", "heap", "global", "alloc", "std")
# The borrowed lookup driver rebuilds its tables for every probe. A
# formatter may also process every Unicode scalar. Keep an explicit
# interpreter bound and still require a normal return for all drivers.
STEP_LIMIT = 5_000_000_000


def support(plan, labels):
    selected = {}
    for label, record in plan["source_forms"]["support"].items():
        if any(key.replace("-", "_") in labels for key in record["used_by"]):
            name = label.rsplit("/", 1)[-1]
            if name in selected or name in labels or name in STANDARD:
                raise ValueError(f"ambiguous byte support crate {name}")
            package(label, name)
            selected[name] = label
    return selected


def outputs(folder, labels):
    """Every planned crate, including compiler support, must contribute exactly one MIR."""
    name = folder.name
    relative = folder.relative_to(WORKSPACE)
    expected = {f"library/{lib}/{lib}.rtm" for lib in STANDARD}
    expected.update(f"{label[2:]}/{lib}.rtm" for lib, label in labels.items())
    expected.update(str(relative / f"{name}.{suffix}") for suffix in ("rti", "rtc", "rtm"))
    out = WORKSPACE / "bazel-bin"
    listing = json.loads((out / relative / "frontend.json").read_bytes())
    if (not isinstance(listing, list) or not all(isinstance(f, str) for f in listing)
            or sorted(listing) != sorted(expected)):
        raise ValueError("driver interface or MIR closure differs from the release graph")
    result = {}
    for item in listing:
        file = out / item
        if file.is_symlink() or not file.is_file() or not file.stat().st_size or file.name in result:
            raise ValueError(f"invalid or ambiguous compiler output {item}")
        result[file.name] = file
    return result


def files(folder, labels):
    return {name: sha256(path.read_bytes()).hexdigest() for name, path in outputs(folder, labels).items()}


def transcript(crate, labels, compiler, seed):
    """Run a MIR main with no native implementations or proof verdict."""
    if not 0 <= seed < 2 ** 64:
        raise ValueError("expected a u64 interpreter seed")
    inputs = [path for path in outputs(crate, labels).values() if path.suffix == ".rtm"]
    with tempfile.TemporaryDirectory() as tmp:
        outcome = Path(tmp) / "outcome"
        result = subprocess.run(
            [compiler, "interpret", "--crate-name", crate.name, "--seed", str(seed),
             "--max-interpreted-steps", str(STEP_LIMIT), "--output", outcome, *inputs],
            cwd=tmp, capture_output=True, check=True, timeout=10800,
        )
        # A zero process status only says the interpreter ran. Even a fault
        # after producing all of the expected output is a failed comparison.
        if (outcome.is_symlink() or not outcome.is_file() or list(Path(tmp).iterdir()) != [outcome]):
            raise ValueError(f"unexpected interpreter files for {crate.name}")
        value = outcome.read_bytes()
        if value != b"returned 0\n":
            raise ValueError(f"{crate.name} interpreter outcome {value[:1024]!r}")
    return result


def interpret(crate, labels, compiler, expected, seed):
    result = transcript(crate, labels, compiler, seed)
    for stream in ("stdout", "stderr"):
        actual = getattr(result, stream)
        want = expected[stream]
        if actual != want:
            pos = next((i for i, (a, b) in enumerate(zip(actual, want)) if a != b), min(len(actual), len(want)))
            raise ValueError(f"{crate.name} interpreter {stream} differs at byte {pos}")
    return dict(stage="interpreted MIR", executed=True, seed=seed, result=0, native=False, step_limit=STEP_LIMIT)


def stage(crate):
    shutil.copyfile(RULE, crate / RULE.name)
    build = crate / "BUILD.bazel"
    build.write_text('load(":byte_mir.bzl", "byte_mir")\n' + build.read_text()
                     + f'byte_mir(name="frontend", crate=":{crate.name}")\n')
    return f"//{crate.relative_to(WORKSPACE)}:frontend"


def frontend(crate, closure, *, execution=None):
    label = stage(crate)
    before = tree_hash(crate)
    compiler = WORKSPACE / "build/rattle"
    digest = sha256(compiler.read_bytes()).hexdigest()
    subprocess.run(["bazel", "build", "--jobs=2", "--//bazel:rattle=//:bootstrapped", label],
                   cwd=WORKSPACE, check=True)
    artifacts = files(crate, closure)
    report = dict(stage="passed MIR", compiler=digest, inputs=before, outputs=artifacts,
                  proved=False, executed=False)
    if execution is not None:
        expected, seed = execution
        report.update(interpret(crate, closure, compiler, expected, seed))
        if files(crate, closure) != artifacts:
            raise ValueError("MIR changed during interpretation")
    if tree_hash(crate) != before or sha256(compiler.read_bytes()).hexdigest() != digest:
        raise ValueError("driver or toolchain changed during MIR checking")
    return report


def check(crate, run, selection, *, execution=None):
    _, read = completed(run, selection["command"])
    plan = read("plan.json")
    labels = selection["labels"]
    helpers = support(plan, labels)
    report = frontend(crate, {**labels, **helpers}, execution=execution)
    if support(plan, labels) != helpers:
        raise ValueError("helper changed during MIR checking")
    return report
