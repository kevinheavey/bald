"""Bind a driver's stock MIR files to the exact release labels used by its Rust control."""

from hashlib import sha256
import json
from pathlib import Path
import shutil
import subprocess

from verified import WORKSPACE, completed, package, tree_hash

RULE = Path(__file__).with_suffix(".bzl")
STANDARD = ("core", "os", "access", "heap", "global", "alloc", "std")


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


def files(folder, labels):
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
        result[file.name] = sha256(file.read_bytes()).hexdigest()
    return result


def stage(crate):
    shutil.copyfile(RULE, crate / RULE.name)
    build = crate / "BUILD.bazel"
    build.write_text('load(":byte_mir.bzl", "byte_mir")\n' + build.read_text()
                     + f'byte_mir(name="frontend", crate=":{crate.name}")\n')
    return f"//{crate.relative_to(WORKSPACE)}:frontend"


def check(crate, run, selection):
    _, read = completed(run, selection["command"])
    plan = read("plan.json")
    labels = selection["labels"]
    helpers = support(plan, labels)
    label = stage(crate)
    before = tree_hash(crate)
    compiler = WORKSPACE / "build/rattle"
    digest = sha256(compiler.read_bytes()).hexdigest()
    subprocess.run(["bazel", "build", "--jobs=2", "--//bazel:rattle=//:bootstrapped", label],
                   cwd=WORKSPACE, check=True)
    artifacts = files(crate, {**labels, **helpers})
    if (tree_hash(crate) != before or sha256(compiler.read_bytes()).hexdigest() != digest
            or support(plan, labels) != helpers):
        raise ValueError("driver or toolchain changed during MIR checking")
    return dict(stage="passed MIR", compiler=digest, inputs=before, outputs=artifacts,
                proved=False, executed=False)
