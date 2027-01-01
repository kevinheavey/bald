"""Replay the locked zlib-rs tests against stock Rattle's test harness."""
import argparse
import json
from pathlib import Path
import resource
import tempfile

from measure import digest
from research import bazel
from verified import WORKSPACE, tree_hash
import zlib_cargo as cargo
import zlib_release as release
import zlib_replay as replay
import zlib_test_source as source


def build(root, suite):
    stamp = tree_hash(root)
    label = f"//{root.name}/zlib_rs"
    result = bazel(label, check=False)
    if not result.returncode:
        raise ValueError("review newly available proofs")
    evidence = release.check_diagnostics(label, result.stderr, replay=True)
    print(json.dumps(dict(verdict=False, library_and_tests=evidence), sort_keys=True), flush=True)
    bazel(suite)
    app = WORKSPACE / "bazel-bin" / root.name / "zlib_rs/suite_harness"
    if (tree_hash(root) != stamp or not app.with_suffix(".unproved").is_file()
            or app.with_suffix(".verdict").exists() or digest(app) != digest(app.with_suffix(".unproved"))):
        raise ValueError("wrong Rattle test executable")
    print("unproved harness", digest(app), flush=True)
    return app


def run(report):
    selection = release.selected(report)
    label, original, item = selection
    _, control = release.check_inputs(*selection)
    edit, = [x for x in item["transformations"] if x["rule"] == "packed checksum codec"]
    if edit["host"].get("guarded") != ["fold", "fold_copy"]:
        raise ValueError("regenerate the translation with the native fold entry checks")
    print("release unit", label, flush=True)
    # Three intentional traps should not create large core dumps.
    resource.setrlimit(resource.RLIMIT_CORE, (0, resource.getrlimit(resource.RLIMIT_CORE)[1]))
    stamp = tree_hash(source.CASE)
    with (tempfile.TemporaryDirectory() as d,
          tempfile.TemporaryDirectory(dir=WORKSPACE, prefix="zlib_suite_") as b):
        work, root = Path(d), Path(b)
        tests, quickcheck = cargo.reference(work, original, control)
        suite = source.stage(root, control.parent, quickcheck)
        app = build(root, suite)
        before = tree_hash(root), digest(app)
        replay.exercise(app, work / "traces", tests)
        if (before != (tree_hash(root), digest(app)) or stamp != tree_hash(source.CASE)
                or release.selected(report) != selection or release.inputs(report) != (label, control)):
            raise ValueError("test inputs changed")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("report", type=Path, help="release reach or standalone zlib-rs probe")
    run(parser.parse_args().report.resolve(strict=True))
