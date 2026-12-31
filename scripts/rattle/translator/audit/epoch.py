"""Audit actual generated Crossbeam sources, including the limit of the projection."""
import argparse
from pathlib import Path
import shutil
import subprocess
import tempfile

from dispatch import FIXTURES, instructions
from verified import ROOT, TARGET, WORKSPACE, package, report, tree_hash

UTIL = "crossbeam_utils"
EPOCH = "crossbeam_epoch"
CRATES = [UTIL, EPOCH]
RUSTC = ["rustc", "--target", TARGET, "-O", "--cap-lints=allow"]


def native(root, units, sources, *, projected, focused=False):
    root.mkdir()
    args = [*RUSTC, "-L", f"dependency={root}"]
    for name in CRATES:
        out = root / f"lib{name}.rlib"
        features = [f'--cfg=feature="{f}"' for f in units[name]["features"]]
        subprocess.run([*args, "--edition=2021", "--crate-name", name, "--crate-type=rlib",
                        "--emit=mir,link", "--out-dir", root, *features, sources[name]],
                       check=True)
        args.extend(["--extern", f"{name}={out}"])
    for client in (["reclaim"] if focused else ["epoch", "reclaim"]):
        binary = root / client
        subprocess.run([*args, "--edition=2024", "-C", "link-dead-code=yes", "--emit=mir,link",
                        "--out-dir", root, FIXTURES / (client + ".rs")], check=True)
        want = (b"tags 0 42 63 17, dropped 3\n" if client == "epoch" else
                b"reclaimed 8193 nodes exactly once\n")
        for _ in range(3):
            result = subprocess.run([binary], check=True, capture_output=True, timeout=30)
            if result.stdout != want or result.stderr:
                raise RuntimeError(result)
    print(root.name, "native client checks passed three times", flush=True)
    # Compiling this on a projection would incorrectly claim slice support.
    control = root / "slice.rs"
    control.write_text("""
use core::mem::MaybeUninit;
use crossbeam_epoch::Owned;
fn main() {
    let a = Owned::<[MaybeUninit<u32>]>::init(5);
    assert_eq!(a.len(), 5);
}
""")
    exe = root / "slice"
    result = subprocess.run([*args, "--edition=2024", control, "-o", exe], capture_output=True)
    if projected:
        if not result.returncode or b"Pointable" not in result.stderr:
            raise RuntimeError("missing rejection of a real unsized caller")
    else:
        result.check_returncode()
        subprocess.run([exe], check=True)
    if not focused:
        return {symbol: instructions(root / "epoch", symbol) for symbol in ["node_tag", "set_tag", "byte_tag"]}


def proof(episode, previous, focused):
    # The wide utils package has an independent proof blocker. This diagnostic
    # uses the narrow dependency after checking the optimized client MIR.
    with tempfile.TemporaryDirectory(prefix="epoch_check_", dir=WORKSPACE) as folder:
        trial = Path(folder) / EPOCH
        shutil.copytree(episode, trial)
        build = trial / "BUILD.bazel"
        text = build.read_text()
        if text.count(previous) != 1:
            raise RuntimeError("unexpected generated dependency")
        build.write_text(text.replace(previous, focused))
        print("Checking Rattle proof obligations in isolation", flush=True)
        build = subprocess.run(["bazel", "build", "--jobs=2", "--keep_going",
                                "//" + str(trial.relative_to(WORKSPACE))], cwd=WORKSPACE)
        if build.returncode:
            raise SystemExit(build.returncode)


def run(result, focus, prove=False):
    units = result["expected_units"]
    labels = result["labels"]
    if not all(result["libraries"][name]["layout_validated"] for name in CRATES):
        raise RuntimeError("missing layout checks")
    if any(units[UTIL][k] != focus[k] for k in ("package_id", "features", "profile")):
        raise RuntimeError("different dependency configuration")
    original = {name: Path(units[name]["source"]) for name in CRATES}
    if tree_hash(original[UTIL].parent) != focus["original_sha256"]:
        raise RuntimeError("different dependency source")
    staged = {name: package(labels[name], name) / "src/lib.rs" for name in CRATES}
    narrow = {**staged, UTIL: package(focus["label"], UTIL) / "src/lib.rs"}
    with tempfile.TemporaryDirectory() as folder:
        root = Path(folder)
        base = native(root / "baseline", units, original, projected=False)
        current = native(root / "generated", units, staged, projected=True)
        if base != current:
            raise RuntimeError(f"optimized tag instructions changed {base} vs {current}")
        print("Matching optimized Rust", base, flush=True)
        native(root / "focused", units, narrow, projected=True, focused=True)
        for name in ["crossbeam_epoch.mir", "reclaim.mir"]:
            if (root / "generated" / name).read_bytes() != (root / "focused" / name).read_bytes():
                raise RuntimeError(f"changing only the utilities dependency changed {name}")
        print("Identical optimized Rust MIR with the focused dependency", flush=True)
    if prove:
        proof(staged[EPOCH].parents[1], labels[UTIL], focus["label"])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--prove", action="store_true", help="also require a Rattle verdict for epoch")
    options = parser.parse_args()
    run(report(ROOT / "target/reach/bald", "reach"), report(ROOT / "target/focus", "focus"), options.prove)
