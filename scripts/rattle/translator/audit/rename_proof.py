"""Require each broken path implementation to fail for the expected reason."""
from pathlib import Path
import shutil
import tempfile

from research import bazel
from verified import WORKSPACE, package, tree_hash

CONTROLS = [
    ("heap", "src/lib.rt", "long.push(0);", "long.push(1);"),
    ("stack", "src/lib.rt", "tail[0] = 0;", "tail[0] = 1;"),
    ("size", "src/lib.rt", "old.len() >= PATH_MAX", "old.len() > PATH_MAX"),
    ("nul", "src/nul.rt", "path.contains(&0)", "path.contains(&1)"),
    ("either", "src/lib.rt", "present(old) || nul::present(new)", "present(old) && nul::present(new)"),
]


# A generic compiler failure is not a successful negative control. Check both
# the target of the failed Bazel action and the goal or proof term it rejected.
FAILURES = {
    "heap": ("src/lib.rt", "goal returns-clause-content,", "path.now ++ [ 0 ]"),
    "stack": ("proofs/Lib.antt", "grind only (prefix_zero", "terminated-ensures-content"),
    "size": ("src/lib.rt", "goal terminated-requires-clause-bound,", "length path.now < 4096"),
    "nul": ("proofs/Lib.antt", "expected type `false ≡ true`", "nat_cmp x 0", ".eq x 1"),
    "either": ("src/lib.rt", "goal rename-rc-requires-clause-string_1,",
               "goal rename-rc-requires-clause-string_2,"),
}


def rejection(name, target, diagnostic):
    path, *reasons = FAILURES[name]
    count = 2 if name == "nul" else 1
    where = f"  --> {target[2:]}/{path}:"
    expected = [
        f"Checking the theorem of {target}:rt_rename failed:",
        "error executing RattleTheorem command",
        f"found {count} error" + ("s" if count > 1 else ""),
        *reasons,
    ]
    if (diagnostic.count("\nerror: ") != count or diagnostic.count(where) != count
            or any(reason not in diagnostic for reason in expected)):
        raise ValueError(f"unexpected proof failure for {name}\n{diagnostic[-3200:]}")


def controls(label):
    directory = package(label, "rt_rename")
    tested = []
    with tempfile.TemporaryDirectory(dir=WORKSPACE, prefix="rename_contract_") as tmp:
        parent = Path(tmp)
        for name, relative, original, wrong in CONTROLS:
            root = parent / name / "rt_rename"
            shutil.copytree(directory, root)
            path = root / relative
            text = path.read_text()
            if text.count(original) != 1:
                raise ValueError(f"review {name} path control")
            path.write_text(text.replace(original, wrong))
            stamp = tree_hash(root)
            target = f"//{parent.name}/{name}/rt_rename"
            result = bazel(target, check=False)
            theorem = WORKSPACE / "bazel-bin" / parent.name / name / "rt_rename/rt_rename.theorem"
            if tree_hash(root) != stamp or result.returncode != 1 or theorem.exists():
                raise ValueError(f"expected a failed proof for {name}")
            rejection(name, target, result.stderr)
            tested.append(name)
    return tested
