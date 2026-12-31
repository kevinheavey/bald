"""WorkingFileGuard must remain tied to the calling thread."""
import json
from pathlib import Path
import subprocess
import tempfile

import native_release
from research import bazel
from verified import ROOT, TARGET, WORKSPACE, tree_hash


def client(bound):
    return ("use bald_output_stage::cleanup::WorkingFileGuard;\n"
            f"fn need<T: {bound}>() {{}}\n"
            "fn main() { need::<usize>(); need::<WorkingFileGuard>(); }\n")


def rust(artifacts):
    library, = [path for path, item in artifacts.items() if native_release.target_rlib(path)
                and item["target"]["name"] == "bald_output_stage"]
    with tempfile.TemporaryDirectory() as out:
        for bound, reason in [("Send", "sent"), ("Sync", "shared")]:
            command = ["rustc", "--edition=2024", "--target", TARGET, "--emit=metadata", "--out-dir", out,
                       "--extern", f"bald_output_stage={library}", "--error-format=json"]
            for folder in sorted({path.parent for path in artifacts}):
                command.extend(["-L", f"dependency={folder}"])
            result = subprocess.run([*command, "-"], cwd=ROOT.parents[2], capture_output=True,
                                    text=True, input=client(bound))
            errors = [d for line in result.stderr.splitlines() if (d := json.loads(line))["level"] == "error"
                      and not d["message"].startswith("aborting due to")]
            if (result.returncode != 1 or len(errors) != 1 or errors[0].get("code", {}).get("code") != "E0277"
                    or f"cannot be {reason} between threads safely" not in errors[0]["message"]
                    or "WorkingFileGuard" not in errors[0]["rendered"]):
                raise ValueError(f"review Rust guard ownership for {bound}: {result.stderr[:500]}")


def rattle(label):
    with tempfile.TemporaryDirectory(dir=WORKSPACE, prefix="guard_checks_") as tmp:
        for bound in ("Send", "Sync"):
            folder = Path(tmp) / bound.lower()
            (folder / "src").mkdir(parents=True)
            (folder / "src/main.rs").write_text(client(bound))
            (folder / "BUILD.bazel").write_text(
                'load("//bazel:rules.bzl", "rattle_binary")\n'
                'rattle_binary(name="test_guard", crate_edition="2024", const_eval=True, debug_assertions=False,\n'
                f'    proved=False, fallback=False, o3=True, cc_deps=[], deps=["//library/std", "{label}"])\n')
            stamp = tree_hash(folder)
            target = f"{folder.parent.name}/{folder.name}"
            result = bazel(f"//{target}:test_guard", check=False)
            errors = [s for s in result.stderr.splitlines() if s.startswith("error:")]
            want = f"error: `WorkingFileGuard` doesn't implement `{bound}`"
            if (stamp != tree_hash(folder) or result.returncode != 1 or errors != [want]
                    or result.stderr.splitlines().count("found 1 error") != 1
                    or (WORKSPACE / "bazel-bin" / target / "test_guard").exists()):
                raise ValueError(f"review Rattle guard ownership for {bound}: {result.stderr[-1100:]}")
