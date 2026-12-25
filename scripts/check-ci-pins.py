#!/usr/bin/env -S uv run --managed-python --python 3.13 --script
# /// script
# requires-python = ">=3.13"
# dependencies = ["pyyaml==6.0.2"]
# ///
"""Check that CI's jobs run on pinned tools.

GitHub's runner images cannot be pinned, so Linux jobs run in ubuntu:24.04
pinned by digest and install from one snapshot of Ubuntu's archive
(.github/actions/pinned-ubuntu). Deep validation can pull the same setup
preinstalled by digest. Only the isolated validator replay uses the bare
image without the pinned-ubuntu action. Linux jobs outside the container
must be listed below
with the reason they follow the moving runner. macOS
and Windows jobs cannot run that container; they select pinned Xcode and
Homebrew LLVM (pinned-macos) or MSVC toolset and Windows SDK
(pinned-windows) on the image instead.
"""

import re
import sys
import tomllib
from collections import Counter
from pathlib import Path

import yaml

ROOT = Path(__file__).resolve().parent.parent
IMAGE = "ubuntu:24.04@sha256:561618e2c15bf2397621dd04f96926663a3b5616c189cf7e38db7e82f5c538ea"
SETUP = "./.github/actions/pinned-ubuntu"
OTHER_SETUP = {"macos": "./.github/actions/pinned-macos", "windows": "./.github/actions/pinned-windows"}
# (workflow, job): why the job runs on the runner image itself.
UNPINNED = {
    ("aeneas.yml", "start"): "runs nothing; the shorter jobs queue after it",
    ("ci-images.yml", "publish"): "uses the host Docker daemon to build pinned images",
    ("ci-images.yml", "pull"): "times pulling the just-built digests on clean hosts",
    ("ci.yml", "duplicates"): "runs only a pinned Node and uv; no toolchain shapes its report",
    ("ci-workspace.yml", "untested"): "compares commits with gh; it builds and tests nothing",
    ("linux-acceptance.yml", "accept"): "checks existing evidence with gh, Git and Python's standard library",
    ("kani.yml", "plan"): "selects proofs using Git and Python's standard library; only the pinned jobs build and run them",
    ("kani.yml", "audit"): "checks the roadmap and catalogs with Git and Python's standard library",
    ("macho-programs.yml", "apps"): "replays links captured with Xcode 26.1, which needs a newer image than the pinned one",
    ("native-relinks.yml", "macos-26"): "needs the LLDB of Xcode 26, which the pinned image does not have",
    ("native-relinks.yml", "macos-intel"): "needs the LLDB of Xcode 26, which the pinned image does not have",
    ("ci-linux.yml", "newer-llvm"): "tests against the newest apt.llvm.org release by design",
    ("ci-source-install.yml", "install-without-llvm"): "checks installing on a stock runner",
    ("ci-source-install.yml", "install-with-llvm"): "checks installing on a stock runner",
    ("npm-package-check.yml", "packaging"): "checks the published package on stock runners",
    ("npm-release.yml", "plan"): "release automation",
    ("npm-release.yml", "build"): "builds release binaries on the runners users' systems resemble",
    ("npm-release.yml", "package"): "release automation",
    ("npm-release.yml", "attach"): "release automation",
    ("npm-release.yml", "publish"): "release automation",
    ("wasm.yml", "native-packages"): "macOS and Windows only",
    ("ci-msvc-ltcg.yml", "cross"): "pinned MSVC 14.44 has no ARM64 CRT on VS 2026; uses the image's tools, pinned SDK",
    ("ci-msvc-ltcg.yml", "run-arm64"): "only runs the images the cross job built",
    ("deep-coff-grid.yml", "arch-report"): "merges JSON shard results with Python's standard library; only the pinned grid jobs run toolchains",
    ("deep-reloc-grid.yml", "family-report"): "merges JSON shard results with Python's standard library; only the pinned grid jobs run toolchains",
}
# Matrix entries that cannot be pinned: Ubuntu's snapshot service has no ARM ports archive.
UNPINNED_RUNNERS = {"ubuntu-24.04-arm"}


def runners(job):
    """The runner labels a job can run on, expanding a simple matrix."""
    runs_on = str(job.get("runs-on", ""))
    if "${{" not in runs_on:
        return {runs_on}
    matrix = (job.get("strategy") or {}).get("matrix") or {}
    key = runs_on.split("matrix.", 1)[-1].split("}")[0].strip()
    values = set(matrix.get(key) or [])
    values |= {entry[key] for entry in matrix.get("include") or [] if key in entry}
    return values


def fuzz_matrix_problems():
    """Run every registered binary exactly once across the manual shards."""
    manifest = tomllib.loads((ROOT / "fuzz/Cargo.toml").read_text())
    workflow = yaml.safe_load((ROOT / ".github/workflows/fuzz.yml").read_text())
    shards = workflow["jobs"]["fuzz"]["strategy"]["matrix"]["include"]
    scheduled = Counter(name for shard in shards for name in shard["targets"].split())
    registered = {target["name"] for target in manifest["bin"]}
    return [f"fuzz.yml: {name} scheduled {scheduled[name]} times, expected {int(name in registered)}"
            for name in sorted(registered.union(scheduled)) if scheduled[name] != int(name in registered)]


def problems():
    found = fuzz_matrix_problems()
    dockerfile = (ROOT / ".github/ci-images/Dockerfile").read_text()
    if dockerfile.splitlines()[0] != f"FROM {IMAGE} AS base":
        found.append(f"CI images must start from {IMAGE}")
    deep_setup = "./.github/actions/deep-validation"
    deep_steps = yaml.safe_load((ROOT / deep_setup / "action.yml").read_text())["runs"]["steps"]
    if not any(step.get("uses") == SETUP for step in deep_steps):
        found.append(f"{deep_setup} lacks {SETUP} for bootstrap runs")
    for path in sorted((ROOT / ".github" / "workflows").glob("*.yml")):
        jobs = (yaml.safe_load(path.read_text()) or {}).get("jobs") or {}
        for name, job in jobs.items():
            labels = runners(job)
            linux = {label for label in labels if label.startswith("ubuntu")}
            where = f"{path.name}: job {name}"
            container = job.get("container")
            uses = [step.get("uses", "") for step in job.get("steps", [])]
            if (path.name, name) in UNPINNED:
                continue
            for system, setup in OTHER_SETUP.items():
                if any(label.startswith(system) for label in labels) and setup not in uses:
                    found.append(f"{where} runs on {system} without {setup}")
            if not linux:
                continue
            if isinstance(container, str):
                container = {"image": container}
            if container is None:
                if linux - UNPINNED_RUNNERS:
                    found.append(f"{where} runs on {sorted(linux)} outside the pinned container; "
                                 "pin it or list it in UNPINNED with a reason")
                continue
            image = str(container.get("image", ""))
            if path.name == "deep-validation.yml":
                # Check both alternatives. A pinned bootstrap alone would also
                # satisfy the substring check for the runner matrices below.
                choices = re.findall(r"'([^']+)'", image)
                if (len(choices) != 3 or choices[:2] != ["kevinheavey/bald", IMAGE]
                        or not re.fullmatch(r"ghcr\.io/kevinheavey/bald-ci-validation@sha256:[a-f0-9]{64}", choices[2])):
                    found.append(f"{where} must pin the validation and bootstrap images by digest")
            elif IMAGE not in image:
                found.append(f"{where} uses container {image!r}, not {IMAGE}")
            options = str(container.get("options", ""))
            if "--init" not in options:
                found.append(f"{where} lacks --init: GitHub's PID 1 there reaps no orphans")
            if "--ulimit core=0" not in options:
                found.append(f"{where} lacks --ulimit core=0: every crash would dump a core")
            if "-v /tmp:/tmp" not in options:
                found.append(f"{where} lacks -v /tmp:/tmp: test-all.sh refuses an OverlayFS /tmp")
            if ((job.get("defaults") or {}).get("run") or {}).get("shell") != "bash":
                found.append(f"{where} lacks defaults.run.shell bash: container steps default to sh")
            if (path.name, name) == ("validator-smoke.yml", "replay"):
                # Replay must work without a source checkout or installed toolchain.
                if any(action and not action.startswith("actions/download-artifact@") for action in uses):
                    found.append(f"{where} may only download the replay artifact and run it in the bare image")
            else:
                required = deep_setup if path.name == "deep-validation.yml" else SETUP
                if required not in uses:
                    found.append(f"{where} runs in the container without {required}")
    return found


def main():
    found = problems()
    for problem in found:
        print(f"check-ci-pins: {problem}", file=sys.stderr)
    return 1 if found else 0


if __name__ == "__main__":
    sys.exit(main())
