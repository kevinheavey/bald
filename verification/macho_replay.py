"""Run the archived Mach-O proofs from a checkout containing the original commits."""

from pathlib import Path
import runpy
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
replay = runpy.run_path(str(ROOT / "scripts/kani-mutations.py"))


def archived(revision, crate, module="lib"):
    path = f"crates/bald-macho-{crate}/src/{module}.rs"
    return subprocess.check_output(["git", "show", f"{revision}:{path}"], cwd=ROOT, text=True)


def verify(fixture, fix, extract, harness, assertion, covers):
    """Check the same property against the production source at a fix and its parent."""
    if replay["installed_version"]() != replay["KANI_VERSION"]:
        raise SystemExit(f"Expected Kani {replay['KANI_VERSION']}")
    case = replay["Case"](fix[:10], Path("src/archive.rs"), Path("src/lib.rs"), harness,
                          fix, fix + "^", assertion, covers)
    # Different crate and target directories guarantee a new compilation
    # even if the two snapshots have identical sizes and timestamps.
    for revision in (fix, fix + "^"):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "src").mkdir()
            (root / "Cargo.toml").write_text(
                '[package]\nname="macho-replay"\nversion="0.0.0"\nedition="2024"\n\n[workspace]\n'
            )
            (root / case.source).write_text(extract(revision))
            (root / case.proof).write_text(Path(fixture).with_suffix(".rs").read_text())
            env = replay["kani_environment"]()
            env["CARGO_TARGET_DIR"] = str(root / "target")
            print(f"Checking {harness} at {revision}", flush=True)
            result = subprocess.run(
                ["cargo", "kani", "--lib", "--exact", "--harness", harness, "--output-format", "terse"],
                cwd=root, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
            )
            print(result.stdout, end="", flush=True)
            if revision == fix:
                valid = replay["baseline"](result.returncode, result.stdout, covers)
            else:
                valid = replay["caught"](case, result.returncode, result.stdout)
            if not valid:
                raise SystemExit(f"Unexpected Kani result at {revision}")
    print(f"Verified {case.name} and caught its parent at {assertion!r}.")


if __name__ == "__main__":
    for name in ("macho_plan_replay.py", "macho_overlay_replay.py"):
        runpy.run_path(str(Path(__file__).with_name(name)), run_name="__main__")
