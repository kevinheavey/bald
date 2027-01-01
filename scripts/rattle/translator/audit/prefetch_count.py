"""Test the candidate-count fix in isolation from the linker baseline."""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

from measure import digest
from native_release import cargo_artifacts
import parallel_write as clients
import prefetch
import prefetch_pdb as pdb
from verified import ROOT, TARGET, tree_hash

REPO = ROOT.parents[2]
PATCH = prefetch.ASSETS / "check-count.patch"
BEFORE = {
    "bald-pdb-index/src/index.rs": "596baf812c868d8cf807f8900610303cc1510044c3ae40d547339da50d8c106d",
    "bald-pdb-dbi/src/lib.rs": "f6ac650118cdfab4dadd33020cad0ede5faf0d6a9526eb52a9ad88e451b24d0e",
    "bald-pe-pdb/src/lib.rs": "00d1e98c84f8613f05c32616a4743e70511178463ea811d47915685a8805f50f",
}
AFTER = {
    "bald-pdb-index/src/index.rs": "f02d421eae3524133cbadac43f08474d333df04dc52830a8118328c471c5b45a",
    "bald-pdb-dbi/src/lib.rs": "c3d45e1d3cc58d0c29664754ab3ca82e84c6126366d410946a63621444d38ba8",
    "bald-pe-pdb/src/lib.rs": "ad9bd62d130de34d7d10dbe33f43886f06efaaa8ae0d2597d8628b2b6962a5ea",
}


def check(root, expected):
    if (digest(PATCH) != "c149d40219e0f2cf064c91473ce948c94d78b580a338221ca465300e61af99e7"
            or any(digest(root / "crates" / name) != stamp for name, stamp in expected.items())):
        raise ValueError("review the PDB count patch or its source files")


def stage(folder):
    check(REPO, BEFORE)
    for name in ("Cargo.toml", "Cargo.lock", "rust-toolchain.toml", ".cargo/config.toml", "scripts/link-ordered.sh"):
        dest = folder / name
        dest.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(REPO / name, dest)
    for name in ("crates", "third-party"):
        shutil.copytree(REPO / name, folder / name, symlinks=True, ignore=shutil.ignore_patterns("target", ".git"))
    check(folder, BEFORE)
    subprocess.run(["git", "apply", "--whitespace=error", PATCH], cwd=folder, check=True)
    check(folder, AFTER)


def release(folder, env):
    # Request the original linker's exact feature union in the private
    # workspace. Only the paths and the reviewed index source change.
    expected = clients.selected_units({"pdb_first": "bald_pdb_index"})["pdb_first"]
    for unit in expected.values():
        unit["package_id"] = unit["package_id"].replace("path+" + REPO.as_uri() + "/", "path+" + folder.as_uri() + "/")
    expected["bald_pdb_index"]["original_sha256"] = tree_hash(folder / "crates/bald-pdb-index/src")
    command = ["cargo", "build", "--offline", "--locked", "--manifest-path", folder / "Cargo.toml",
               "--release", "--lib", "--target", TARGET, "--message-format=json-render-diagnostics",
               "-p", "bald-pdb-index", "-p", "bald-binary-read", "--features", "bytemuck/avx512_simd"]
    args, _, _ = cargo_artifacts(command, ["bald_pdb_index", "bald_par", "rayon"], expected, env=env)
    image = folder / "direct"
    subprocess.run([*args, "--crate-name=pdb_first", pdb.DIRECT, "-o", image], check=True)
    run = subprocess.run([image], capture_output=True, timeout=120)
    if run.returncode or run.stdout != clients.CASES["pdb_first"][0] or run.stderr:
        raise ValueError(run)
    symbol = pdb.SYMBOL.replace("::first_occurrences::", "::try_first_occurrences::")
    pdb.schedule(*prefetch.instructions(image, symbol))


def audit():
    with tempfile.TemporaryDirectory() as tmp:
        folder = Path(tmp).resolve()
        stage(folder)
        env = dict(os.environ, CARGO_TARGET_DIR=str(folder / "target"))
        packages = [arg for path in BEFORE for arg in ("-p", path.split("/")[0])]
        tests = subprocess.check_output(["cargo", "test", "--offline", "--locked", *packages],
                                        cwd=folder, env=env, text=True)
        if tests.count("test index::tests::candidate_positions_leave_the_empty_owner_free ... ok") != 1:
            raise ValueError("missing candidate boundary test")
        release(folder, env)
        check(folder, AFTER)
        check(REPO, BEFORE)
        print("isolated PDB count check passed, all three crates tested, four inline hints")


if __name__ == "__main__":
    audit()
