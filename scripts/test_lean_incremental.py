"""Functional tests with the repository's pinned Lean on temporary Git trees."""

import os
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
import tempfile
import unittest

SCRIPTS = Path(__file__).resolve().parent
COMMAND = "scripts/check-lean-incremental.py"


class Incremental(unittest.TestCase):
    def setUp(self):
        tmp = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.root = tmp / "repo"
        self.sources = self.root / "verification"
        self.sources.mkdir(parents=True)
        (self.root / "scripts").mkdir()
        for file in [COMMAND, "scripts/check-integration-tree.sh", "scripts/check-lean-version.sh",
                     "scripts/compile-lean.py", "lean-toolchain"]:
            shutil.copy2(SCRIPTS.parent / file, self.root / file)
        self.log = tmp / "calls"
        self.cache = tmp / "cache"
        self.env = dict(os.environ, PATH=f"{tmp}:{os.environ['PATH']}", REAL_LEAN=shutil.which("lean"),
                        CALLS=str(self.log), BALD_LEAN_MODULES=str(self.cache), LEAN_PATH=str(tmp / "stale"))
        proxy = tmp / "lean"
        proxy.write_text("""#!/bin/bash
if [[ $1 == -DwarningAsError=true ]]; then
    echo "${!#}" >> "$CALLS"
    if [[ -n $RESTAGE ]]; then
        echo '-- newer' >> "$RESTAGE"
        git -C "$REPO" add "$RESTAGE"
    fi
fi
exec "$REAL_LEAN" "$@"
""")
        proxy.chmod(0o755)
        self.git("init", "-q")
        self.write("Base", "def n := 1")
        self.write("Left", "import Base\ndef x := n")
        self.write("Other", "def y := 2")
        self.write("Join", "import Left\nimport Other\ndef z := x + y")
        self.write("Tip", "import Join\nexample : z = 3 := rfl")
        self.write("Unused", "import Base")
        self.commit()

    def git(self, *args):
        subprocess.run(["git", *args], cwd=self.root, check=True)

    def commit(self):
        self.git("add", ".")
        self.git("-c", "user.name=Test", "-c", "user.email=test@example.org", "commit", "-qm", "fixture")

    def write(self, name, text):
        (self.sources / f"{name}.lean").write_text(text + "\n")

    def check(self, error=None):
        self.log.write_text("")
        result = subprocess.run([sys.executable, COMMAND], cwd=self.root, env=self.env, text=True,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        self.output = result.stdout
        if error is None:
            self.assertEqual(result.returncode, 0, result.stdout)
        else:
            self.assertNotEqual(result.returncode, 0, result.stdout)
            self.assertIn(error, result.stdout)
        return sorted(Path(line).stem for line in self.log.read_text().splitlines())

    def test_warm_cache_and_broken_consumer(self):
        self.write("Left", "import Base\ndef x := n + 0")
        self.git("add", ".")
        stale = Path(self.env["LEAN_PATH"])
        stale.mkdir()
        subprocess.run([sys.executable, "../scripts/compile-lean.py", "--deps", "Tip"],
                       cwd=self.sources, env=self.env, check=True)
        self.assertEqual(self.check(), ["Join", "Left", "Tip"])
        self.write("Left", "import Base\ndef x := n + 1")
        self.git("add", ".")
        self.assertEqual(self.check("Tip.lean:"), ["Join", "Left", "Tip"])

    def test_import_replacement_and_cache_exclusion(self):
        self.write("New", "import Base\n#eval n")
        self.write("Left", "import New\ndef x := n")
        self.commit()
        self.write("Left", "import New\ndef x := n + 0")
        self.git("add", ".")
        self.assertEqual(self.check(), ["Base", "Join", "Left", "New", "Other", "Tip"])
        self.assertEqual(self.check(), ["Join", "Left", "New", "Tip"])
        self.write("Left", "import Other\ndef x := y - 1")
        self.git("add", ".")
        self.assertEqual(self.check(), ["Join", "Left", "Tip"])

    def test_invalid_inputs(self):
        self.check("no staged changes")
        self.write("Extra", "import Tip")
        self.check("Untracked")
        self.git("add", ".")
        self.write("Extra", "import Left")
        self.check("unstaged")
        self.write("Extra", "import Missing")
        self.git("add", ".")
        self.check("missing or external module Missing")
        self.write("Extra", "import Extra")
        self.git("add", ".")
        self.check("cycle")
        self.write("Extra", "import Left Other")
        self.git("add", ".")
        self.check("Extra.lean:")
        self.write("Extra", "import Left import Other")
        self.git("add", ".")
        self.check("unsupported imports")
        self.git("rm", "-q", "verification/Base.lean")
        self.check("unsupported staged change D")

    def test_changed_prerequisite_since_cache_fill(self):
        self.write("Extra", "import Left\nexample : x = 1 := rfl")
        self.git("add", ".")
        self.assertEqual(self.check(), ["Base", "Extra", "Left"])
        self.write("Base", "def n := 2")
        self.commit()
        self.write("Extra", "import Left\nexample : x = 1 := rfl -- stale?")
        self.git("add", ".")
        self.assertEqual(self.check("Extra.lean:"), ["Base", "Extra", "Left"])

    def test_mixed_and_pin(self):
        self.write("Extra", "import Base")
        (self.root / "lean-toolchain").write_text("leanprover/lean4:v0.0.0\n")
        self.git("add", ".")
        self.check("unsupported staged change")

    def test_stale_index(self):
        self.write("Extra", "def a := 1")
        self.git("add", ".")
        self.env.update(REPO=str(self.root), RESTAGE=str(self.sources / "Extra.lean"))
        self.check("staged inputs changed")

    def test_generated_imports(self):
        self.write("DriverEagerPopulation", "import Tip\nimport DriverEagerPopulationMir")
        self.commit()
        self.write("Left", "import Base\ndef x := n + 0")
        self.git("add", ".")
        stale = Path(self.env["LEAN_PATH"])
        stale.mkdir()
        (stale / "DriverEagerPopulationMir.olean").touch()
        self.env.update(BALD_MIR_DIR=str(stale), CARGO_PROFILE_DEV_OVERFLOW_CHECKS="unsupported")
        self.assertEqual(self.check("python3 verification/driver_eager_population.py"), [])
        self.write("DriverEagerPopulationMir", "def stale := 0")
        self.check("Untracked")
        self.git("add", ".")
        self.check("do not stage generated sources")

    def test_generated_reverse_edge_and_unknown_consumer(self):
        self.write("DriverEagerPopulationTypes", "def nTypes := 0")
        self.git("add", ".")
        self.assertEqual(self.check("DriverEagerPopulation needs DriverEagerPopulationMir"), [])
        self.write("NewConsumer", "import DriverCommandInitSlashMir")
        self.git("add", ".")
        self.assertEqual(self.check("both fresh generated outputs: NewConsumer"), [])
        self.write("NewConsumer", "import UnknownMir")
        self.git("add", ".")
        self.check("missing or external module UnknownMir")

    def test_system_link_generated_closure(self):
        # Stage the actual roots as additions, leaving their bytes unchanged.
        roots = {"SystemLink" + part + "Proofs" for part in ("Prepare", "Live", "Select")}
        runpy.run_path(str(SCRIPTS.parent / COMMAND))["snapshot"]("HEAD", self.sources)
        for name in roots:
            (self.sources / f"{name}.lean").rename(self.root.parent / name)
        self.commit()
        for name in roots:
            (self.root.parent / name).rename(self.sources / f"{name}.lean")
        self.git("add", ".")
        self.assertEqual(self.check("DriverCommandInit needs DriverCommandInitMir"), [])
        self.assertIn("DriverEagerPopulation needs DriverEagerPopulationMir", self.output)
        self.assertIn('python3 verification/driver_command_init.py "$HOME/aeneas"', self.output)
        self.assertIn("python3 verification/driver_eager_population.py", self.output)
        self.assertIn("both dev overflow/debug modes (true and false)", self.output)
        self.assertIn("compile-lean.py --deps ArgumentStageMain", self.output)
        self.assertNotIn("Also verify these consumers", self.output)

    def test_real_elf_graph(self):
        names = ["PresentDefinitions", "PresentDefinitionImages", "PresentDefinitionJumps"]
        for name in names:
            shutil.copy(SCRIPTS.parent / "verification" / f"{name}.lean", self.sources)
        self.commit()
        with (self.sources / "PresentDefinitionImages.lean").open("a") as file:
            print("\n-- staged edit in fixture", file=file)
        self.git("add", ".")
        self.assertEqual(self.check(), sorted(names))
        self.assertEqual(self.check(), sorted(names[1:]))


if __name__ == "__main__":
    unittest.main()
