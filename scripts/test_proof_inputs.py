"""Exercise proof-inputs against real staged trees and a small Lean stand-in."""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest


HELPER = Path(__file__).with_name("proof-inputs.py").resolve()


class ProofInputs(unittest.TestCase):
    def setUp(self):
        root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.repo = root / "repo"
        self.repo.mkdir()
        self.record = root / "batch.json"
        self.lean = root / "bin/lean"
        self.lean.parent.mkdir()
        self.lean.write_text('''#!/bin/sh
prefix=$(dirname "$(dirname "$0")")
case $1 in
--version) echo "Lean (version 4.36.0, test)" ;;
--print-prefix) echo "$prefix" ;;
--src-deps)
    echo "$prefix/src/lean/Init.lean"
    sed -n "s/^import \\([A-Za-z]*\\)$/\\1/p" "$2" | while read -r name; do
        case $name in
        Std) echo "$prefix/src/lean/Std.lean" ;;
        *) echo "$LEAN_SRC_PATH/$name.lean" ;;
        esac
    done ;;
*) exit 1 ;;
esac
''')
        self.lean.chmod(0o755)
        self.env = {"PATH": f"{root}/bin:{os.environ['PATH']}", "SECRET_TOKEN": "never-print-me"}
        self.git("init", "-q")
        self.write("scripts/compile-lean.py", 'OPTIONS = ["-DwarningAsError=true"]')
        self.write("scripts/check-lean-version.sh", "lean --version")
        self.write("lean-toolchain", "leanprover/lean4:v4.36.0")
        self.write("verification/Root.lean", "import Middle\nimport Std")
        self.write("verification/Middle.lean", "import Leaf")
        self.write("verification/Leaf.lean", "def x := 1")
        self.git("add", ".")
        self.git("-c", "user.name=Test", "-c", "user.email=test@example.org", "commit", "-qm", "pin")
        self.pin = self.git("rev-parse", "HEAD")
        self.record.write_text(self.invoke(0, "record", self.pin, "Root"))

    def git(self, *args):
        return subprocess.check_output(["git", *args], cwd=self.repo, text=True).strip()

    def write(self, name, data):
        path = self.repo / name
        path.parent.mkdir(exist_ok=True, parents=True)
        path.write_text(data + "\n")

    def invoke(self, status, *args, **extra):
        proc = subprocess.run([sys.executable, HELPER, *args], cwd=self.repo, text=True,
                              env=self.env | extra, capture_output=True)
        for secret in ("SECRET_TOKEN", "never-print-me", "second-secret"):
            self.assertNotIn(secret, proc.stdout + proc.stderr)
        self.assertEqual(proc.returncode, status, proc.stdout + proc.stderr)
        return proc.stdout

    def compare(self, status, module="Root", **extra):
        return self.invoke(status, "compare", self.record, module, **extra)

    def test_group_shares_scans_but_keeps_independent_closures(self):
        self.lean.write_text(self.lean.read_text().replace(
            'case $1 in', 'echo "$@" >> "$prefix/calls"\ncase $1 in'))
        self.record.write_text(self.invoke(0, "record", self.pin, "Root"))
        other = self.record.with_name("other.json")
        other.write_text(self.invoke(0, "record", self.pin, "Middle", "Leaf"))
        calls = self.record.with_name("calls")
        calls.write_text("")
        checks = ("compare-group", "--check", self.record, "Root", "--check", other, "Middle", "Leaf")
        self.assertEqual(self.invoke(0, *checks).count("Standalone inputs match"), 2)
        self.assertCountEqual(calls.read_text().splitlines(), [
            "--version", "--print-prefix", "--src-deps Root.lean",
            "--src-deps Middle.lean", "--src-deps Leaf.lean"])
        self.write("verification/Root.lean", "import Leaf")
        self.git("add", ".")
        report = self.invoke(1, *checks)
        self.assertIn("verification/Middle.lean", report)
        self.assertEqual(report.count("Standalone inputs match"), 1)
        self.write("verification/Leaf.lean", "def x := 2")
        self.git("add", ".")
        self.assertEqual(self.invoke(1, *checks).count("verification/Leaf.lean"), 2)

    def test_group_pinned_blobs_are_scoped_to_the_tree(self):
        self.write("verification/Leaf.lean", "def x := 2")
        self.git("add", ".")
        self.git("-c", "user.name=Test", "-c", "user.email=test@example.org", "commit", "-qm", "next")
        next_pin = self.git("rev-parse", "HEAD")
        other = self.record.with_name("next.json")
        other.write_text(self.invoke(0, "record", next_pin, "Root"))
        report = self.invoke(1, "compare-group", "--check", self.record, "Root", "--check", other, "Root")
        self.assertIn(self.pin, report)
        self.assertIn(next_pin, report)
        self.assertEqual(report.count("Standalone inputs match"), 1)
        self.assertIn("verification/Leaf.lean", report)

    def test_group_errors_do_not_hide_other_results(self):
        bad = self.record.with_name("bad.json")
        bad.write_text("{")
        report = self.invoke(2, "compare-group", "--check", self.record, "Middle",
                             "--check", bad, "Root", "--check", self.record, "Root")
        self.assertIn("roots", report)
        self.assertIn("Cannot read inputs", report)
        self.assertEqual(report.count("Standalone inputs match"), 1)
        self.invoke(2, "compare-group")
        self.invoke(2, "compare-group", "--check", self.record)
        self.invoke(2, "compare-group", "--check", self.record, "Root", LEAN_PATH="second-secret")

    def test_group_rejects_movement_before_publishing_matches(self):
        library = self.lean.parents[1] / "lib/lean/libleanshared.so"
        library.parent.mkdir(parents=True)
        library.write_text("original")
        for command in ('echo changed >> "$prefix/lib/lean/libleanshared.so"',
                        'echo changed >> Leaf.lean', 'echo changed >> "$prefix/batch.json"',
                        'echo changed > Other.lean && git add Other.lean'):
            with self.subTest(command=command):
                script = self.lean.read_text()
                hook = f'if [ "$2" = Root.lean ] && [ -f "$prefix/move" ]; then {command}; fi'
                self.lean.write_text(script.replace('--src-deps)', '--src-deps)\n' + hook))
                leaf = self.record.with_name("leaf.json")
                leaf.write_text(self.invoke(0, "record", self.pin, "Leaf"))
                self.record.write_text(self.invoke(0, "record", self.pin, "Root"))
                trigger = self.record.with_name("move")
                trigger.touch()
                report = self.invoke(2, "compare-group", "--check", leaf, "Leaf",
                                     "--check", self.record, "Root")
                self.assertNotIn("Standalone inputs match", report)
                trigger.unlink()
                self.lean.write_text(script)
                self.git("restore", "verification/Leaf.lean")

    def test_staged_closure(self):
        self.assertEqual(self.record.read_text(), self.invoke(0, "record", self.pin, "Root"))
        self.write("verification/Other.lean", "irrelevant")
        self.compare(2)
        self.git("add", ".")
        self.compare(0)
        self.invoke(2, "record", self.pin, "Root")
        self.write("verification/Leaf.lean", "def x := 2")
        self.compare(2)
        self.git("add", ".")
        self.assertIn("verification/Leaf.lean", self.compare(1))

    def test_tools_and_environment(self):
        self.assertIn("environment", self.compare(1, SECRET_TOKEN="second-secret"))
        self.assertIn("roots", self.compare(1, "Middle"))
        library = self.lean.parents[1] / "lib/lean/libleanshared.so"
        library.parent.mkdir(parents=True)
        library.write_text("changed")
        self.assertIn("lean_libraries", self.compare(1))
        self.lean.write_text(self.lean.read_text() + "\n# changed")
        self.assertIn("lean", self.compare(1))
        self.write("scripts/compile-lean.py", 'OPTIONS = ["-DwarningAsError=true"]\n# changed')
        self.git("add", ".")
        self.assertIn("scripts/compile-lean.py", self.compare(1))
        self.write("scripts/compile-lean.py", "OPTIONS = []")
        self.git("add", ".")
        self.compare(2)
        self.git("restore", "--source=HEAD", "--staged", "--worktree", "scripts")
        self.write("lean-toolchain", "leanprover/lean4:v4.35.0")
        self.git("add", ".")
        self.compare(2)

    def test_unsupported(self):
        for name in ("aeneas/Foo", "../Foo", "Foo.Bar", "--exe", "Missing"):
            self.compare(2, name)
        for key in ("LEAN_PATH", "BALD_LEAN_MODULES", "BALD_LEAN_OBJECTS"):
            self.compare(2, **{key: "second-secret"})
        for source in ("import Aeneas", "import Foo.Bar", "import Root", "import Missing",
                       "public import Leaf", "import Leaf Other", "import\nLeaf",
                       "run_cmd do pure ()", 'def x := include_str "extra"', "#eval 1"):
            with self.subTest(source=source):
                self.write("verification/Middle.lean", source)
                self.git("add", ".")
                self.compare(2)

    def test_dependency_disagreement(self):
        self.lean.write_text(self.lean.read_text().replace(
            '--src-deps)', '--src-deps) echo "$LEAN_SRC_PATH/Invisible.lean"'))
        self.compare(2)

    def test_failed_header_is_not_cached_by_later_roots(self):
        hook = 'if [ "$2" = Leaf.lean ]; then echo "$LEAN_SRC_PATH/Unexpected.lean"; fi'
        self.lean.write_text(self.lean.read_text().replace('--src-deps)', '--src-deps)\n' + hook))
        report = self.invoke(2, "compare-group", "--check", self.record, "Root",
                             "--check", self.record, "Middle")
        self.assertEqual(report.count("unsupported dependency in verification/Leaf.lean"), 2)
        self.assertNotIn("Standalone inputs match", report)

    def test_single_record_rechecks_inputs_after_parser(self):
        hook = 'if [ "$2" = Root.lean ]; then echo changed >> Leaf.lean; fi'
        self.lean.write_text(self.lean.read_text().replace('--src-deps)', '--src-deps)\n' + hook))
        self.assertEqual(self.invoke(2, "record", self.pin, "Root"), "")

    def test_batch_reader_checks_exit_and_preserves_exact_bytes(self):
        git = self.lean.with_name("git")
        git.write_text(f"""#!/bin/sh
PATH="{os.environ['PATH']}"
if [ "$1 $2" = "cat-file --batch" ]; then
    echo batch >> "{git.parent}/reads"
    git "$@"
    exit 1
fi
exec git "$@"
""")
        git.chmod(0o755)
        self.assertEqual(self.compare(2), "")
        self.assertEqual((git.parent / "reads").read_text(), "batch\n")
        git.unlink()
        leaf = self.repo / "verification/Leaf.lean"
        leaf.write_bytes(b"def x := 1")
        self.git("add", ".")
        self.assertIn("verification/Leaf.lean", self.compare(1))

    def test_ignored_and_indirect_inputs(self):
        self.write(".git/info/exclude", "verification/Extra.lean")
        self.write("verification/Extra.lean", "def extra := 42")
        self.write("verification/Middle.lean", "import Extra")
        self.git("add", ".")
        self.compare(2)
        middle = self.repo / "verification/Middle.lean"
        middle.unlink()
        middle.symlink_to("Leaf.lean")
        self.git("add", ".")
        self.compare(2)

    def test_pin_and_evidence(self):
        self.invoke(2, "record", "HEAD", "Root")
        self.invoke(2, "record", self.git("write-tree"), "Root")
        evidence = json.loads(self.record.read_text())
        evidence["inputs"]["files"].pop("verification/Leaf.lean")
        self.record.write_text(json.dumps(evidence))
        self.compare(2)
        self.record.write_text("{")
        self.compare(2)


if __name__ == "__main__":
    unittest.main()
