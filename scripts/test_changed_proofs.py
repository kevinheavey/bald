#!/usr/bin/env python3
"""Check which crates changed-proofs.py finds behind a change of a small workspace."""

import importlib.util
import io
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

SCRIPT = Path(__file__).with_name("changed-proofs.py")
CRATES = {
    "bald-low": ("", """/// A pair.
pub struct Pair {
    pub first: u32,
}
impl Pair {
    pub fn sum(&self) -> u32 {
        self.first + 1
    }
}
pub fn free(x: u32) -> u32 {
    x
}
"""),
    "bald-mid": ("bald-low", "use bald_low::Pair;\nstruct Inner {\n    pair: Pair,\n}\npub struct Outer(Inner);\npub fn plain() {}\n"),
    "bald-user": ("bald-mid", "pub fn user(x: bald_mid::Outer) {}\n"),
    "bald-other": ("bald-mid", "pub fn other() {\n    bald_mid::plain()\n}\n"),
    "bald-caller": ("bald-low", "pub fn caller() -> u32 {\n    bald_low::free(1)\n}\n"),
}


def load():
    spec = importlib.util.spec_from_file_location("changed_proofs", SCRIPT)
    script = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(script)
    return script


class ChangedProofs(unittest.TestCase):
    def shown(self, before, after):
        """The crates with new code, and those that show a declaration of another one, after an edit of bald-low."""
        script = load()
        with tempfile.TemporaryDirectory() as temp:
            script.ROOT = root = Path(temp)
            for name, (dependency, code) in CRATES.items():
                (root / "crates" / name / "src").mkdir(parents=True)
                table = f"[dependencies]\n{dependency}.workspace = true\n" if dependency else ""
                (root / "crates" / name / "Cargo.toml").write_text(f'[package]\nname = "{name}"\n{table}')
                (root / "crates" / name / "src/lib.rs").write_text(code)
            git = ["git", "-C", temp, "-c", "user.name=test", "-c", "user.email=test@example.com", "-c", "commit.gpgsign=false"]
            for command in (["init", "-q"], ["add", "."], ["commit", "-q", "-m", "before"]):
                subprocess.run([*git, *command], check=True)
            code = CRATES["bald-low"][1]
            self.assertEqual(code.count(before), 1)
            (root / "crates/bald-low/src/lib.rs").write_text(code.replace(before, after))
            change = script.Change("HEAD")
            shown = script.Shown(change, script.dependencies())
            probe = root / "verification/probe.rs"
            probe.parent.mkdir()
            probe.write_text("fn main() {\n    let x = bald_low::free(1);\n}\n")
            self.names = shown.names
            self.programs = dict(shown.programs({probe: {"bald-low"}}, change.files))
            return change.code, {name for name in CRATES if shown.crates({name})}

    def test_relocation_constants(self):
        script = load()
        before = """bald_indexed_names::define_relocations! {
    pub fn relocation_name;
    pub R_FIRST = 42,
    R_PRIVATE = other::BASE,
    // pub R_COMMENT = 1,
}
enum Other {
    R_OTHER = 3,
}
"""
        after = before.replace("42", "43")
        self.assertEqual(script.functions(before), {"R_FIRST": ["pub const R_FIRST: u32 = 42;"],
                                                    "R_PRIVATE": ["const R_PRIVATE: u32 = other::BASE;"]})
        self.assertNotEqual(script.functions(before)["R_FIRST"], script.functions(after)["R_FIRST"])
        self.assertNotIn("R_PRIVATE", script.declarations(before))
        self.assertNotEqual(script.declarations(before)["R_FIRST"], script.declarations(after)["R_FIRST"])

    def test_comment(self):
        self.assertEqual(self.shown("A pair", "Two numbers"), (set(), set()))

    def test_body(self):
        self.assertEqual(self.shown("self.first + 1", "self.first + 2"), ({"bald-low"}, set()))

    def test_field(self):
        """Through a private type of the crate between, but not to those that name nothing with that field."""
        self.assertEqual(self.shown("first: u32,", "first: u64,"), ({"bald-low"}, {"bald-mid", "bald-user"}))

    def test_signature(self):
        self.assertEqual(self.shown("free(x: u32)", "free(x: u8)"), ({"bald-low"}, {"bald-caller"}))

    def test_program(self):
        """A program outside of the workspace breaks if a function that it calls changes, but not with another one."""
        self.shown("free(x: u32)", "free(x: u8)")
        self.assertEqual(self.programs, {"probe.rs": ["bald-low"]})
        self.shown("sum(&self) -> u32", "sum(&self) -> u64")
        self.assertEqual(self.programs, {})

    def test_functions(self):
        """Constants count, and comments do not."""
        script = load()
        found = script.functions("pub const A: u8 = 1;\nimpl T {\n    // Why.\n    pub(crate) fn go(&self) -> u8 {\n"
                                 "        if self.x {\n            1\n        } else {\n            2\n        }\n    }\n}\nfn short() {}\n")
        self.assertEqual({name: len(texts) for name, texts in found.items()}, {"A": 1, "go": 1, "short": 1})
        self.assertTrue(found["go"][0].startswith("pub(crate) fn go") and found["go"][0].endswith("2 } }"))

    def test_moved_sources(self):
        """A staged move, unstaged edit and deletion, and an untracked source in the same crate."""
        script = load()
        with tempfile.TemporaryDirectory() as temp:
            script.ROOT = root = Path(temp)
            src = root / "crates/bald-low/src"
            src.mkdir(parents=True)
            control = root / "verification/aeneas/control"
            control.mkdir(parents=True)
            (control / "sample.txt").write_text("low fn moved edited removed added\n")
            digest = control / "control.sha256"
            digest.write_text("abc Control_bald_low.lean\n")
            for name in ("moved", "edited", "removed"):
                (src / f"{name}.rs").write_text(f"pub fn {name}() {{}}\n")
            git = ["git", "-C", temp, "-c", "user.name=test", "-c", "user.email=test@example.com", "-c", "commit.gpgsign=false"]
            for command in (["init", "-q"], ["add", "."], ["commit", "-q", "-m", "before"]):
                subprocess.run([*git, *command], check=True)
            (src / "moved.rs").rename(src / "new.rs")
            subprocess.run([*git, "add", "."], check=True)
            (src / "edited.rs").write_text("pub fn edited(x: u8) {}\n")
            (src / "removed.rs").unlink()
            (src / "added.rs").write_text("pub fn added() {}\n")

            change = script.Change("HEAD")
            self.assertEqual(change.files, {f"crates/bald-low/src/{name}.rs" for name in ("moved", "new", "edited", "removed", "added")})
            self.assertEqual(change.names, {"bald-low": {"moved", "edited", "removed", "added"}})
            self.assertEqual(list(script.copied("HEAD").values()), [["bald-low: added", "bald-low: edited", "bald-low: removed"]])
            diff = script.Diff("HEAD")
            with patch.object(subprocess, "run", side_effect=subprocess.CalledProcessError(1, "git cat-file")):
                with self.assertRaises(subprocess.CalledProcessError):
                    list(diff.sources())
            with patch.object(subprocess, "run", return_value=subprocess.CompletedProcess([], 0, stdout=b"missing\n")):
                with self.assertRaisesRegex(ValueError, "old source blob"):
                    list(diff.sources())
            digest.write_text("def Control_bald_low.lean\n")
            self.assertEqual(script.copied("HEAD"), {})

    def test_common_method(self):
        """A common method needs the owner in the same declaration, even when the crate is imported."""
        extra = {
            "bald-owner": ("bald-low", "use bald_low::Pair;\npub fn uses(x: Pair, sum: u32) {}\n"),
            "bald-unrelated": ("bald-low", "use bald_low::Pair;\npub fn uses(sum: u32) {}\n"),
        }
        with patch.dict(CRATES, extra):
            for index in range(3):
                CRATES[f"bald-{index}"] = ("", "pub fn sum() {}\n")
            self.shown("sum(&self)", "sum(&mut self)")
            self.assertIn("uses", self.names["bald-owner"])
            self.assertNotIn("uses", self.names["bald-unrelated"])

    def test_imports_per_scan(self):
        """Overlapping walks share reads, but a later scan sees edits and keeps same-named files separate."""
        script = load()
        with tempfile.TemporaryDirectory() as temp:
            script.ROOT = root = Path(temp)
            proof = root / "verification"
            script.PROOFS = [proof / "aeneas/control", proof / "aeneas", proof]
            script.PROOFS[0].mkdir(parents=True)
            (proof / "Root.lean").write_text("import Mid\n")
            (proof / "Mid.lean").write_text("public import Leaf\n")
            (proof / "Leaf.lean").touch()
            (proof / "aeneas/Leaf.lean").touch()
            known = script.modules()
            with patch.object(script, "imported", wraps=script.imported) as reads:
                self.assertEqual(script.closure(["Root"], known), {"verification/Root.lean", "verification/Mid.lean", "verification/Leaf.lean"})
                self.assertEqual(script.dependents({"verification/Leaf.lean"}, known), ["Root"])
                self.assertEqual(reads.call_count, 3)
            (proof / "Mid.lean").write_text("")
            self.assertEqual(script.dependents({"verification/Leaf.lean"}, script.modules()), ["Leaf"])

    def test_directories_of_suites(self):
        """A directory that a script makes for a translation can have the name of a proof, which it does not read."""
        script = load()
        known = {"Target": "verification/aeneas/Target.lean", "Proof": "verification/aeneas/Proof.lean"}
        script.closure = lambda names, known: {known[name] for name in names}
        text = "mkdir -p Target\naeneas -dest Target target.llbc\ncompile Target/{Types,Funs}.lean Proof.lean\n"
        self.assertEqual(script.suite_reads(text, known, set())[1], {known["Proof"]})
        self.assertEqual(script.suite_reads(text + "compile Target.lean\n", known, set())[1], set(known.values()))


class Workspace(unittest.TestCase):
    """These read-only assertions use the same checkout and suite graph."""

    @classmethod
    def setUpClass(cls):
        cls.script = load()
        cls.known = cls.script.modules()
        cls.suites = list(cls.script.suites(cls.known, cls.script.dependencies()))

    def test_dependents(self):
        """The example link is in no catalog, and imports the linker through other modules."""
        found = self.script.dependents({"verification/LinkReferenceEquivalence.lean"}, self.known)
        self.assertIn("SystemExampleWitness", found)
        self.assertNotIn("LinkReferenceEquivalence", found)
        self.assertEqual(self.script.dependents({"scripts/changed-proofs.py"}, self.known), [])

    def test_python_suites(self):
        """A script that proves code outside the catalogs may name the crates only in its Python script."""
        suites = {command.split()[0]: (read, files) for command, read, files in self.suites
                  if command.endswith("-aeneas.sh FORK")}
        self.assertGreater(len(suites), 15)
        self.assertEqual([command for command, (read, _) in suites.items() if not read], [])
        read, files = suites["scripts/check-wasm-reuse-aeneas.sh"]
        self.assertLessEqual({"bald-wasm-partial-patch", "bald-wasm-object"}, read)
        self.assertIn("scripts/wasm-reuse-aeneas-mutations.tsv", files)

    def test_image_suites(self):
        """Each names the programs that it runs, with the modules and the linker that these read."""
        suites = {command.split()[-1]: (read, self.script.programs(files, self.known)) for command, read, files in self.suites
                  if "check-relr-proof.sh" in command}
        self.assertEqual(set(suites), {"--static", "--dynamic"})
        for option, named, other in (("--static", "replaced_link.py", "SystemExampleWitness.lean"),
                                     ("--dynamic", "SystemExampleWitness.lean", "replaced_link.py")):
            read, files = suites[option]
            self.assertLessEqual({"bald-elf", "bald-elf-relr"}, read)
            self.assertLessEqual({f"verification/{named}", "verification/link_reference.py", "verification/LinkReferenceEquivalence.lean"}, files)
            self.assertNotIn(f"verification/{other}", files)



class BatchImpact(unittest.TestCase):
    """Run the CLI against a small checkout, with real Git diffs and separate candidate and baseline inputs."""

    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.git("init", "-q")
        self.git("config", "user.name", "test")
        self.git("config", "user.email", "test@example.com")
        self.git("config", "commit.gpgsign", "false")
        scripts = self.root / "scripts"
        scripts.mkdir()
        for name in ("changed-proofs.py", "check-aeneas.sh", "check-relr-proof.sh"):
            (scripts / name).write_bytes(SCRIPT.with_name(name).read_bytes())
        (scripts / "aeneas-control.sh").touch()
        (scripts / "check-relr-aeneas.sh").write_text("pin=one\n")
        (scripts / "check-crates-aeneas.py").write_text("FORMATS = []\n")
        (scripts / "check-proof-probes.py").write_text("def programs(): return {}\n")
        (scripts / "crates-aeneas.toml").write_text('[low]\nroots = []\nmodules = ["Leaf"]\ncases = "Cases"\n')
        (scripts / "crates-aeneas-mutations.tsv").touch()
        proof = self.root / "verification"
        control = proof / "aeneas/control"
        control.mkdir(parents=True)
        (control / "sample.txt").write_text("low fn free\n")
        (control / "control.sha256").write_text("abc Control_bald_low.lean\n")
        (proof / "link_observed_build.py").write_text("def stale(crates): return {}\n")
        (proof / "Root.lean").write_text("import Leaf\n")
        self.leaf = proof / "Leaf.lean"
        self.leaf.touch()
        self.source = self.root / "crates/bald-low/src/lib.rs"
        self.source.parent.mkdir(parents=True)
        (self.source.parents[1] / "Cargo.toml").write_text('[package]\nname = "bald-low"\n')
        self.source.write_text("pub fn free() {}\n")
        self.git("add", ".")
        self.git("commit", "-qm", "first")
        self.source.write_text("pub fn free(x: u32) {}\n")
        self.git("commit", "-qam", "second")
        self.leaf.write_text("-- changed\n")
        self.git("add", ".")

    def git(self, *args):
        return subprocess.check_output(["git", *args], cwd=self.root, text=True).strip()

    def check(self, *args, fail=False):
        result = subprocess.run([sys.executable, "-B", "scripts/changed-proofs.py", *args],
                                cwd=self.root, capture_output=True, text=True)
        if fail:
            self.assertNotEqual(result.returncode, 0)
            self.assertEqual(result.stdout, "")
        else:
            self.assertEqual(result.returncode, 0, result.stderr)
        return result.stdout

    def test_one_scan(self):
        script = load()
        script.ROOT = self.root
        script.PROOFS = script.proof_dirs()
        with (patch.object(sys, "argv", ["changed-proofs.py", "--batch", "HEAD~", "HEAD", "HEAD~"]),
              patch.object(sys, "path", sys.path.copy()), patch.object(sys, "stdout", io.StringIO()),
              patch.object(script, "observed", return_value=[]),
              patch.object(script, "dependencies", wraps=script.dependencies) as depends,
              patch.object(script, "modules", wraps=script.modules) as modules,
              patch.object(script, "suites", wraps=script.suites) as suites,
              patch.object(script, "Rust", wraps=script.Rust) as rust):
            script.main()
            for scan in (depends, modules, suites, rust):
                scan.assert_called_once()

    def test_staged(self):
        refs = ["HEAD", "HEAD~", "HEAD"]
        tree = self.git("write-tree")
        expected = [self.check(ref, "/fork") for ref in refs]
        self.assertIn("Root", expected[0])
        self.assertNotIn("bald-low", expected[0])
        self.assertIn("bald-low", expected[1])
        self.source.unlink()
        (self.root / "verification/Root.lean").write_text("")
        (self.root / "verification/Other.lean").write_text("import Leaf\n")
        (self.root / "scripts/crates-aeneas.toml").write_text("invalid")
        actual = json.loads(self.check("--batch", "--staged", "--fork", "/fork", *refs))
        self.assertEqual(actual, [dict(commit=self.git("rev-parse", ref), tree=tree, report=report)
                                  for ref, report in zip(refs, expected)])
        self.assertEqual(self.git("write-tree"), tree)
        self.assertEqual(self.check("--staged", "HEAD", "/fork"), expected[0])

    def test_worktree(self):
        (self.root / "scripts/crates-aeneas-mutations.tsv").write_text("1\tlow\tedit\n")
        (self.root / "verification/Other.lean").write_text("import Leaf\n")
        actual = json.loads(self.check("--batch", "HEAD~", "HEAD"))
        for row in actual:
            self.assertIsNone(row["tree"])
            self.assertIn("its entry", row["report"])
            self.assertIn("Other", row["report"])
            self.assertEqual(row["report"], self.check(row["commit"]))

    def test_copied(self):
        self.source.write_text("pub fn free() {}\n")
        for options, changed in (([], 0), (["--staged"], 1)):
            rows = json.loads(self.check("--batch", "--copied", *options, "HEAD", "HEAD~"))
            self.assertIn("bald-low: free", rows[changed]["report"])
            self.assertEqual(rows[1 - changed]["report"], "")

    def test_union(self):
        head, old = (self.git("rev-parse", ref) for ref in ("HEAD", "HEAD~"))
        (self.root / "scripts/aeneas-control.sh").write_text("# changed\n")
        self.git("add", ".")
        self.leaf.unlink()
        args = ["--batch", "--staged", "--fork", "/fork", head, old, "HEAD"]
        data = json.loads(self.check("--union", *args))
        self.assertEqual(data["tree"], self.git("write-tree"))
        self.assertEqual(data["reports"], json.loads(self.check(*args)))
        checks = data["union"]
        self.assertEqual(checks["roots"], {"Root": [head, old]})
        self.assertEqual(checks["unknowns"], {})
        self.assertEqual(checks["suites"], {
            f"scripts/check-aeneas.sh /fork --{option}": dict(required=[head, old], possible=[])
            for option in ("control", "cli", "reference")
        })
        data = json.loads(self.check("--batch", "--union", head, old))
        self.assertIsNone(data["tree"])
        self.assertEqual(data["union"]["roots"], {})
        self.assertEqual(data["union"]["unknowns"], {rev: ["verification/Leaf.lean"] for rev in (head, old)})

    def test_union_mixed_suite(self):
        mid = self.root / "crates/bald-mid"
        (mid / "src").mkdir(parents=True)
        (mid / "Cargo.toml").write_text('[package]\nname = "bald-mid"\n[dependencies]\nbald-low.workspace = true\n')
        (mid / "src/lib.rs").write_text("pub fn caller() { bald_low::free(1); }\n")
        (self.root / "scripts/check-mid-aeneas.sh").write_text("translate crate mid\n")
        self.git("add", ".")
        self.git("commit", "-qm", "suite")
        self.source.write_text("pub fn free(x: u8) {}\n")
        head, old = (self.git("rev-parse", ref) for ref in ("HEAD", "HEAD~"))
        checks = json.loads(self.check("--batch", "--union", head, old))["union"]
        self.assertEqual(checks["suites"]["scripts/check-mid-aeneas.sh ~/aeneas"],
                         dict(required=[old], possible=[head]))
        self.assertEqual(checks["roots"], {"Root": [old]})

    def test_union_aeneas_inputs(self):
        """Only required catalog and suite closures count, even when the report abbreviates them."""
        proof = self.root / "verification/aeneas"
        (proof / "Nested").mkdir()
        (proof / "Cases.lean").write_text("import Nested.Helper\n")
        (proof / "Nested/Helper.lean").write_text("public import DriverDependency\n")
        (proof / "DriverDependency.lean").touch()
        (proof / "Leaf.lean").write_text("import ZLast\n")
        (proof / "ZLast.lean").touch()
        (proof / "SuiteEntry.lean").write_text("import SuiteDependency\n")
        (proof / "SuiteDependency.lean").touch()
        (self.root / "scripts/check-small-aeneas.sh").write_text("compile SuiteEntry.lean\n")
        (proof / "DriverNew.lean").write_text("import Leaf\n")
        (proof / "Nested/Unlisted.lean").touch()
        (proof / "notes.md").touch()
        self.git("add", ".")
        (proof / "Cases.lean").write_text("import DriverNew\n")
        (proof / "Loose.lean").touch()
        head = self.git("rev-parse", "HEAD")
        args = ["--batch", "--staged", head, "HEAD"]
        data = json.loads(self.check("--union", *args))
        self.assertEqual(data["reports"], json.loads(self.check(*args)))
        self.assertIn("and 2 more", data["reports"][0]["report"])
        self.assertIn("scripts/check-small-aeneas.sh ~/aeneas", data["union"]["suites"])
        self.assertEqual(data["union"]["unknowns"], {head: [
            "verification/aeneas/DriverNew.lean", "verification/aeneas/Nested/Unlisted.lean"]})
        actual = json.loads(self.check("--batch", "--union", head))
        self.assertEqual(actual["union"]["unknowns"], {head: [
            "verification/aeneas/DriverDependency.lean", "verification/aeneas/Loose.lean",
            "verification/aeneas/Nested/Helper.lean", "verification/aeneas/Nested/Unlisted.lean"]})

    def test_union_aeneas_per_baseline(self):
        """Keep both sides of a move, stale suite literals, cycles and pre-existing warnings."""
        proof = self.root / "verification/aeneas"
        (proof / "Old.lean").touch()
        (self.root / "scripts/check-small-aeneas.sh").write_text("compile verification/aeneas/Old.lean\n")
        self.git("add", ".")
        self.git("commit", "-qm", "old proof")
        (proof / "Old.lean").rename(proof / "New.lean")
        (proof / "Root.lean").touch()
        (self.root / "verification/Root.lean").write_text("import Loop\n")
        (self.root / "verification/Loop.lean").write_text("import Root\n")
        (self.root / "scripts/check-relr-aeneas.sh").write_text("pin=two\n")
        self.git("add", ".")
        head, old = (self.git("rev-parse", ref) for ref in ("HEAD", "HEAD~"))
        data = json.loads(self.check("--batch", "--union", "--staged", head, old, head))
        common = ["the Aeneas pin", "verification/Loop.lean", "verification/Root.lean", "verification/aeneas/New.lean"]
        self.assertEqual(data["union"]["unknowns"], {
            head: common + ["verification/aeneas/Old.lean", "verification/aeneas/Root.lean"],
            old: common + ["verification/aeneas/Root.lean"],
        })

    def test_union_warning(self):
        (self.root / "scripts/check-relr-aeneas.sh").write_text("pin=two\n")
        head = self.git("rev-parse", "HEAD")
        data = json.loads(self.check("--batch", "--union", head))
        self.assertEqual(data["union"]["unknowns"], {head: ["the Aeneas pin"]})
        self.assertIn("All proofs read", data["reports"][0]["report"])

    def test_union_copied(self):
        old = self.git("rev-parse", "HEAD~")
        args = ["--batch", "--copied", "--staged", "--fork", "/fork", "HEAD", old, "HEAD~"]
        data = json.loads(self.check("--union", *args))
        self.assertEqual(data["reports"], json.loads(self.check(*args)))
        command = "scripts/renumber-aeneas-proofs.py /fork, then scripts/check-aeneas.sh /fork --control"
        self.assertEqual(data["union"], {"copied": {command: {"bald-low: free": [old]}}})

    def test_union_failure(self):
        self.check("--union", "HEAD", fail=True)
        self.check("--union", "--batch", "HEAD", "unknown-revision", fail=True)
        self.git("rm", "-q", "scripts/crates-aeneas-mutations.tsv")
        self.git("commit", "-qm", "missing metadata")
        (self.root / "scripts/crates-aeneas-mutations.tsv").touch()
        self.check("--union", "--batch", "HEAD~", "HEAD", fail=True)

    def test_unknown(self):
        self.check("--batch", "HEAD", "unknown-revision", fail=True)
        self.check("--batch", "HEAD", "HEAD^{tree}", fail=True)
        self.git("rm", "-q", "scripts/crates-aeneas-mutations.tsv")
        self.git("commit", "-qm", "missing metadata")
        (self.root / "scripts/crates-aeneas-mutations.tsv").touch()
        self.check("--batch", "HEAD~", "HEAD", fail=True)


if __name__ == "__main__":
    unittest.main()
