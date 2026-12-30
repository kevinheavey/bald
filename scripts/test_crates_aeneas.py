#!/usr/bin/env python3
"""Check that a run of check-crates-aeneas.py never compiles against a crate that an earlier run edited, and that entries
only take a type from SharedTypes.lean if it is the one of their translation."""

from contextlib import redirect_stdout
import importlib.util
import io
from pathlib import Path
import subprocess
import tempfile
import unittest

SCRIPT = Path(__file__).with_name("check-crates-aeneas.py")


def start(root):
    """The script as a new process has it, for the workspace at `root`."""
    spec = importlib.util.spec_from_file_location("check_crates_aeneas", SCRIPT)
    script = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(script)
    script.ROOT = root
    return script


class Sharding(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.script = start(Path(temp.name))
        self.script.SRC = self.script.REFERENCE = self.script.ROOT
        self.crates, self.rows = {}, []

    def add(self, name, seconds, modules, uses=()):
        self.crates[name] = {"seconds": seconds, "modules": dict.fromkeys(modules, []), "uses": uses, "cases": "Cases"}
        (self.script.SRC / "Cases.lean").touch()
        for module in modules:
            (self.script.SRC / f"{module}.lean").write_text(" " * 1000)
            self.rows.append({"case": module, "crate": name, "module": module})

    def schedule(self, initial):
        results, seen = [], []
        for index in range(1, len(initial) + 1):
            parts = initial.copy()
            result = self.script.shard(self.crates, self.rows, index, parts)
            self.assertEqual(result, self.script.shard(self.crates, self.rows, index, initial.copy()))
            if results:
                self.assertEqual(parts, loads)
            loads = parts
            wanted, crates, rows = result
            self.assertEqual(wanted, {row["crate"] for row in rows})
            for row in rows:
                self.assertIn(row["module"], crates[row["crate"]]["modules"])
            seen.extend(rows)
            results.append(result)
        self.assertCountEqual(seen, self.rows)
        return loads, results

    def test_long_independent_crate(self):
        self.add("base", 200, ["Base"])
        self.add("user", 200, ["User"], ["base"])
        self.add("large", 500, ["Large"])
        # The first shard already spent 100 seconds on an earlier catalog.
        loads, _ = self.schedule([100, 0])
        for load in loads:
            self.assertAlmostEqual(load, 500)

    def test_split_cases(self):
        """Each part has the modules that the cases import."""
        self.add("split", 1600, ["First", "Second", "Named"])
        self.rows.pop()
        (self.script.SRC / "Cases.lean").write_text("import Named\n")
        _, results = self.schedule([0, 0, 0])
        for _, crates, rows in results:
            self.assertTrue(not rows or "Named" in crates["split"]["modules"])

    def test_split_proofs(self):
        self.add("split", 1600, ["First", "Second", "Unused"])
        self.rows.pop()
        (self.script.SRC / "Second.lean").write_text("import First".ljust(1000))
        loads, results = self.schedule([0, 0, 0])
        self.assertEqual(sum(bool(wanted) for wanted, _, _ in results), 2)
        for _, crates, rows in results:
            if rows:
                modules = list(crates["split"]["modules"])
                self.assertEqual(modules, ["First"] if rows[0]["case"] == "First" else ["First", "Second", "Unused"])
        self.assertAlmostEqual(sum(loads), 1600 + 0.55)
        self.add("user", 100, ["User"], ["split"])
        loads, results = self.schedule([0, 0])
        for wanted, crates, _ in results:
            if "user" in wanted:
                self.assertEqual(crates["split"], self.crates["split"])
        loads, _ = self.schedule([0])
        self.assertAlmostEqual(loads[0], 1700)


class CastTags(unittest.TestCase):
    trait = "structure bytemuck.zeroable.Zeroable (Self : Type _) where\n\n"

    @staticmethod
    def instance(name, owner=None):
        return (f"def {owner or name}.Insts.BytemuckZeroableZeroable :\n"
                f"  bytemuck.zeroable.Zeroable {name} := {{\n}}\n\n")

    def bind(self, text):
        with tempfile.TemporaryDirectory() as temp:
            path = Path(temp) / "Dynamic.lean"
            path.write_text(text)
            start(path.parent).bind_cast_tags(path)
            return path.read_text()

    def test_equal_sizes(self):
        names = ["Ehdr", "Shdr", "Sym", "Rela", "Dyn", "Verneed", "Vernaux"]
        text = self.trait + "".join(self.instance(f"bald_elf_abi.{name}") for name in names)
        result = self.bind(text + self.instance("Std.U32", "U32") + self.instance("bald_input_types.SectionId"))
        for name in names:
            self.assertEqual(result.count(f'tag := "bald_elf_abi.{name}"'), 1)
        self.assertIn('tag := "Std.U32"', result)
        self.assertIn('tag := "bald_input_types.SectionId"', result)

    def test_invalid_instance(self):
        header = self.instance("Ehdr")
        for invalid in [self.instance("Shdr", "Ehdr"), self.instance("Std.U16", "U32"), header,
                        self.instance("(Array T n)", "Array"), self.instance("Box T", "Box"),
                        self.instance("Shdr").replace("{\n}", '{ tag := "Ehdr" }'),
                        "  ZeroableInst := Shdr.Insts.BytemuckZeroableZeroable\n"]:
            with self.subTest(invalid=invalid), self.assertRaises(ValueError):
                self.bind(self.trait + header + invalid)
        for invalid in [header, self.trait, self.trait * 2 + header]:
            with self.subTest(invalid=invalid), self.assertRaises(ValueError):
                self.bind(invalid)


class StaleCrate(unittest.TestCase):
    def test_edited_dependency(self):
        with tempfile.TemporaryDirectory() as temp:
            temp = Path(temp)
            root, home = temp / "root", temp / "kept"
            for name, table, code in [
                ("used", "", "pub const N: u8 = 1;\n"),
                ("user", '[dependencies]\nused.path = "../used"\n', "const _: () = assert!(used::N == 1);\n"),
            ]:
                (root / "crates" / name / "src").mkdir(parents=True)
                (root / "crates" / name / "Cargo.toml").write_text(
                    f'[package]\nname = "{name}"\nversion = "0.0.0"\nedition = "2024"\n{table}')
                (root / "crates" / name / "src/lib.rs").write_text(code)
            tools = {"cargo_target": str(temp / "target"), "libs": ""}

            def run(edit):
                """Compile `user` as shipped, and then perhaps after an edit of `used`, like `Mode.mutate`."""
                script = start(root)
                mode = script.Mode(True, tools, home / "elf", home, shared=object(), home=home)
                (mode.tree / "Cargo.toml").write_text('[workspace]\nresolver = "3"\nmembers = ["crates/user", "crates/used"]\n')

                def compile():
                    return subprocess.run(["cargo", "check", "--offline", "-p", "user"], cwd=mode.tree, text=True,
                                          env=mode.env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
                done = compile()
                self.assertEqual(done.returncode, 0, done.stdout)
                if edit:
                    copy = mode.tree / "crates/used"
                    copy.unlink()
                    script.shutil.copytree(root / "crates/used", copy)
                    for path, change in [(copy / "src/lib.rs", lambda text: text.replace("= 1", "= 2")),
                                         (copy / "Cargo.toml", lambda text: script.mark_edited(text, "used"))]:
                        path.write_text(change(path.read_text()))
                    (mode.tree / "Cargo.lock").unlink()
                    self.assertNotEqual(compile().returncode, 0)
                script.shutil.rmtree(home)

            run(True)
            run(False)

    def test_versions(self):
        """Every crate that a catalog edits as a dependency has a version to mark, also in the lock file."""
        script = start(SCRIPT.parents[1])
        lock = (script.ROOT / "Cargo.lock").read_text()
        edited = {script.source_crate(row) for form in [None, *script.FORMATS]
                  for row in script.catalog(form)[1] if ":" in row["file"]}
        self.assertTrue(edited)
        for name in edited:
            manifest = script.mark_edited((script.ROOT / "crates" / name / "Cargo.toml").read_text(), name)
            version = script.tomllib.loads(manifest)["package"]["version"]
            self.assertTrue(version.endswith("+edited"))
            self.assertIn((name, version), script.locked(script.mark_edited(lock, name)))


HEAD = "module\npublic import Aeneas\n@[expose] public section\n"
SHARED = HEAD + """
namespace SharedTypes

class Foreign (model : outParam Type) where
  Bytes : Type
  getBytes : Bytes → Result Std.U8
variable {σ : Type} [Foreign σ]

@[rust_type "names::Bytes"]
abbrev names.Bytes := Foreign.Bytes

@[rust_fun "names::{names::Bytes}::get"]
def names.Bytes.get : names.Bytes → Result Std.U8 := Foreign.getBytes

@[rust_type "files::Section"]
structure files.Section where
  size : Std.U64

@[rust_type "files::File"]
structure files.File where
  name : names.Bytes
  «section» : files.Section

end SharedTypes
"""
BYTES = """/-- [names::Bytes] -/
@[rust_type "names::Bytes"]
axiom names.Bytes : Type
"""
GET = """/-- [names::{names::Bytes}::get] -/
@[rust_fun "names::{names::Bytes}::get"]
axiom names.Bytes.get : names.Bytes → Result Std.U8
"""
SECTION = """/-- [files::Section] -/
@[rust_type "files::Section"]
structure files.Section where
  size : Std.U64
"""
FILE = """/-- [files::File] -/
@[rust_type "files::File"]
structure files.File where
  name : names.Bytes
  «section» : files.Section
"""
SIZE = """/-- [files::{files::File}::at] -/
def files.File.at (self : files.File) : Result Std.U64 := do
  ok self.section.size
"""


class Shared(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        (self.root / "verification/aeneas").mkdir(parents=True)
        (self.root / "verification/aeneas/SharedTypes.lean").write_text(SHARED)
        self.types = start(self.root).SharedTypes(self.root)

    def take(self, *blocks, models=()):
        path = self.root / "Entry.lean"
        path.write_text(HEAD + "namespace entry\n\n" + "\n".join(blocks) + "\nend entry\n")
        return self.types.take(path, models), path.read_text()

    def test_same(self):
        taken, text = self.take(BYTES, GET, SECTION, FILE, SIZE)
        self.assertEqual(taken, set(self.types.declared))
        self.assertIn("public import SharedTypes\n", text)
        self.assertNotIn("structure", text)
        self.assertNotIn("axiom", text)
        self.assertIn("files.File.mk", text)
        self.assertIn("namespace SharedTypes.files.File\nexport entry.files.File («at»)\n", text)
        # What an entry reads: the class of the foreign types, and only its own declarations.
        self.assertNotIn("files.File ", self.types.text({"files.Section"}))
        self.assertIn("getBytes", self.types.text({"files.Section"}))
        self.assertEqual(self.types.bound(), {"names.Bytes", "names.Bytes.get", "files.File"})

    def test_refused(self):
        for error, *blocks in [
            ("files.Section differs", BYTES, SECTION.replace("size", "length"), FILE),
            ("files.Section differs", BYTES, SECTION.replace("U64", "U32"), FILE),
            ("files.Section differs", SECTION + "  start : Std.U64\n"),
            ("files.File differs", BYTES, SECTION, FILE.replace("structure", "inductive")),
            ("leaves files.Section without", BYTES, "/-- [files::Section] -/\naxiom files.Section : Type\n", FILE),
            ("defines names.Bytes", "/-- [names::Bytes] -/\ndef names.Bytes := Unit\n"),
            ("has the type", BYTES, GET.replace("U8", "U16")),
            ("but not \\['files.Section'\\]", BYTES, FILE),
        ]:
            with self.subTest(error), self.assertRaisesRegex(ValueError, error):
                self.take(*blocks)
        with self.assertRaisesRegex(ValueError, "has a model of names.Bytes"):
            self.take(BYTES, models={"names.Bytes": "Unit"})

    def test_renew(self):
        path = self.root / "Entry.lean"
        first = "/-- [files::Kind] -/\ninductive files.Kind where\n| A : files.Kind\n"
        path.write_text(HEAD + "namespace entry\n\n" + "\n".join([BYTES, SECTION + "  kind : files.Kind\n", first]) + "\nend entry\n")
        self.types.renew([path], ["files.Kind"])
        text = (self.root / "verification/aeneas/SharedTypes.lean").read_text()
        self.assertLess(text.index("inductive files.Kind"), text.index("structure files.Section"))
        self.assertIn("  kind : files.Kind\n\n", text)
        self.assertIn("abbrev names.Bytes := Foreign.Bytes\n", text)
        with self.assertRaisesRegex(ValueError, "no translation defines"):
            self.types.renew([path], ["files.Other"])


class Extended(unittest.TestCase):
    """An entry that takes what the translation of another crate has."""

    BASE = "\n".join(["/-- [names::Bytes] -/\naxiom names.Bytes : Type\n", "/-- [bald_base::Pair] -/\nstructure Pair where\n  left : names.Bytes\n",
                      "/-- [bald_base::swap] -/\ndef swap (p : Pair) : Result Pair := do\n  ok p\n"])

    def extend(self, *blocks, models=None, own=None):
        with tempfile.TemporaryDirectory() as temp:
            path = Path(temp) / "Entry.lean"
            path.write_text(HEAD + "namespace bald_entry\n\n" + "\n".join(blocks) + "\nend bald_entry\n")
            raw = HEAD + f"namespace bald_base\n\n{self.BASE}\nend bald_base\n"
            return *start(Path(temp)).extend(path, "bald_base", raw, models or {}, own or {}), path.read_text()

    def test_same(self):
        pair = '/-- [bald_base::Pair] -/\n@[rust_type "bald_base::Pair"]\nstructure bald_base.Pair where\n  left : names.Bytes\n'
        # A function without a body here is the one with a body there.
        swap = "/-- [bald_base::swap] -/\naxiom bald_base.swap : bald_base.Pair → Result bald_base.Pair\n"
        own = "/-- [bald_entry::twice] -/\ndef twice (p : bald_base.Pair) : Result bald_base.Pair := do\n  bald_base.swap p\n"
        outer, counts, text = self.extend(BYTES, pair, swap, own)
        self.assertEqual(outer, {"names.Bytes", "bald_base.Pair", "bald_base.swap"})
        self.assertEqual(counts, (1, 0))
        self.assertIn("public import Base\n", text)
        self.assertIn("open bald_base\n", text)
        self.assertIn("def twice", text)
        self.assertNotIn("axiom", text)
        self.assertNotIn("structure", text)

    def test_refused(self):
        with self.assertRaisesRegex(ValueError, "Pair differs"):
            self.extend("/-- [bald_base::Pair] -/\nstructure bald_base.Pair where\n  right : names.Bytes\n")
        with self.assertRaisesRegex(ValueError, "leaves it without a body"):
            self.extend("/-- [names::Bytes] -/\ndef names.Bytes := Unit\n")
        with self.assertRaisesRegex(ValueError, "has another model of names.Bytes"):
            self.extend(BYTES, own={"names.Bytes": "Unit"})


class Examples(unittest.TestCase):
    def test_list(self):
        """A theorem without an example has to be listed, and a listed one has to lack it."""
        with tempfile.TemporaryDirectory() as temp:
            script = start(SCRIPT.parents[1])
            script.SRC, script.LISTED, graph = Path(temp), Path(temp) / "list.tsv", Path(temp) / "graph.tsv"
            (script.SRC / "M.lean").write_text("#print axioms bare\n#print axioms shown\n")
            graph.write_text("bare\tM\topen\t\town:P\tEq\t\nshown\tM\topen\t\town:P\tEq\t\n"
                             "example\tM\tclosed\tM:shown\t\tEq\tM:shown\n")

            def wrong(form, *listed):
                script.LISTED.write_text("format\tentry\tmodule\ttheorem\tstream\n" + "".join(
                    f"pe\tentry\tM\t{name}\t1\n" for name in listed))
                with redirect_stdout(io.StringIO()) as printed:
                    found = script.check_examples(form, "entry", graph)
                return [line.split()[0] + (" new" if "has no example" in line else " old") for line in found], printed.getvalue()
            self.assertEqual(wrong("pe", "bare"), ([], "Example entry: M:example for M:shown\n"))
            self.assertEqual(wrong("pe", "shown")[0], ["M:bare new", "M:shown old"])
            # No line names this format.
            self.assertEqual(wrong("elf", "bare"), ([], ""))


if __name__ == "__main__":
    unittest.main()
