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
        read = {}
        edited = {script.source_crate(row) for form in [None, *script.FORMATS]
                  for row in script.catalog(form, read)[1] if ":" in row["file"]}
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
            # A catalog without a line is checked, too, unless the list leaves it out.
            self.assertEqual(wrong("elf")[0], ["M:bare new"])
            self.assertEqual(wrong("driver"), ([], ""))

    def test_stray(self):
        """A line has to name an entry of its catalog, and an entry with the example has to use that one."""
        with tempfile.TemporaryDirectory() as temp:
            script = start(SCRIPT.parents[1])
            script.LISTED, script.OPEN_RUNS = Path(temp) / "list.tsv", Path(temp) / "open.tsv"
            script.LISTED.write_text("format\tentry\tmodule\ttheorem\tstream\n" + "".join(
                f"elf\t{entry}\tM\tt\t{stream}\n" for entry, stream in [("a", "1"), ("gone", "1"), ("a", "see b"), ("a", "see c"), ("a", "see d"), ("a", "guard")]))
            script.SRC = Path(temp)
            (script.SRC / "M.lean").write_text("theorem t : True\n")
            script.OPEN_RUNS.write_text("format\tentry\tmodel\tstream\treason\nelf\told\tm\t1\t\npe\told\tm\t1\t\n")
            self.assertEqual(script.stray_lines("elf", {"a": {"uses": []}, "b": {"uses": ["a"]}, "c": {"uses": []}}), [
                "list.tsv: elf has no entry gone", "open.tsv: elf has no entry old",
                "list.tsv: M:t says `see c`, which is no entry that uses a", "list.tsv: M:t says `see d`, which is no entry that uses a",
                "list.tsv: M:t says `guard`, but M has no #guard that runs its function"])

    def test_open_runs(self):
        """What a theorem leaves open has to be listed, and what is listed has to be open."""
        with tempfile.TemporaryDirectory() as temp:
            script = start(SCRIPT.parents[1])
            script.OPEN_RUNS = Path(temp) / "list.tsv"
            script.OPEN_RUNS.write_text("format\tentry\tmodel\tstream\treason\npe\ta\theld\t1\t\npe\ta\told\t1\t\npe\tb\tother\t1\t\n")
            found = script.check_meanings("pe", {"a"}, {"a": {("T.x", "held"): "f", ("T.x", "new"): "g", ("T.y", "new"): "h"}, "b": {("T.b", "gap"): "f"}})
            self.assertEqual(found, ["a: T.x says nothing about runs in which g gets to new, which has no meaning (and 1 more)",
                                     "a: no theorem leaves runs open that get to old. Take the line out of list.tsv"])
            self.assertEqual(script.check_meanings("elf", {"a"}, {}), [])


class Theorems(unittest.TestCase):
    def test_names_and_audits(self):
        check = start(SCRIPT.parents[1]).check_theorems
        check("M", ["a.b'", "«two words»"], "theorem a.b'\t: True\n#print axioms a.b'\n"
              "theorem «two words»\n#print axioms «two words»")
        for declaration, audit in [("ab", "a"), ("a:", "a"), ("a", "ab"), ("a", "a "), (" a", "a")]:
            with self.subTest(declaration=declaration, audit=audit):
                with self.assertRaisesRegex(ValueError, "M.a is missing or unaudited"):
                    check("M", ["a"], f"theorem {declaration} : True\n#print axioms {audit}")


class Joins(unittest.TestCase):
    def test_borrowed(self):
        """An entry without code of its own joins proofs, also of another catalog, which checks them itself."""
        with tempfile.TemporaryDirectory() as temp:
            script = start(SCRIPT.parents[1])
            script.ROOT, script.SRC, script.REFERENCE = Path(temp), Path(temp) / "aeneas", Path(temp)
            (Path(temp) / "scripts").mkdir()
            (Path(temp) / "crates/bald-a").mkdir(parents=True)
            (Path(temp) / "crates/bald-a/lib.rs").write_text("one")
            script.SRC.mkdir()
            script.SRC.joinpath("Own.lean").write_text("import A\ntheorem own : True\n#print axioms own\n")
            script.SRC.joinpath("Join.lean").write_text("import Own\ntheorem join : True\n#print axioms join\n")

            def write(form, text, *rows):
                Path(temp, f"scripts/crates-aeneas{form}.toml").write_text(text)
                Path(temp, f"scripts/crates-aeneas{form}-mutations.tsv").write_text(
                    "".join("\t".join(row) + "\n" for row in [script.FIELDS, *rows]))
            row = dict(case="C", crate="a", file="lib.rs", before="one", after="two", clean="1", mutant="2", module="Own", theorem="own")
            write("", '[a]\nroots = ["crate::f"]\ncases = "Own"\nmodules = { Own = ["own"] }\n', [row[field] for field in script.FIELDS])
            join = '[both]\nuses = ["shared/a"]\nmodules = { Join = ["join"] }\n'
            write("-elf", join)
            read = {}
            shared = script.catalog(None, read)
            crates, _ = script.catalog("elf", read)
            self.assertIs(script.catalog(None, read), shared)
            self.assertNotIn("borrowed", shared[0]["a"])
            self.assertEqual([*crates], ["a", "both"])
            self.assertEqual((crates["a"]["borrowed"], crates["both"]["uses"], crates["both"]["roots"]), ("shared", ["a"], []))
            wanted, _, rows = script.shard(crates, [], 1, [0])
            self.assertEqual((wanted, rows), ({"both"}, []))
            write("-elf", join.replace('uses = ["shared/a"]\n', ""))
            self.assertRaisesRegex(ValueError, "unexpected keys for both", script.catalog, "elf")


class Modules(unittest.TestCase):
    def test_unchecked(self):
        """A module is compiled if a catalog, a script or such a module names it."""
        spec = importlib.util.spec_from_file_location("modules", SCRIPT.with_name("check-proof-modules.py"))
        script = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(script)
        sources = dict.fromkeys(["Listed", "Cases", "Named", "OneCheck", "TwoCheck", "RepairStore", "PeLinkNew", "RowRefines", "Below", "Alone"], "")
        sources |= {"Named": "import Below\n", "Alone": "import Named\n"}
        self.assertEqual(script.unchecked(sources, ['compile "$src/Named.lean" "$v"/{One,Two}Check.lean', 'cp "$src"/Repair*.lean .', "refines Gen Row theorem"],
                                          [{"entry": {"modules": {"Listed": []}, "cases": "Cases"}, "models": {}}]), ["Alone"])
        # Nobody runs `idle.sh`, and `run.sh` runs through another script.
        texts = {Path("s/first.py"): "import second", Path("s/second.py"): 'call("run.sh")', Path("s/run.sh"): "Named", Path("s/idle.sh"): "Listed"}
        self.assertEqual(sorted(script.reached(["scripts/first.py"], texts)), ["Named", 'call("run.sh")', "import second", "scripts/first.py"])


if __name__ == "__main__":
    unittest.main()
