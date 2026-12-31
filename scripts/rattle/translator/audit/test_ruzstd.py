"""Refuse incomplete source data, proof diagnostics and runtime checks."""
from io import BytesIO
from pathlib import Path
import struct
import tarfile
import tempfile
import unittest

from ruzstd_cargo import EXPECTED_FAILURE, parse
from ruzstd_cases import validate
from ruzstd_inputs import COMMIT, recover
from ruzstd_release import diagnostics


class Frames(unittest.TestCase):
    def test_invalid_observations(self):
        items = [(0, 3, b"frame", 1, b"abc"), (1, 5, b"truncated", 3, b"")]
        data = struct.pack("<BI", 1, 3) + b"abc" + struct.pack("<BI", 3, 0)
        self.assertEqual(validate(items, data), {0: 1, 1: 1})
        for changed in (data[:-1], data[:7], data + b"\0", data.replace(b"abc", b"acb"),
                        bytes(1) + data[1:], data[:1] + b"\xff" * 4 + data[5:]):
            with self.assertRaises(ValueError):
                validate(items, changed)

    def test_test_status(self):
        cases = "".join(f"test case_{i} ... ok\n" for i in range(61))
        cases += f"test {EXPECTED_FAILURE} - should panic ... FAILED\n"
        cases += "note: test did not panic as expected at src/bit_io/bit_writer.rs:351:8\n"
        cases += "test result: FAILED. 61 passed; 1 failed; 0 ignored; 0 measured; 0 filtered out;\n"
        self.assertEqual(len(parse(101, cases, True)), 62)
        for changed in (cases.replace("case_0", "case_1"), cases.replace("... ok", "... ignored", 1),
                        cases.replace(EXPECTED_FAILURE, "another"), cases.replace("did not panic", "panicked")):
            with self.assertRaises(ValueError):
                parse(101, changed, True)
        with self.assertRaises(ValueError):
            parse(101, cases, False)

    def test_separate_test_name_lookup_and_proofs(self):
        def report(name, error):
            return (f"ERROR: BUILD: Checking the theorem of {name} failed: (Exit 1): "
                    f"error executing RattleTheorem command\nerror: {error}\nfound 1 error\n")

        tests = report("//lib:ruzstd.tests", "nothing named `zstd` is in scope")
        library = report("//lib:ruzstd", "`fn` has goals that proofs/ doesn't answer")
        dep = report("//dep:twox_hash", "no rule proves this statement: this makes or follows a raw pointer")
        result = diagnostics(library + tests + dep, "//lib", "//dep", "//cpu")
        self.assertEqual(result["actions"]["ruzstd.tests"]["unresolved_names"], ["zstd"])
        self.assertEqual(result["actions"]["ruzstd"]["errors"], 1)
        self.assertEqual(result["checksum"]["diagnostics"]["raw"], 1)
        for text in (tests.replace("`zstd`", "`unknown`"), library.replace("ruzstd", "missing"),
                     library.replace("1 error", "2 errors"), tests.replace(".tests", ""),
                     "error: unresolved\n" + library, "ERROR: build failed\n", ""):
            with self.assertRaises((RuntimeError, ValueError)):
                diagnostics(text, "//lib", "//dep", "//cpu")

    def test_bad_archive_members(self):
        with tempfile.TemporaryDirectory() as d:
            folder = Path(d)
            (folder / "src").mkdir()
            (folder / "src/lib.rs").write_bytes(b"code")
            path = folder / "source.tar.gz"
            for extra, kind, content in [
                ("src/lib.rs", tarfile.REGTYPE, b"code"),
                ("src/other.rs", tarfile.REGTYPE, b"more"),
                ("decodecorpus_files/bad", tarfile.SYMTYPE, b""),
                ("dict_tests/../escaped", tarfile.REGTYPE, b"no"),
                ("fuzz/artifacts/copy", tarfile.LNKTYPE, b""),
            ]:
                with tarfile.open(path, "w:gz") as tar:
                    for name, typ, data in [("src/lib.rs", tarfile.REGTYPE, b"code"), (extra, kind, content)]:
                        entry = tarfile.TarInfo(f"zstd-rs-{COMMIT}/ruzstd/{name}")
                        entry.type = typ
                        entry.size = len(data)
                        tar.addfile(entry, BytesIO(data))
                with self.assertRaisesRegex(ValueError, "invalid upstream|sources differ"):
                    recover(folder, path)
                self.assertEqual({p.name for p in folder.iterdir()}, {"src", "source.tar.gz"})
