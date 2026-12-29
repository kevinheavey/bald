"""Offline checks. Optional integration checks use local, read-only snapshots."""

import json
import os
import tempfile
import unittest
from argparse import Namespace
from pathlib import Path

import review_notices as notices


def save(path, value):
    path.write_text(json.dumps(value))
    return path


class Notices(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        root = self.root = Path(tmp.name)
        self.cpv = cpv = "test/tiny-1"
        folder = root / "test__tiny-1/records/links-bfd"
        folder.mkdir(parents=True)
        record = save(
            folder / "link.json",
            {
                "inputs": [{"path": "a.o", "sha256": "1" * 64}],
                "response_files": [{"path": "@rsp", "sha256": "2" * 64}],
            },
        )
        self.record = record
        self.paths = {"a.o": cpv, "@rsp": cpv}
        self.flags = {"LICENSE": "MIT", "RESTRICT": ""}
        self.recipe = {"cpv": cpv, "effective": self.flags}
        self.info = {
            "license": "MIT",
            "upstream": [self.source("COPYING", b"Copyright XYZ\n")],
            "texts": {"MIT": self.source("MIT", b"Terms\n")},
        }
        self.evidence = {
            "owners": {cpv: self.info},
            "packages": {
                cpv: {
                    "approved": {
                        notices.sha(record.read_bytes()): {"input_owners": self.paths}
                    }
                }
            },
        }
        self.args = Namespace(
            captures=root,
            sources=root,
            recipes=root / "recipes",
            base_recipes=save(root / "base", []),
            evidence=root / "review",
            public_part=None,
            out=root / "out",
        )

    def run_review(self):
        save(self.args.recipes, [self.recipe])
        save(self.args.evidence, self.evidence)
        return notices.review(self.args)

    def source(self, name, data):
        (self.root / name).write_bytes(data)
        return {"path": name, "sha256": notices.sha(data)}

    def test_draft(self):
        draft = self.run_review()
        self.assertFalse(draft["issues"])
        self.assertIs(draft["owners"][self.cpv]["redistributable"], False)
        self.assertEqual(
            set(draft["files"]),
            {"LICENSES.md", "notices/test__tiny-1.txt", "notices/MIT.txt"},
        )
        out = self.args.out
        self.assertEqual(
            draft["files"],
            {
                str(p.relative_to(out)): notices.sha(p.read_bytes())
                for p in out.rglob("*")
                if p.is_file()
            },
        )
        self.assertIn(b"Copyright XYZ", (out / "notices/test__tiny-1.txt").read_bytes())
        with self.assertRaises(FileExistsError):
            self.run_review()

    def test_missing_evidence(self):
        self.flags.update(
            LICENSE="|| ( MIT GPL-2+ custom-exception )", RESTRICT="foo? ( fetch )"
        )
        self.info["upstream"] = []
        del self.paths["@rsp"]
        draft = self.run_review()
        for message in [
            "fetch",
            "attribution",
            "response_files",
            "GPL-2",
            "inconsistent",
        ]:
            self.assertIn(message, str(draft["issues"]))
        self.assertIn("exception", str(draft["warnings"]))
        self.assertEqual(draft["uncovered"][self.cpv][0][-1], "a.o")

    def test_changed_record(self):
        self.record.write_text("{}")
        self.assertIn("missing capture", str(self.run_review()["issues"]))

    def test_wrong_version(self):
        self.paths["a.o"] = "test/tiny-1-r1"
        self.assertIn("uncovered inputs", str(self.run_review()["issues"]))

    def test_corrupt(self):
        (self.root / "MIT").write_text("changed")
        with self.assertRaises(ValueError):
            self.run_review()
        self.assertFalse(self.args.out.exists())

    def test_unsafe(self):
        self.info["upstream"][0]["path"] = "../COPYING"
        with self.assertRaises(ValueError):
            self.run_review()

    def test_duplicate(self):
        save(self.args.base_recipes, [self.recipe])
        with self.assertRaises(ValueError):
            self.run_review()

    @unittest.skipUnless(os.getenv("NOTICES_PART"), "requires pinned part")
    def test_public(self):
        part = self.args.public_part = Path(os.environ["NOTICES_PART"])
        self.args.base_recipes = part / "base-recipes.json"
        for row in notices.decode(self.args.base_recipes.read_bytes()):
            self.evidence["owners"][row["cpv"]] = {"license": row["flags"]["LICENSE"]}
        self.info["texts"] = {}
        draft = self.run_review()
        self.assertEqual(sum("unknown RESTRICT" in i for i in draft["issues"]), 6)
        self.assertEqual(sum("missing upstream" in i for i in draft["issues"]), 3)
        self.assertEqual(len(draft["issues"]), 9)
        for name in [
            "glibc-2.43-LICENSES",
            "ncurses-6.5-COPYING",
            "zlib-1.4-LICENSE",
            "gcc-runtime-library-exception-3.1",
        ]:
            path = f"notices/{name}.txt"
            self.assertEqual(
                draft["files"][path], notices.sha((part / path).read_bytes())
            )

    @unittest.skipUnless(
        os.getenv("NOTICES_PACK"), "requires pinned pack fixture on PYTHONPATH"
    )
    def test_pack(self):
        from test_pack_recovery import Recovery

        fixture = Recovery("test_roundtrip")
        fixture.setUp()
        self.addCleanup(fixture.doCleanups)
        self.args.captures = fixture.root
        self.evidence["packages"] = fixture.review["packages"]
        self.recipe = notices.decode((fixture.meta / "recipes.json").read_bytes())[0]
        draft = self.run_review()
        self.assertFalse(draft["issues"])
        fixture.review["owners"] = draft["owners"]
        fixture.review["files"].update(draft["files"])
        for name in draft["files"]:
            (fixture.meta / name).write_bytes((self.args.out / name).read_bytes())
        # Synthetic fixture only. Use its existing independent clearance.
        self.assertFalse(draft["owners"][self.cpv]["redistributable"])
        fixture.review["owners"][self.cpv] = dict(
            draft["owners"][self.cpv], redistributable=fixture.owner["redistributable"]
        )
        self.assertEqual(fixture.run_pack(), 0)


if __name__ == "__main__":
    unittest.main()
