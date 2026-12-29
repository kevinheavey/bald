"""Run offline checks, optionally against the populated private cache."""

import io
import json
import os
import subprocess
import sys
import tarfile
import tempfile
import unittest
from pathlib import Path

from extract_wave32part02 import (
    HERE,
    TARGETS,
    comments,
    digest,
    fingerprint,
    members,
    prepare,
)


class Wave32Part02(unittest.TestCase):
    def test_late_exception_and_original_bytes(self):
        block = b"/* special exception\r\nterms */"
        self.assertEqual(
            list(comments(b"int x; " + block)), [(f".B7-{7 + len(block)}", block)]
        )

    def test_full_member_identity(self):
        data = {"a.c": b"/* copyright */\n"}
        self.assertNotEqual(fingerprint(data), fingerprint({"b.c": data["a.c"]}))
        self.assertNotEqual(fingerprint(data), fingerprint({"a.c": data["a.c"] + b"x"}))

    def test_archive_rejections(self):
        row = {"root": "pkg", "members": {"COPYING": "all"}}
        for names in [
            [],
            ["COPYING", "COPYING"],
            ["COPYING", "../a.c"],
            ["COPYING", "link.h"],
        ]:
            with self.subTest(names=names), io.BytesIO() as buf:
                with tarfile.open(fileobj=buf, mode="w") as tar:
                    for name in names:
                        item = tarfile.TarInfo("pkg/" + name)
                        if name == "link.h":
                            item.type = tarfile.SYMTYPE
                            item.linkname = "COPYING"
                        tar.addfile(item)
                with self.assertRaises(ValueError):
                    members(buf.getvalue(), row)

    @unittest.skipUnless(os.getenv("WAVE32PART02_CACHE"), "set WAVE32PART02_CACHE")
    def test_pinned_sources_and_reviewer(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            source = root / "source"
            prepare(Path(os.environ["WAVE32PART02_CACHE"]), source)
            for key, expected in [
                (
                    "owners",
                    "5cd424b758c0067d39b027482463f9c72592ba298178566ef2f3c76d7a9bdccf",
                ),
                (
                    "inventory",
                    "0350844bab7f56c38bbd731156fb37ee39b26409a34d7bd06a34ed382d3899c3",
                ),
            ]:
                self.assertEqual(
                    digest((source / (key + ".json")).read_bytes()), expected
                )
            evidence = json.loads((source / "owners.json").read_bytes())
            evidence["packages"] = {}
            recipes = [
                {"cpv": r["cpv"], "effective": {"LICENSE": r["license"]}}
                for r in TARGETS
            ]
            cmd = [sys.executable, HERE.parents[1] / "review_notices.py"]
            for key, data in [
                ("recipes", recipes),
                ("base-recipes", []),
                ("evidence", evidence),
            ]:
                (root / key).write_text(json.dumps(data))
                cmd.extend(["--" + key, root / key])
            stage = root / "stage"
            cmd.extend(["--captures", root, "--sources", source, "--out", stage])
            result = subprocess.run(cmd, stdout=subprocess.PIPE)
            self.assertEqual(result.returncode, 1)
            draft = json.loads(result.stdout)
            self.assertTrue(draft["review_required"])
            self.assertEqual(len(draft["owners"]), 9)
            self.assertCountEqual(
                draft["issues"],
                [
                    f"{cpv}: {issue}"
                    for cpv in evidence["owners"]
                    for issue in ("unknown RESTRICT", "no selected records")
                ],
            )
            for cpv, owner in evidence["owners"].items():
                self.assertFalse(draft["owners"][cpv]["redistributable"])
                notices = stage / "notices"
                body = (notices / (cpv.replace("/", "__") + ".txt")).read_bytes()
                for item in owner["upstream"]:
                    self.assertIn((source / item["path"]).read_bytes(), body)
                for token, item in owner["texts"].items():
                    self.assertEqual(
                        digest((notices / (token + ".txt")).read_bytes()),
                        item["sha256"],
                    )
                if cpv.startswith(("games-puzzle/", "net-misc/inetutils-")):
                    self.assertIn(b"This special exception was added", body)


if __name__ == "__main__":
    unittest.main()
