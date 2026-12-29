import hashlib
import json
import os
import tempfile
import unittest
from pathlib import Path

import extract_utilbase as util
import review_notices


class InventoryTests(unittest.TestCase):
    def setUp(self):
        self.real = "/usr/lib64/libuuid.so.1.3.0"
        self.alias = "/usr/lib64/libuuid.so"
        self.data = b"\x7fELFexample"
        self.files = {self.real: self.data}
        self.links = {self.alias: "libuuid.so.1.3.0"}
        md5 = hashlib.md5(self.data, usedforsecurity=False).hexdigest()
        self.contents = (
            f"obj {self.real} {md5} 123\nsym {self.alias} -> libuuid.so.1.3.0 123\n"
        ).encode()

    def test_alias_preserves_exact_path(self):
        rows = util.inventory(self.contents, self.files, self.links)
        self.assertEqual(rows[self.alias]["real_path"], self.real)
        self.assertEqual(rows[self.alias]["sha256"], util.sha(self.data))

    def test_missing_or_duplicate_claim(self):
        for contents in (b"", self.contents * 2, self.contents.splitlines()[0]):
            with self.assertRaises(ValueError):
                util.inventory(contents, self.files, self.links)

    def test_bad_link(self):
        for name in ("libuuid.so", "../lib64/libuuid.so.1.3.0", "missing.so"):
            with self.assertRaises(ValueError):
                util.inventory(
                    self.contents.replace(
                        b"-> libuuid.so.1.3.0", b"-> " + name.encode()
                    ),
                    self.files,
                    {self.alias: name},
                )

    def test_changed_bytes(self):
        with self.assertRaisesRegex(ValueError, "object mismatch"):
            util.inventory(self.contents, {self.real: self.data + b"x"}, self.links)

    def test_wrong_part(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "SHA256SUMS").write_bytes(b"")
            with self.assertRaisesRegex(ValueError, "SHA-256 mismatch"):
                util.stage(root, root / "out")
            self.assertFalse((root / "out").exists())


@unittest.skipUnless(os.getenv("UTILBASE_ROOT"), "set UTILBASE_ROOT to pinned mirror")
class IntegrationTests(unittest.TestCase):
    def test_real_inputs(self):
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp) / "stage"
            digest = util.stage(Path(os.environ["UTILBASE_ROOT"]), out)
            evidence = json.loads((out / "base-evidence.json").read_bytes())
            self.assertEqual(
                digest,
                "4b8e9a70d1f1f2d07d83f3516818d75072f2eb4d86dcabfb39d04bc560587c80",
            )
            self.assertEqual(evidence["base_recipes_sha256"], digest)
            self.assertEqual(len(evidence["missing_release_paths"]), 3)
            self.assertEqual(
                evidence["shared_paths"],
                {
                    "/usr/lib64/" + lib + suffix: util.CPV
                    for lib in ("libuuid", "libmount", "libblkid")
                    for suffix in (
                        ".so",
                        ".so.1",
                        ".so.1.3.0" if lib == "libuuid" else ".so.1.1.0",
                    )
                },
            )
            self.assertEqual(evidence["owners"][util.CPV]["restrict"], "test")
            self.assertEqual(list(evidence["owners"]), [util.CPV])
            self.assertEqual(evidence["pilot_cases"], [])
            self.assertEqual(len(evidence["installed_paths"]), 15)
            owner = evidence["owners"][util.CPV]
            self.assertEqual(len(owner["texts"]), 10)
            files = {
                item["path"]: review_notices.checked(out, item["path"], item["sha256"])
                for item in owner["upstream"] + list(owner["texts"].values())
            }
            self.assertIn(
                b"Theodore Ts'o", files[util.PF + "/libuuid/src/gen_uuid.c.header"]
            )
            for name in util.PARSERS:
                self.assertIn(
                    b"As a special exception", files[util.PF + "/" + name + ".header"]
                )
            self.assertTrue(evidence["gaps"])
            self.assertTrue(evidence["review_required"])


if __name__ == "__main__":
    unittest.main()
