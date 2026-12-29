"""Focused offline checks for the LegacyC retry."""
import hashlib
import tempfile
import unittest
from pathlib import Path

import retry
import vdb


class LegacyCTest(unittest.TestCase):
    def test_only_cflags(self):
        line = 'printf ... "$flags" "$flags" "$flags" >> /etc/portage/make.conf'
        self.assertEqual(retry.compile_script(line, "baseline"), line)
        self.assertEqual(retry.compile_script(line, "gnu17"),
                         'printf ... "$flags" "$flags -std=gnu17" "$flags" >> /etc/portage/make.conf')
        with self.assertRaises(ValueError):
            retry.compile_script("other", "gnu17")
        with self.assertRaises(ValueError):
            retry.compile_script(line, "gnu89")

    def test_accessor_scope(self):
        original = 'printf ... "$flags" "$flags" "$flags"\nstart=$(date +%s)'
        patched = retry.compile_script(original, "accessor")
        self.assertIn('test "$cpv" = ' + retry.VOICE, patched)
        self.assertEqual(patched.count("getcurx(win)"), 12)
        self.assertNotIn("getcurx", retry.compile_script(original, "gnu17"))

    def test_effective(self):
        flags = "-O0 -g -pipe -std=gnu17 -fomit-frame-pointer"
        retry.verify_flags({"CFLAGS": flags}, "gnu17")
        for extra in ("-O2", "-g0", "-std=gnu89", "-fpermissive"):
            with self.assertRaises(ValueError):
                retry.verify_flags({"CFLAGS": flags + " " + extra}, "gnu17")

    def test_changed_archive(self):
        with tempfile.TemporaryDirectory() as temp:
            path = Path(temp) / "archive"
            path.write_bytes(b"changed")
            with self.assertRaises(ValueError):
                retry.check(path, hashlib.sha256(b"original").hexdigest())

    def test_vdb(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            cpv = "cat/lib-1"
            dep = root / cpv
            dep.mkdir(parents=True)
            rows = [[cpv, {"USE": "amd64", "BINPKGMD5": "123"}]]
            (dep / "USE").write_text("amd64\n")
            (dep / "BINPKGMD5").write_text("123")
            vdb.verify(root, rows)
            (dep / "USE").write_text("amd64 debug")
            with self.assertRaises(ValueError):
                vdb.verify(root, rows)
            with self.assertRaises(ValueError):
                vdb.verify(root, [])


if __name__ == "__main__":
    unittest.main()
