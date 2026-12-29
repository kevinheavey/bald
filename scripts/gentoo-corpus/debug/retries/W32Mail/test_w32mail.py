import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

from mail_retry import LOCK, EXTRA, stager
from verify_mail import producers, settings, verify


class MailTests(unittest.TestCase):
    def test_scope_and_hashes(self):
        stage = stager()
        self.assertEqual(set(stage.LOCK["packages"]), {
            "mail-filter/exim-geoip-0.1-r1", "mail-filter/gld-1.7-r4",
            "mail-filter/mapson-3.3.1", "net-mail/asmail-2.1-r4"})
        deps = set()
        for cpv, r in LOCK["packages"].items():
            self.assertEqual(r["flags"], "-O0 -g -pipe")
            self.assertTrue(r["archive"]["url"].endswith("/" + r["archive"]["file"]))
            self.assertTrue(any(f.endswith("/" + cpv.split("/")[1] + ".ebuild")
                                for f in r["files"]))
            deps.update(r["dependencies"])
            for value in [*r["files"].values(), r["archive"]["sha256"],
                          r["tree_manifest_sha256"]]:
                self.assertRegex(value, "^[0-9a-f]{64}$")
        self.assertEqual(deps, set(LOCK["objects"]))
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "corrupt"
            path.write_bytes(b"wrong")
            for _, url, digest in EXTRA.values():
                with self.assertRaisesRegex(ValueError, "sha256 mismatch"):
                    stage.obtain(path, url, digest, False)

    def test_settings(self):
        for cpv, r in LOCK["packages"].items():
            a = r["archive"]["file"]
            env = dict(CFLAGS=r["flags"], CXXFLAGS=r["flags"], USE=r["release_use"], A=a)
            settings(cpv, env, a)
            for key in env:
                with self.assertRaises(ValueError):
                    settings(cpv, dict(env, **{key: env[key] + " wrong"}), a)
            with self.assertRaises(ValueError):
                settings(cpv, env, "other.tar")

    def test_producers(self):
        line = "DW_AT_producer : GNU C17 -g -O0"
        self.assertEqual(producers(line), 1)
        for bad in ["", "DW_AT_producer : -O0", line + " -O2", line + " -g0",
                    line + "\n" + line + " -Os"]:
            with self.assertRaises(ValueError):
                producers(bad)

    def test_probe_only(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            links = root / "records/links-bfd"
            links.mkdir(parents=True)
            cpv = "mail-filter/mapson-3.3.1"
            r = LOCK["packages"][cpv]
            a = r["archive"]["file"]
            (root / "archives").write_text(a)
            (root / "effective.json").write_text(json.dumps(dict(
                A=a, CFLAGS=r["flags"], CXXFLAGS=r["flags"], USE=r["release_use"])))
            (root / "status").write_text("0")
            (root / "records/installed.json").write_text('{"packages":[]}')
            (links / "probe.json").write_text(json.dumps(dict(
                output="conftest", exit=0, output_sha256="a"*64)))
            with self.assertRaisesRegex(ValueError, "no target inputs"):
                verify(cpv, root)

    def test_reject_unassigned(self):
        result = subprocess.run([sys.executable, "-B", Path(__file__).with_name("mail_retry.py"),
                                 ".", "mail-filter/gld-1.7", "--fetch"], capture_output=True)
        self.assertEqual(result.returncode, 2)
        self.assertIn(b"distinct exact", result.stderr)


if __name__ == "__main__":
    unittest.main()
