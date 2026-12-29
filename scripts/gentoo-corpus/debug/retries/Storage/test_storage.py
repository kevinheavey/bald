"""Storage controls. Set STORAGE_RUN to exercise a completed offline retry."""
import json
import os
from pathlib import Path
import tempfile
import unittest

import retry
import verify


class Storage(unittest.TestCase):
    def test_exact_targets(self):
        self.assertEqual(set(retry.LOCK), set(verify.OUTPUTS))
        for cpv, recipe in retry.LOCK.items():
            self.assertEqual(recipe["archive"]["cpv"], cpv)
            self.assertIn("/d816a027f196fc4fa25e17e3fa50815deac0e394/distfiles/",
                          recipe["archive"]["url"])
            self.assertEqual([Path(k).stem for k in recipe["files"] if k.endswith(".ebuild")],
                             [cpv.split("/")[1]])

    def test_compile_helper(self):
        baseline = 'debug) flags="-O0 -g -pipe" ;;'
        for cpv, flags in retry.FLAGS.items():
            self.assertEqual(retry.compile_helper(baseline, cpv), f'debug) flags="{flags}" ;;')
            with self.assertRaises(ValueError):
                retry.compile_helper(baseline * 2, cpv)

    def test_offline_corruption(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "binary"
            path.write_bytes(b"wrong")
            with self.assertRaisesRegex(ValueError, "sha256"):
                retry.obtain(path, "", retry.LOCK["sys-apps/duc-1.4.5"]["binary"]["sha256"], False)

    def test_only_probes(self):
        cpv = "dev-db/libiodbc-3.52.15-r1"
        archive = retry.LOCK[cpv]["archive"]["file"]
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            links = root / "records/links-bfd"
            links.mkdir(parents=True)
            (root / "status").write_text("0")
            (root / "records/installed.json").write_text(json.dumps(dict(target=cpv, input_owners={})))
            (root / "effective.json").write_text(json.dumps(dict(
                A=archive, USE=retry.LOCK[cpv]["release_use"], LDFLAGS=verify.gate.LDFLAGS,
                CFLAGS="-O0 -g -pipe -std=gnu17", CXXFLAGS="-O0 -g -pipe -std=gnu17")))
            (root / "archives").write_text("wrong")
            with self.assertRaisesRegex(ValueError, "compile A"):
                verify.verify(root, cpv)
            (root / "archives").write_text(archive)
            (links / "probe.json").write_text(json.dumps(dict(
                cwd=f"/var/tmp/portage/{cpv}/work", output="iodbctest", flavor="bfd",
                exit=0, env={"EBUILD_PHASE": "configure"})))
            with self.assertRaisesRegex(ValueError, "missing outputs"):
                verify.verify(root, cpv)

    @unittest.skipUnless(os.getenv("STORAGE_RUN"), "needs completed Storage captures")
    def test_captures(self):
        for cpv in retry.LOCK:
            with self.subTest(cpv=cpv):
                root = Path(os.environ["STORAGE_RUN"]).resolve() / "recaptured" / cpv.replace("/", "__")
                report = verify.verify(root, cpv)
                self.assertEqual(report, json.loads((root / "storage.json").read_bytes()))
                self.assertEqual(report["replay"], "not run")
                self.assertIn("configure probe", report["excluded"].values())
                self.assertTrue(report["objects"])
                for obj in report["objects"].values():
                    for producer in obj["producers"]:
                        self.assertIn("-O0", producer.split())
                        self.assertIn("-g", producer.split())


if __name__ == "__main__":
    unittest.main()
