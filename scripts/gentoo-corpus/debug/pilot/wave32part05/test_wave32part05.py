"""Offline tests, including the nine archives when WAVE32_05_CACHE is set."""

import json
import os
import subprocess
import sys
import tarfile
import tempfile
import unittest
from pathlib import Path

from extract05 import TARGETS, collect, digest, load, prepare, select


class TestWave32Part05(unittest.TestCase):
    def test_ranges(self):
        row = {"whole": [], "lines": {"doc": "2-2"}}
        self.assertEqual(list(select("doc", b"a\r\nb\r\n", row)), [(3, 6)])
        with self.assertRaises(ValueError):
            list(select("doc", b"a", row))
        self.assertEqual(
            list(select("x.c", b"/* Copyright */\nint x;", row)), [(0, 15)]
        )

    def test_cache_mismatch(self):
        with self.assertRaises(ValueError):
            load(Path(__file__), "", TARGETS[0]["sha256"], False)

    @unittest.skipUnless(os.getenv("WAVE32_05_CACHE"), "set WAVE32_05_CACHE")
    def test_archives(self):
        cache = Path(os.environ["WAVE32_05_CACHE"])
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            source = root / "source"
            prepare(cache, source)
            evidence = (source / "owners.json").read_bytes()
            self.assertEqual(
                digest(evidence),
                "89fce9f32af49c64624d10a5ef867f9857748db8392f50be93a95be5ba5e54d2",
            )
            data = json.loads(evidence)
            members = json.loads((source / "members.json").read_bytes())["members"]
            self.assertEqual(len(members), 9)
            for row in TARGETS:
                cpv = row["cpv"]
                files = members[cpv]
                upstream = data["owners"][cpv]["upstream"]
                blocks = {
                    x["sha256"]: (source / x["path"]).read_bytes() for x in upstream
                }
                with tarfile.open(cache / row["file"]) as tar:
                    for name, record in files.items():
                        raw = tar.extractfile(row["root"] + "/" + name).read()
                        self.assertEqual(digest(raw), record["sha256"])
                        self.assertTrue(record.get("gap") or record["ranges"])
                        self.assertTrue(
                            record.get("exception_in_selection", True), name
                        )
                        for a, b, key in record["ranges"]:
                            self.assertEqual(raw[a:b], blocks[key])
                body = b"\n".join(blocks.values())
                if cpv.startswith("net-misc/mosh-"):
                    self.assertIn(b"also delete it here.", body)
                    self.assertIn(b"any OCB-related IP", body)
                    self.assertIn("gap", files["src/crypto/ocb_openssl.cc"])
                if cpv.startswith("mail-filter/"):
                    self.assertIn(b"version 1.24 of Bison", body)
            row = TARGETS[0]
            with self.assertRaisesRegex(ValueError, "member hashes"):
                collect(
                    (cache / row["file"]).read_bytes(),
                    dict(row, members_sha256="0" * 64),
                    lambda *_: None,
                )
            self.check_reviewer(root, source, data)

    def check_reviewer(self, root, source, data):
        data["packages"] = {}
        recipes = [
            {"cpv": r["cpv"], "effective": {"LICENSE": r["license"]}} for r in TARGETS
        ]
        stage = root / "stage"
        args = [
            sys.executable,
            str(Path(__file__).resolve().parents[2] / "review_notices.py"),
            "--captures",
            str(root),
            "--sources",
            str(source),
            "--out",
            str(stage),
        ]
        for key, value in (
            ("recipes", recipes),
            ("base-recipes", []),
            ("evidence", data),
        ):
            path = root / key
            path.write_text(json.dumps(value))
            args.extend(["--" + key, str(path)])
        result = subprocess.run(args, stdout=subprocess.PIPE)
        self.assertEqual(result.returncode, 1)
        report = json.loads(result.stdout)
        self.assertCountEqual(
            report["issues"],
            [
                f"{cpv}: {issue}"
                for cpv in data["owners"]
                for issue in ("unknown RESTRICT", "no selected records")
            ],
        )
        self.assertTrue(report["review_required"])
        for cpv, owner in data["owners"].items():
            self.assertFalse(report["owners"][cpv]["redistributable"])
            body = (stage / "notices" / (cpv.replace("/", "__") + ".txt")).read_bytes()
            for item in owner["upstream"]:
                self.assertIn((source / item["path"]).read_bytes(), body)
            for token, item in owner["texts"].items():
                self.assertEqual(
                    digest((stage / "notices" / (token + ".txt")).read_bytes()),
                    item["sha256"],
                )


if __name__ == "__main__":
    unittest.main()
