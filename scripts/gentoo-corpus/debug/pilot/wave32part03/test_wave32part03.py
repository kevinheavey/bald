"""Run directly, setting WAVE32PART03_CACHE for the pinned integration test."""

import argparse
import io
import json
import os
from pathlib import Path
import tarfile
import tempfile
import unittest

import extract_wave32part03 as wave
import review_notices


class Wave32Part03(unittest.TestCase):
    def test_members(self):
        data = b"first\r\nsecond\r\n"
        target = {
            "root": "pkg", "ranges": {"2-2": "source.c"},
            "members_sha256": wave.sha(json.dumps({"source.c": wave.sha(data)}).encode()),
        }
        buf = io.BytesIO()
        with tarfile.open(fileobj=buf, mode="w") as archive:
            member = tarfile.TarInfo("pkg/source.c")
            member.size = len(data)
            archive.addfile(member, io.BytesIO(data))
        for payload in (buf.getvalue(), buf.getvalue().replace(b"first", b"FIRST")):
            with tarfile.open(fileobj=io.BytesIO(payload)) as archive:
                if b"FIRST" in payload:
                    with self.assertRaisesRegex(ValueError, "member digest mismatch"):
                        wave.selections(archive, target)
                else:
                    _, pieces = wave.selections(archive, target)
                    self.assertEqual(pieces, [("pkg/source.c.lines-2-2.txt", b"second\r\n")])

    def test_public_pin(self):
        with tempfile.TemporaryDirectory() as tmp:
            cache = Path(tmp)
            (cache / "part").mkdir()
            (cache / "part/SHA256SUMS").write_bytes(b"wrong part")
            with self.assertRaisesRegex(ValueError, "cache mismatch"):
                wave.verified(cache / "part", "", "SHA256SUMS", wave.PART_SUM, False)

    @unittest.skipUnless(os.getenv("WAVE32PART03_CACHE"), "requires pinned cache")
    def test_review(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            out = root / "review"
            wave.build(Path(os.environ["WAVE32PART03_CACHE"]), out)
            raw = (out / "evidence.json").read_bytes()
            self.assertEqual(
                wave.sha(raw),
                "e4b9bc0f3856ac2272da5ab9409cea8d4b91e9fe8bb0167f647ad2707d5db001",
            )
            evidence = json.loads(raw)
            owners = evidence["owners"]
            self.assertEqual(len(owners), 9)
            self.assertEqual(sum(len(o["upstream"]) for o in owners.values()), 345)
            gaps = {
                cpv: [name for name, m in a["members"].items() if not m["ranges"]]
                for cpv, a in evidence["archives"].items()
            }
            self.assertEqual(sum(map(len, gaps.values())), 154)
            self.assertEqual(gaps["net-misc/sntpd-3.1-r1"], ["src/logit.c", "src/server.c"])
            recipes = [
                {"cpv": cpv, "effective": {"LICENSE": info["license"]}}
                for cpv, info in owners.items()
            ]
            (root / "recipes").write_text(json.dumps(recipes))
            (root / "base").write_text("[]")
            (root / "input").write_text(json.dumps({"owners": owners, "packages": {}}))
            stage = root / "stage"
            draft = review_notices.review(argparse.Namespace(
                recipes=root / "recipes", base_recipes=root / "base",
                evidence=root / "input", public_part=None, sources=out / "sources",
                captures=root, out=stage,
            ))
            self.assertCountEqual(draft["issues"], [
                f"{cpv}: {issue}" for cpv in owners
                for issue in ("unknown RESTRICT", "no selected records")
            ])
            self.assertTrue(draft["review_required"])
            for owner in draft["owners"].values():
                self.assertFalse(owner["redistributable"])
            for name, phrase in (
                ("net-mail__fetchmail-6.6.8", b"does not apply to Apache"),
                ("net-mail__fetchmail-6.6.8", b"Bison parser skeleton"),
                ("Linux-syscall-note", b"normal system calls"),
                ("net-ftp__pure-ftpd-1.0.54", b"All advertising materials"),
                ("media-sound__cvoicecontrol-0.9_alpha-r2", b"intact and unchanged"),
                ("games-puzzle__mures-0.5-r2", b"Altered source versions"),
            ):
                self.assertIn(phrase, (stage / "notices" / (name + ".txt")).read_bytes())


if __name__ == "__main__":
    unittest.main()
