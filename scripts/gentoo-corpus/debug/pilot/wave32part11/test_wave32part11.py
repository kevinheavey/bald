"""Run directly, optionally with WAVE32PART11_MIRROR set for real-source review."""

import io
import json
import os
import subprocess
import sys
import tarfile
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

from extract_wave32part11 import NOTE, NOTE_SHA, TARGETS, members, notices, prepare, sha

MIRROR = os.environ.get("WAVE32PART11_MIRROR")
REVIEWER = Path(__file__).resolve().parents[2] / "review_notices.py"


class Wave32Part11(unittest.TestCase):
    def test_original_bytes(self):
        data = b"int a;\r\n/* Copyright A */\r\n// GPL-2\r\n// or later\r\n"
        self.assertEqual(
            list(notices(data)), [(8, b"/* Copyright A */"), (27, data[27:])]
        )
        self.assertEqual(list(notices(b"/* no permission to access quota */")), [])

    def test_ambiguous_or_indirect(self):
        for names in (["p/a", "p/a"], ["p/../a"], ["p/link"]):
            buf = io.BytesIO()
            with tarfile.open(fileobj=buf, mode="w") as archive:
                for name in names:
                    entry = tarfile.TarInfo(name)
                    if name.endswith("link"):
                        entry.type = tarfile.SYMTYPE
                    archive.addfile(entry)
            with self.assertRaises(ValueError):
                members(buf.getvalue(), "p")

    def test_bad_manifest(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "SHA256SUMS").write_bytes(b"changed")
            with self.assertRaisesRegex(ValueError, "SHA-256 mismatch"):
                prepare(root / "out", root)

    @unittest.skipUnless(MIRROR, "requires the pinned source mirror")
    def test_pin_drift(self):
        with tempfile.TemporaryDirectory() as tmp:
            target = next(iter(TARGETS.values()))
            with (
                patch.dict(target, members_sha256="0" * 64),
                self.assertRaisesRegex(ValueError, "member or excerpt mismatch"),
            ):
                prepare(Path(tmp) / "out", Path(MIRROR))

    @unittest.skipUnless(MIRROR, "requires the pinned source mirror")
    def test_real_sources(self):
        with tempfile.TemporaryDirectory() as tmp:
            work = Path(tmp)
            out = work / "private"
            owners = prepare(out, Path(MIRROR))["owners"]
            self.assertEqual(len(owners), 9)
            rows = json.loads((out / "members.json").read_bytes())
            recipes = [
                {"cpv": c, "effective": {"LICENSE": o["license"]}}
                for c, o in owners.items()
            ]
            (work / "recipes").write_text(json.dumps(recipes))
            (work / "base").write_text("[]")
            stage = work / "stage"
            run = subprocess.run(
                [
                    sys.executable,
                    REVIEWER,
                    "--recipes",
                    work / "recipes",
                    "--base-recipes",
                    work / "base",
                    "--evidence",
                    out / "owners.json",
                    "--sources",
                    out / "sources",
                    "--captures",
                    work,
                    "--out",
                    stage,
                ],
                check=False,
                stdout=subprocess.PIPE,
            )
            self.assertEqual(run.returncode, 1)
            report = json.loads(run.stdout)
            self.assertTrue(report["review_required"])
            perl = "dev-perl/perl-headers-0.0.2"
            self.assertCountEqual(
                report["issues"],
                [f"{perl}: missing upstream attribution"]
                + [
                    f"{cpv}: {issue}"
                    for cpv in owners
                    for issue in ("unknown RESTRICT", "no selected records")
                ],
            )
            notices_dir = stage / "notices"
            self.assertEqual(
                sha((notices_dir / (NOTE + ".txt")).read_bytes()), NOTE_SHA
            )
            for cpv, owner in owners.items():
                self.assertFalse(report["owners"][cpv]["redistributable"])
                files = members(
                    (Path(MIRROR) / TARGETS[cpv]["archive"]).read_bytes(),
                    TARGETS[cpv]["root"],
                )
                for name, row in rows[cpv].items():
                    raw = files[name]
                    self.assertEqual(sha(raw), row["sha256"])
                    for ref in row.get("excerpts", []):
                        start = ref["offset"]
                        self.assertEqual(
                            (out / "sources" / ref["path"]).read_bytes(),
                            raw[start : start + ref["length"]],
                        )
                for token, ref in owner["texts"].items():
                    self.assertEqual(
                        sha((notices_dir / (token + ".txt")).read_bytes()),
                        ref["sha256"],
                    )
                if cpv == perl:
                    self.assertFalse(owner["upstream"])
                    continue
                body = (notices_dir / (cpv.replace("/", "__") + ".txt")).read_bytes()
                for ref in owner["upstream"]:
                    self.assertIn((out / "sources" / ref["path"]).read_bytes(), body)
                self.assertNotIn(b"As a special exception to the GNU", body)
                for key, phrases in {
                    "msmtp": [b"fetchmail 6.3.26", b"Alexander Peslyak"],
                    "redis-knot": [b"Rich Felker", b"Martin Mares"],
                    "libnetfilter": [b"WITH Linux-syscall-note"],
                    "rpcsvc": [b"Oracle America", b"Sun Microsystems"],
                    "astmanproxy": [b"software developed by Brian M. Clapper"],
                    "iaxmodem": [
                        b"need to get permission",
                        b"hope nobody objects",
                        b"Silicon Graphics",
                    ],
                    "openntpd": [b"Henning Brauer", b"Redistribution and use"],
                    "fastjet": [
                        b"CMPPlugin code",
                        b"GHSAlgo code",
                        b"IFNPlugin code",
                        b"License v3",
                    ],
                }.items():
                    if key in cpv:
                        for phrase in phrases:
                            self.assertIn(phrase, body, cpv)


if __name__ == "__main__":
    unittest.main()
