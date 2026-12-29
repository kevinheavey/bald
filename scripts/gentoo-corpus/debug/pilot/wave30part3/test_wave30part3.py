"""Run with WAVE30_CACHE for a complete offline replay."""

import io
import json
import os
from pathlib import Path
import subprocess
import sys
import tarfile
import tempfile
import unittest

from extract_wave30part3 import TARGETS, build, collect, selections, sha, verified

CACHE = os.environ.get("WAVE30_CACHE")
REVIEWER = Path(__file__).resolve().parents[2] / "review_notices.py"


class Wave30Part3(unittest.TestCase):
    def test_original_bytes(self):
        notice = b"/* Copyright \xff\r\n * special exception */\r\n"
        data = b"#define A\n" + notice + b"int a;\n"
        self.assertEqual(list(selections("a.c", data, {})), [(".L2-3", notice)])
        with self.assertRaises(ValueError):
            list(selections("a.c", data, {"a.c": "1-5"}))

    def test_reject_bad_cache(self):
        path = Path(__file__)
        with self.assertRaisesRegex(ValueError, "cache mismatch"):
            verified(path.parent, "", path.name, sha(b"wrong"), False)

    def test_reject_duplicate_and_link(self):
        for types in [[tarfile.REGTYPE] * 2, [tarfile.SYMTYPE]]:
            buf = io.BytesIO()
            with tarfile.open(fileobj=buf, mode="w") as archive:
                for kind in types:
                    item = tarfile.TarInfo("src/COPYING")
                    item.type = kind
                    archive.addfile(item)
            with self.assertRaises(ValueError):
                collect(buf.getvalue(), {"root": "src"}, lambda *args: None)

    @unittest.skipUnless(CACHE, "set WAVE30_CACHE to the verified cache")
    def test_replay(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            cache = Path(CACHE)
            first, second = root / "first", root / "second"
            build(cache, first)
            build(cache, second)

            def snapshot(folder):
                return {p.relative_to(folder): sha(p.read_bytes())
                        for p in folder.rglob("*") if p.is_file()}

            self.assertEqual(snapshot(first), snapshot(second))
            raw = (first / "owners.json").read_bytes()
            self.assertEqual(sha(raw), "36584c8f5b750f6f4038459771a2214e6c64eda1b4e7ca82e3d31e3ff6175c63")
            draft = json.loads(raw)
            self.assertEqual(len(draft["owners"]), 11)
            self.assertEqual(draft.keys() & {"packages", "approved"}, set())
            self.check_origins(cache, first / "sources", draft)
            self.check_review(root, first / "sources", draft)

    def check_origins(self, cache, sources, draft):
        for cpv, owner in draft["owners"].items():
            self.assertNotIn("restrict", owner)
            origin = draft["provenance"][cpv]
            notices = {i["sha256"]: (sources / i["path"]).read_bytes()
                       for i in owner["upstream"]}
            self.assertEqual(set(notices), {i["sha256"] for i in origin["excerpts"]})
            with tarfile.open(cache / origin["archive"]) as archive:
                for name, digest in origin["generators"].items():
                    self.assertEqual(sha(archive.extractfile(name).read()), digest)
                for row in origin["excerpts"]:
                    name = row["member"]
                    if name.startswith("gentoo/"):
                        data = (cache / name).read_bytes()
                    else:
                        self.assertTrue(archive.getmember(name).isfile())
                        data = archive.extractfile(name).read()
                    self.assertEqual(sha(data), row["member_sha256"])
                    if row["lines"] != "all":
                        start, end = map(int, row["lines"].split("-"))
                        data = b"".join(data.splitlines(True)[start - 1:end])
                    self.assertEqual(data, notices[row["sha256"]], name)

    def check_review(self, root, sources, draft):
        recipes = [{"cpv": k, "effective": {"LICENSE": v["license"]}}
                   for k, v in TARGETS.items()]
        stage = root / "stage"
        args = [sys.executable, str(REVIEWER), "--captures", root,
                "--sources", sources, "--out", stage]
        for key, value in (("recipes", recipes), ("base-recipes", []),
                           ("evidence", dict(draft, packages={}))):
            path = root / key
            path.write_text(json.dumps(value))
            args.extend(["--" + key, path])
        result = subprocess.run(args, stdout=subprocess.PIPE)
        self.assertEqual(result.returncode, 1)
        report = json.loads(result.stdout)
        self.assertTrue(report["review_required"])
        self.assertCountEqual(report["issues"], [
            f"{cpv}: {issue}" for cpv in TARGETS
            for issue in ("unknown RESTRICT", "no selected records")
        ])
        for cpv, owner in draft["owners"].items():
            self.assertFalse(report["owners"][cpv]["redistributable"])
            self.assertTrue(any(owner["exceptions"][0] in w for w in report["warnings"]))
            parts = [cpv.encode(), owner["license"].encode()]
            for item in owner["upstream"]:
                path = sources / item["path"]
                parts.extend([path.name.encode(), path.read_bytes()])
            notice = stage / "notices" / (cpv.replace("/", "__") + ".txt")
            self.assertEqual(notice.read_bytes(), b"\n\n".join(parts))
            for token, item in owner["texts"].items():
                text = stage / "notices" / (token + ".txt")
                self.assertEqual(text.read_bytes(), (sources / item["path"]).read_bytes())


if __name__ == "__main__":
    unittest.main()
