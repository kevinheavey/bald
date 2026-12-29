"""Run unit tests and optionally exercise every archive and the local reviewer."""

import argparse
import io
import json
import sys
import tarfile
import tempfile
import unittest
from pathlib import Path

from extract_wave32part06 import HERE, digest, fingerprint, prepare, ranges, scan

sys.path.insert(0, str(HERE.parents[1]))
import review_notices


class Wave32Part06(unittest.TestCase):
    def test_embedded_exception(self):
        data = b"/* Copyright A */\r\nint i;\r\n/* special exception\r\nterms */\r\n"
        self.assertEqual(ranges(data), "1-1 3-4")
        self.assertEqual(ranges(b"// Copyright B\n// terms\nint i;"), "1-2")
        self.assertEqual(ranges(b"int i;"), "")

    def test_member_identity(self):
        def inventory(*contents):
            stream = io.BytesIO()
            with tarfile.open(fileobj=stream, mode="w") as tar:
                for data in contents:
                    item = tarfile.TarInfo("root/a.c")
                    item.size = len(data)
                    tar.addfile(item, io.BytesIO(data))
            row = {"root": "root", "members": {"a.c": "1-1"}}
            return fingerprint(scan(stream.getvalue(), row)[0])

        self.assertNotEqual(inventory(b"a\nb"), inventory(b"a\nc"))
        with self.assertRaisesRegex(ValueError, "missing members"):
            inventory()
        with self.assertRaisesRegex(ValueError, "regular member"):
            inventory(b"a", b"a")


def integration(cache, root):
    case = unittest.TestCase()
    source = root / "source"
    prepare(cache, source)
    raw = (source / "owners.json").read_bytes()
    case.assertEqual(digest(raw), "f3cb1f1eb01f998ff9fad455a003cd2dd8ec51b31b2fae241e39163523118a48")
    evidence = json.loads(raw)
    owners = evidence["owners"]
    index = json.loads((source / "members.json").read_bytes())
    case.assertEqual(len(owners), 9)
    case.assertEqual(index.keys(), owners.keys())
    case.assertEqual(sum(map(len, index.values())), 520)
    case.assertEqual(sum(not f["lines"] for files in index.values() for f in files.values()), 96)
    evidence["packages"] = {}
    recipes = [
        {"cpv": cpv, "effective": {"LICENSE": info["license"]}}
        for cpv, info in owners.items()
    ]
    args = argparse.Namespace(
        sources=source, captures=root, public_part=None, out=root / "stage",
        recipes=root / "recipes", base_recipes=root / "base", evidence=root / "evidence",
    )
    args.recipes.write_text(json.dumps(recipes))
    args.base_recipes.write_text("[]")
    args.evidence.write_text(json.dumps(evidence))
    report = review_notices.review(args)
    case.assertTrue(report["review_required"])
    case.assertCountEqual(report["issues"], [
        f"{cpv}: {issue}" for cpv in owners
        for issue in ("unknown RESTRICT", "no selected records")
    ])
    for cpv, info in owners.items():
        case.assertFalse(report["owners"][cpv]["redistributable"])
        body = (args.out / "notices" / (cpv.replace("/", "__") + ".txt")).read_bytes()
        for item in info["upstream"]:
            case.assertIn((source / item["path"]).read_bytes(), body)
        for token, item in info["texts"].items():
            case.assertEqual(report["files"][f"notices/{token}.txt"], item["sha256"])
        if "libsieve" in cpv or "mswatch" in cpv:
            case.assertIn(b"As a special exception, you may create a larger work", body)
        if "liboauth" in cpv:
            case.assertIn(b"permission to link the code", body)
            case.assertIn(b"Original SSLeay License", body)


if __name__ == "__main__":
    if len(sys.argv) == 3 and sys.argv[1] == "--integration":
        with tempfile.TemporaryDirectory() as folder:
            integration(Path(sys.argv.pop()), Path(folder))
        sys.argv.pop()
    unittest.main()
