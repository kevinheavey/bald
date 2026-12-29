"""Offline checks. Pass a populated cache and pinned reviewer for integration."""

import argparse
import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

from extract_part3 import TARGETS, digest, excerpts, load, prepare


class Pilot3(unittest.TestCase):
    def test_ranges(self):
        self.assertEqual(
            list(excerpts(b"a\r\nb\nc", "1-1 3-3")),
            [(".L1-1", b"a\r\n"), (".L3-3", b"c")],
        )
        with self.assertRaises(ValueError):
            list(excerpts(b"a", "1-2"))

    def test_wrong_archive(self):
        with self.assertRaises(ValueError):
            load(Path(__file__), "", TARGETS[0]["sha256"], False)


def integration(cache, reviewer, root):
    source = root / "source"
    prepare(cache, source)
    evidence = (source / "owners.json").read_bytes()
    # Freeze every selected path, excerpt digest and review note.
    expected = "760b0ed1b8341b4340b288f8b9ca094a43afd21276dc811f4eed25d9d309d311"
    case = unittest.TestCase()
    case.assertEqual(digest(evidence), expected)
    data = json.loads(evidence)
    case.assertEqual(len(data["owners"]), 7)
    data["packages"] = {}
    recipes = [
        {"cpv": row["cpv"], "effective": {"LICENSE": row["license"]}}
        for row in TARGETS
    ]
    args = [sys.executable, str(reviewer)]
    for key, value in (("recipes", recipes), ("base-recipes", []), ("evidence", data)):
        path = root / key
        path.write_text(json.dumps(value))
        args.extend(["--" + key, str(path)])
    stage = root / "stage"
    args.extend(["--captures", root, "--sources", source, "--out", stage])
    result = subprocess.run(args, stdout=subprocess.PIPE)
    case.assertEqual(result.returncode, 1)
    report = json.loads(result.stdout)
    case.assertCountEqual(
        report["issues"],
        [
            f"{cpv}: {issue}"
            for cpv in data["owners"]
            for issue in ("unknown RESTRICT", "no selected records")
        ],
    )
    case.assertTrue(report["review_required"])
    for cpv, owner in data["owners"].items():
        case.assertFalse(report["owners"][cpv]["redistributable"])
        notice = stage / "notices" / (cpv.replace("/", "__") + ".txt")
        body = notice.read_bytes()
        for item in owner["upstream"]:
            case.assertIn((source / item["path"]).read_bytes(), body)
        for token, item in owner["texts"].items():
            case.assertEqual(digest((stage / "notices" / (token + ".txt")).read_bytes()), item["sha256"])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--integration", nargs=2, type=Path, metavar=("CACHE", "REVIEWER"))
    options = parser.parse_args()
    if options.integration:
        with tempfile.TemporaryDirectory() as directory:
            integration(*options.integration, Path(directory))
    unittest.main(argv=[sys.argv[0]])
