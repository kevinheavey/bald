"""Offline checks. Pass a populated cache for integration."""

import argparse
import io
import json
import tarfile
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

from extract_wave30part5 import HERE, TARGETS, digest, excerpts, load, prepare, selected


class Wave30Part5(unittest.TestCase):
    def test_members(self):
        row = {"root": "src", "members": {"notice": "all"}}
        for kinds in ([], [tarfile.SYMTYPE], [tarfile.REGTYPE] * 2):
            stream = io.BytesIO()
            with tarfile.open(fileobj=stream, mode="w") as archive:
                for kind in kinds:
                    entry = tarfile.TarInfo("src/notice")
                    entry.type = kind
                    archive.addfile(entry)
            with self.assertRaises(ValueError):
                list(selected(stream.getvalue(), row))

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
    expected = "4584667bd815b249396431df0b42b841745ecf1165c1bc8b5c6000d6143a2b9d"
    case = unittest.TestCase()
    case.assertEqual(digest(evidence), expected)
    data = json.loads(evidence)
    case.assertEqual(len(data["owners"]), 11)
    repeat = root / "repeat"
    prepare(cache, repeat)
    case.assertEqual((repeat / "owners.json").read_bytes(), evidence)
    for path in source.rglob("*"):
        if path.is_file():
            case.assertEqual(path.read_bytes(), (repeat / path.relative_to(source)).read_bytes())

    for row in TARGETS:
        owner = data["owners"][row["cpv"]]
        case.assertEqual(set(owner), {"license", "upstream", "texts", "exceptions"})
        with tarfile.open(cache / row["file"]) as archive:
            for item in owner["upstream"] + list(owner["texts"].values()):
                relative = Path(item["path"]).relative_to("wave30part5")
                if relative.parts[0] == "notices":
                    continue
                name, _, span = str(relative).partition(".L")
                case.assertEqual(relative.parts[0], row["root"])
                raw = archive.extractfile(name).read()
                if span:
                    first, last = map(int, span.split("-"))
                    raw = b"".join(raw.splitlines(True)[first - 1:last])
                case.assertEqual(raw, (source / item["path"]).read_bytes())
                if name.endswith(".wam") and span == "1-2":
                    case.assertIn(name.split("/", 1)[1][:-3] + "pl", row["members"])
                    case.assertTrue(raw.startswith(b"% compiler: GNU Prolog 1.5.0"))
                    case.assertIn(b"% file    : " + relative.name.split(".wam")[0].encode() + b".pl", raw)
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
    parser.add_argument("--integration", type=Path, metavar="CACHE")
    options = parser.parse_args()
    if options.integration:
        with tempfile.TemporaryDirectory() as directory:
            integration(options.integration, HERE.parents[1] / "review_notices.py", Path(directory))
    unittest.main(argv=[sys.argv[0]])
