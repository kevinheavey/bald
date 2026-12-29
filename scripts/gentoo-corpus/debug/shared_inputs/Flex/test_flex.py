"""Run with the content-addressed release cache as the only argument."""

import json
import sys
import tempfile
import unittest
from argparse import Namespace
from pathlib import Path

import recover_flex as flex

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
import review_notices


def save(path, value):
    path.write_text(json.dumps(value))
    return path


class FlexTest(unittest.TestCase):
    def test_tamper(self):
        with tempfile.TemporaryDirectory() as tmp:
            cache = Path(tmp)
            release = flex.Release(CACHE, True)
            release.cache = cache
            digest = flex.sha(b"original")
            (cache / digest).write_bytes(b"edited")
            with self.assertRaisesRegex(ValueError, "cache mismatch"):
                release.file(flex.SOURCE, "test", digest)
            data = flex.zstandard.compress(b"modified")
            (cache / (digest + ".zst")).write_bytes(data)
            with self.assertRaisesRegex(ValueError, "object mismatch"):
                release.verify_object(digest, 8, "pack", 0, len(data))

    def test_release(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        root = Path(tmp.name)
        stage = root / "stage"
        flex.recover(CACHE, stage, True)
        report = json.loads((stage / "flex.json").read_bytes())
        self.assertEqual(set(report["owners"]), {flex.FLEX, flex.READLINE})
        self.assertEqual(
            flex.sha((stage / "flex.json").read_bytes()),
            "857592a3ff40c5364a6ffd0ee1fd0c7c3657666230cb0b8006d0db4727d25545",
        )
        paths = {}
        inputs = []
        for digest, obj in report["inputs"].items():
            for alias in obj["aliases"]:
                name = alias["path"]
                paths[name] = obj["owner"]
                inputs.append(dict(path=name, sha256=digest))
        self.assertEqual(len(paths), 12)
        self.assertEqual(paths["/usr/lib64/libfl.a"], flex.FLEX)
        self.assertEqual(paths["//usr/lib64/libhistory.so"], flex.READLINE)

        # Exercise all observed spellings in a temporary mock capture.
        folder = root / "test__consumer-1/records/links-bfd"
        folder.mkdir(parents=True)
        record = save(folder / "link.json", dict(inputs=inputs))
        target = "test/consumer-1"
        approved = {flex.sha(record.read_bytes()): dict(input_owners=paths)}
        owners = report["owners"]
        owners[target] = owners[flex.READLINE]
        args = Namespace(
            recipes=save(
                root / "recipes", [dict(cpv=target, effective={"LICENSE": "GPL-3+"})]
            ),
            base_recipes=save(
                root / "base",
                [
                    dict(cpv=flex.FLEX, flags={"LICENSE": "FLEX", "RESTRICT": "test"}),
                    dict(
                        cpv=flex.READLINE, flags={"LICENSE": "GPL-3+", "RESTRICT": ""}
                    ),
                ],
            ),
            captures=root,
            sources=stage,
            public_part=None,
            out=root / "review",
            evidence=save(
                root / "evidence",
                dict(owners=owners, packages={target: dict(approved=approved)}),
            ),
        )
        draft = review_notices.review(args)
        self.assertEqual(draft["issues"], [])
        self.assertTrue(draft["review_required"])
        self.assertFalse(any(x["redistributable"] for x in draft["owners"].values()))
        self.assertTrue(any("scanner skeleton" in w for w in draft["warnings"]))
        (stage / "flex-2.6.4/COPYING").write_bytes(b"changed")
        with self.assertRaisesRegex(ValueError, "SHA-256 mismatch"):
            review_notices.review(args)


if __name__ == "__main__":
    CACHE = Path(sys.argv.pop(1))
    unittest.main()
