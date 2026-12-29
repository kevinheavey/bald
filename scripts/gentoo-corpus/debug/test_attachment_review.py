"""Run directly. Set ATTACHMENT_PILOT and ATTACHMENT_INDEX for release checks."""

import hashlib
import json
import os
import shutil
import tempfile
import unittest
from pathlib import Path

import attachment_review as ar


def sha(data):
    return hashlib.sha256(data).hexdigest()


class Checks(unittest.TestCase):
    def test_duplicate_json(self):
        with self.assertRaisesRegex(ValueError, "duplicate"):
            ar.decode('{"files":{"a":1,"a":2}}')

    def test_archive(self):
        name = "a.tar"
        key = f"distfiles/{hashlib.blake2b(name.encode()).hexdigest()[:2]}/{name}"
        cpv = "app/a-1"
        row = {
            "file": name,
            "size": 3,
            "sha256": sha(b"abc"),
            "url": f"{ar.HOST}/resolve/{ar.SOURCES}/{key}",
        }
        index = {(cpv, key, row["sha256"], 3)}
        ar.archive_key(cpv, row, index, None)
        for change in [
            {"size": True},
            {"size": 4},
            {"file": "../a"},
            {"sha256": "a" * 64},
            {"url": row["url"].replace(ar.SOURCES, "main")},
        ]:
            with self.subTest(change=change), self.assertRaises(ValueError):
                ar.archive_key(cpv, row | change, index, None)
        with self.assertRaisesRegex(ValueError, "release source"):
            ar.archive_key("app/b-1", row, index, None)
        row["url"] = f"https://distfiles.gentoo.org/{key}"
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / name
            path.write_bytes(b"abc")
            ar.archive_key(cpv, row, index, path.parent)
            path.write_bytes(b"xyz")
            with self.assertRaisesRegex(ValueError, "checksum"):
                ar.archive_key(cpv, row, index, path.parent)

    def test_owner(self):
        cpv = "app/a-1"
        paths = ["notices/app__a-1.txt", "notices/GPL-2.txt"]
        data = {"LICENSES.md": "| app/a-1 | GPL-2+ |", **dict.fromkeys(paths, "text")}
        owners = {
            cpv: {"license": "GPL-2+", "notices": paths, "redistributable": False}
        }
        ar.check_notices(cpv, "GPL-2+", data, owners)
        paths.pop()
        with self.assertRaisesRegex(ValueError, "owner notices"):
            ar.check_notices(cpv, "GPL-2+", data, owners)

    def test_paths(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            files = dict.fromkeys(ar.REQUIRED, sha(b"x"))
            for name in files:
                path = root / name
                path.parent.mkdir(exist_ok=True)
                path.write_bytes(b"x")
            with self.assertRaisesRegex(ValueError, "unexpected path"):
                ar.attachments(root, files | {"build/../other": sha(b"x")})
            path = root / "build/filter.py"
            path.unlink()
            path.symlink_to("compile.sh")
            with self.assertRaisesRegex(ValueError, "regular file"):
                ar.attachments(root, files)


@unittest.skipUnless(
    os.getenv("ATTACHMENT_PILOT") and os.getenv("ATTACHMENT_INDEX"),
    "local public data not supplied",
)
class Pilot(unittest.TestCase):
    def setUp(self):
        self.index = Path(os.environ["ATTACHMENT_INDEX"])
        pilot = Path(os.environ["ATTACHMENT_PILOT"])
        self.files, self.rows = ar.pilot(pilot)
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        for name in self.files:
            path = self.root / name
            path.parent.mkdir(exist_ok=True)
            shutil.copyfile(pilot / name, path)

    def update(self, name, text):
        (self.root / name).write_text(text)
        self.files[name] = sha(text.encode())

    def check(self):
        return ar.review(self.root, {"files": self.files}, self.index)

    def test_public(self):
        self.assertEqual(
            ar.review(self.root, self.files, self.index, public_rows=self.rows),
            {
                "archives": 9,
                "attachments": 35,
                "installed": 4,
                "notices": 20,
                "targets": 2,
            },
        )
        with self.assertRaisesRegex(ValueError, "published source"):
            ar.review(self.root, self.files, self.index, public_rows=self.rows[:-1])

    def test_hash(self):
        (self.root / "tools/LICENSE").write_text("changed")
        with self.assertRaisesRegex(ValueError, "checksum"):
            self.check()

    def test_notice(self):
        name = "notices/GPL-2.txt"
        (self.root / name).unlink()
        del self.files[name]
        with self.assertRaisesRegex(ValueError, "missing notices"):
            self.check()

    def test_wrong_index(self):
        self.index = self.root / "tools/LICENSE"
        with self.assertRaisesRegex(ValueError, "checksum"):
            self.check()

    def test_unreviewed(self):
        (self.root / "build/other.sh").write_text("exit 0")
        with self.assertRaisesRegex(ValueError, "unreviewed"):
            self.check()

    def test_source(self):
        name = "base-recipes.json"
        records = json.loads((self.root / name).read_text())
        records[0]["archives"][0]["size"] += 1
        self.update(name, json.dumps(records))
        with self.assertRaisesRegex(ValueError, "release source"):
            self.check()

    def test_rebuild(self):
        name = "provenance.json"
        pins = json.loads((self.root / name).read_text())
        pins["build_sha256"] = {
            k: v for k, v in self.files.items() if k.startswith("build/")
        }
        self.update(name, json.dumps(pins))
        self.check()
        self.update("build/compile.sh", "bash /seed/missing.sh")
        with self.assertRaisesRegex(ValueError, "build_sha256"):
            self.check()
        pins["build_sha256"]["build/compile.sh"] = self.files["build/compile.sh"]
        self.update(name, json.dumps(pins))
        with self.assertRaisesRegex(ValueError, "unknown script"):
            self.check()
        pins["bald_scripts"]["collect.py"] = "0" * 64
        self.update(name, json.dumps(pins))
        with self.assertRaisesRegex(ValueError, "release provenance"):
            self.check()


if __name__ == "__main__":
    unittest.main()
