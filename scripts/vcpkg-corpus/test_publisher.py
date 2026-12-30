"""Run with python3 scripts/vcpkg-corpus/test_publisher.py."""
import hashlib
import io
import json
import os
from pathlib import Path
import tarfile
import tempfile
import unittest
from unittest.mock import patch

import publisher as pub


class Copyright(unittest.TestCase):
    def installed(self, portfile):
        with tempfile.TemporaryDirectory() as temp:
            place = Path(temp, "ports", "some")
            place.mkdir(parents=True)
            (place / "vcpkg.json").write_text(json.dumps({"name": "some", "version": "1"}))
            (place / "portfile.cmake").write_text(portfile)
            (place / "terms").write_text("the terms")
            return pub.dataset.licences.copyright_text(temp, "some", temp)

    def test_configure_file(self):
        copy = 'configure_file("${CURRENT_PORT_DIR}/terms" ${CURRENT_PACKAGES_DIR}/share/%s COPYONLY)'
        self.assertEqual(self.installed(copy % "${PORT}/copyright"), ("the terms", []))
        self.assertEqual(self.installed(copy % "${PORT}/usage"), (None, ["no copyright text"]))

    def test_text_at_the_top_of_the_source(self):
        with tempfile.TemporaryDirectory() as temp:
            path = Path(temp, "a.tar.gz")
            with tarfile.open(path, "w:gz") as tar:
                for name, data in {"a-1/LICENSE.txt": b"the terms", "a-1/licensed.c": b"int a;", "a-1/sub/COPYING": b"others", "a-1/README": b"read"}.items():
                    info = tarfile.TarInfo(name)
                    info.size = len(data)
                    tar.addfile(info, io.BytesIO(data))
            self.assertEqual(pub.dataset.licences.top_licences(path), "LICENSE.txt:\n\nthe terms")

    def test_unreadable_text(self):
        dataset = pub.dataset
        about = dict(version="1", license="MIT", sources=[], problems=[])
        with (patch.object(dataset.licences, "about", return_value=about),
              patch.object(dataset.licences, "fetch_sources", return_value={}) as fetch,
              patch.object(dataset.licences, "copyright_text", return_value=(None, ["no copyright text"])) as text):
            self.assertIn("no copyright text", dataset.open_port("", "some", None, texts=True)[1])
            self.assertIsNone(dataset.open_port("", "some", None)[1])
            fetch.return_value = {"sha": "timed out"}
            with self.assertRaises(SystemExit):
                dataset.open_port("", "some", None, texts=True)
            fetch.return_value = {"sha": "https://example.org/a: another SHA-512, 12..."}
            self.assertIn("another SHA-512", dataset.open_port("", "some", None, texts=True)[1])
            text.return_value = ("the terms", [])
            self.assertIsNone(dataset.open_port("", "some", None, texts=True)[1])


class Microsoft(unittest.TestCase):
    def test_members_are_known(self):
        dataset = pub.dataset
        theirs = b"\x64\x86\1\0" + b"\0" * 16 + b".text\0\0\0" + b"\0" * 32 + b"code"
        own = theirs + b" of the port"
        def library(*members):
            return b"!<arch>\n" + b"".join(b"/%-15d" % n + b" " * 32 + b"%-10d`\n" % len(m) + m + b"\n" * (len(m) % 2) for n, m in enumerate(members))
        with tempfile.TemporaryDirectory() as temp:
            path = Path(temp, "some.lib")
            parts = {hashlib.sha256(theirs).hexdigest()}
            path.write_bytes(library(own))
            self.assertEqual(dataset.look(path, set(), parts), [])
            path.write_bytes(library(own, theirs))
            self.assertEqual(dataset.look(path, set(), parts), ["has Microsoft's /1"])


class Records(unittest.TestCase):
    def test_packed_facts_are_written_as_they_were(self):
        dataset = pub.dataset
        links = [{"id": "1", "files": {"a": "b"}, "link": {"bytes": 5, "exports": ["é", None, 1.5]}, "lld": None}]
        text = dataset.text_of({"port": "some", "links": links})
        # Facts of an earlier capture are packed twice.
        unit = {"port": "some", "links": [dataset.packed(dataset.packed(link)) for link in links]}
        self.assertEqual(dataset.text_of(unit), text)
        self.assertEqual((unit["links"][0]["link"].bytes, unit["links"][0]["lld"]), (5, None))

    def test_texts(self):
        texts = pub.dataset.Texts()
        texts["a"] = b"text"
        self.assertEqual((texts["a"], list(texts.values())), (b"text", [b"text"]))


class Publisher(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        replace = patch.object(pub, "CHECKED", self.root)
        replace.start()
        self.addCleanup(replace.stop)
        for name in (*pub.dataset.TABLES, "LICENSES.md", "README.md", "data/pack-00001.tar"):
            path = self.root / name
            path.parent.mkdir(exist_ok=True)
            path.write_text(name)
        self.old = b"a" * 64 + b"  data/pack-00000.tar\n"
        self.manifest = self.root / "SHA256SUMS"
        self.manifest.write_bytes(self.old + b"".join(
            f"{pub.sha256(p)}  {p.relative_to(self.root)}\n".encode() for p in self.root.rglob("*") if p.is_file()))

    def test_trust(self):
        run = dict(path=".github/workflows/vcpkg-corpus.yml", head_branch="main", event="workflow_dispatch",
                   head_repository={"full_name": pub.REPO}, conclusion="success")
        self.assertTrue(pub.trusted(run))
        self.assertTrue(pub.trusted({**run, "conclusion": "failure"}))
        for key, bad in dict(path="other", head_branch="dev", event="pull_request",
                             head_repository={"full_name": "other"}, conclusion="cancelled").items():
            self.assertFalse(pub.trusted({**run, key: bad}))

    def test_increment(self):
        files = pub.payload(self.old)
        self.assertIn("data/pack-00001.tar", files)
        self.assertNotIn("data/pack-00000.tar", files)
        with self.assertRaises(SystemExit):
            pub.payload(self.old.replace(b"a" * 64, b"b" * 64))

    def test_tamper(self):
        (self.root / "README.md").write_text("changed")
        with self.assertRaises(SystemExit):
            pub.payload(self.old)

    def test_unexpected_path(self):
        with self.manifest.open("ab") as out:
            out.write(b"a" * 64 + b"  ../other\n")
        with self.assertRaises(SystemExit):
            pub.payload(self.old)

    def test_missing_pack(self):
        (self.root / "data/pack-00001.tar").unlink()
        with self.assertRaises(SystemExit):
            pub.payload(self.old)

    def test_upload(self):
        try:
            import huggingface_hub
        except ImportError:
            self.skipTest("needs huggingface_hub")
        with (patch.dict(os.environ, HF_TOKEN="test", BASE=hashlib.sha256(self.old).hexdigest()),
              patch.object(pub, "current", return_value=("parent", self.old)),
              patch.object(pub, "ask_hub", return_value=(self.manifest.read_bytes(), "")),
              patch.object(pub.dataset.CORPUS, "pin", self.root.parent / (self.root.name + "-pin")),
              patch.object(huggingface_hub.HfApi, "create_commit") as commit):
            self.addCleanup(pub.dataset.CORPUS.pin.unlink, missing_ok=True)
            commit.return_value.oid = "committed"
            pub.upload()
            self.assertEqual(commit.call_args.kwargs["parent_commit"], "parent")
            self.assertTrue(all(op.path_in_repo.startswith("vcpkg/") for op in commit.call_args.kwargs["operations"]))
            os.environ["BASE"] = "stale"
            with self.assertRaises(SystemExit):
                pub.upload()
            commit.assert_called_once()


if __name__ == "__main__":
    unittest.main()
