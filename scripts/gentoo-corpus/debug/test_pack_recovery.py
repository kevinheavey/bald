"""Local GNU link and recovery pack tests. No network or Gentoo base required."""

import json
import subprocess
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

import pyarrow.parquet as pq
import zstandard as zstd

import pack


def save(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value))


class Recovery(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = root = Path(tmp.name)
        self.meta = meta = root / "meta"
        self.out = root / "out"
        cpv = "test/tiny-1"
        capture = root / "test__tiny-1"
        links = capture / "records/links-bfd"
        links.mkdir(parents=True)
        (capture / "status").write_text("0")
        (capture / "build.ns").write_text("1250000000")
        self.source = root / "tiny.c"
        self.source.write_text("void _start(void) {}\n")
        subprocess.run(
            ["gcc", "-O0", "-g", "-c", "tiny.c", "-o", "tiny.o"], cwd=root, check=True
        )
        (root / "args").write_text("tiny.o")
        args = ["-o", "tiny", "@args"]

        def link():
            subprocess.run(["ld.bfd", *args], cwd=root, check=True)
            return pack.file_hash(root / "tiny")

        def entry(name):
            contents = (root / name).read_bytes()
            digest = pack.sha(contents)
            dest = capture / "store" / digest[:2] / (digest + ".zst")
            dest.parent.mkdir(parents=True, exist_ok=True)
            compress = zstd.ZstdCompressor().compress
            dest.write_bytes(compress(contents[:3]) + compress(contents[3:]))
            return {"path": name, "sha256": digest, "size": len(contents)}

        rec = {
            "argv0": "ld",
            "flavor": "bfd",
            "args": args,
            "cwd": "/build",
            "inputs": [entry("tiny.o")],
            "response_files": [entry("args")],
            "exit": 0,
            "depfile": True,
            "output": "tiny",
            "output_kind": "exec",
            "output_sha256": link(),
            "output_size": (root / "tiny").stat().st_size,
            "env": {"OTHER": "omit"},
        }
        save(links / "1.json", rec)
        save(links / "2.json", dict(rec, output="conftest", exit=1))
        self.cid = pack.dataset.case_id(rec)
        digest = pack.file_hash(links / "1.json")
        self.replay = {
            "capture_sha256": digest,
            "linker": "ref-bfd",
            "linker_sha256": pack.LINKER,
            "base_tar_sha256": pack.BASE,
            "verified": True,
            "reference_exit": 0,
            "exit": 0,
            "status": "identical",
            "output_sha256": link(),
        }
        self.flags = {
            "CFLAGS": "-O0 -g",
            "CXXFLAGS": "-O0 -g",
            "USE": "",
            "LICENSE": "MIT",
            "RESTRICT": "",
            "LDFLAGS": "",
        }
        save(capture / "effective.json", self.flags)
        archive = {
            "file": "tiny.c",
            "url": "https://distfiles.gentoo.org/distfiles/01/tiny.c",
            "size": self.source.stat().st_size,
            "sha256": pack.file_hash(self.source),
        }
        save(
            meta / "recipes.json",
            [
                {
                    "cpv": cpv,
                    "effective": self.flags,
                    "archives": [archive],
                    "files": {"test/tiny/tiny-1.ebuild": "1" * 64},
                }
            ],
        )
        save(meta / "base-recipes.json", [])
        save(
            meta / "provenance.json",
            {
                "configuration": "debug",
                "sources": pack.SOURCES,
                "tree": pack.TREE,
                "linker_sha256": pack.LINKER,
                "base_tar_sha256": pack.BASE,
                "profile": "test",
            },
        )
        save(
            meta / "root-symlinks.json",
            [
                {"link": "/" + k, "target": "usr/bin" if k == "sbin" else "usr/" + k}
                for k in ("bin", "lib", "lib64", "sbin")
            ]
            + [{"link": "/usr/sbin", "target": "bin"}],
        )
        for name in (
            "LICENSES.md",
            "tools/LICENSE",
            "tools/fetch-case.py",
            "tools/replay.py",
            "build/compile.sh",
            "build/run.sh",
            "build/prepare.py",
            "build/filter.py",
            "build/configure.sh",
            "build/capture.sh",
            "build/packages",
            "notices/MIT.txt",
        ):
            (meta / name).parent.mkdir(exist_ok=True)
            (meta / name).write_text(cpv)
        self.approved = {
            "case_id": self.cid,
            "role": "shipped",
            "input_owners": {"tiny.o": cpv, "args": cpv},
        }
        self.owner = {
            "license": "MIT",
            "redistributable": True,
            "notices": ["notices/MIT.txt"],
        }
        self.review = {
            "stage": "test",
            "toolchain": "test",
            "release_matches": [],
            "files": {
                str(p.relative_to(meta)): pack.file_hash(p)
                for p in meta.rglob("*")
                if p.is_file()
            },
            "owners": {cpv: self.owner},
            "packages": {cpv: {"cp": "test/tiny", "approved": {digest: self.approved}}},
        }
        self.needles = {
            k: "private-" + k
            for k in ("kernel-release", "kernel-version", "hostname", "corpus")
        }

    def run_pack(self):
        save(self.root / "approval", self.review)
        save(self.root / "replays", [self.replay])
        save(self.root / "needles", self.needles)
        return pack.main(
            [
                "--captures",
                self.root.as_posix(),
                "--approval",
                str(self.root / "approval"),
                "--metadata",
                str(self.meta),
                "--replays",
                str(self.root / "replays"),
                "--needles",
                str(self.root / "needles"),
                "--distfiles",
                str(self.root),
                "--out",
                str(self.out),
            ]
        )

    def rows(self, name):
        return pq.read_table(self.out / (name + ".parquet")).to_pylist()

    def test_roundtrip(self):
        with patch.object(pack, "PACK_SIZE", 1):
            self.assertEqual(self.run_pack(), 0)
        subprocess.run(
            ["sha256sum", "-c", "--quiet", "SHA256SUMS"], cwd=self.out, check=True
        )
        (case,) = self.rows("invocations")
        self.assertEqual(case["case_id"], self.cid)
        self.assertEqual(case["env"], "{}")
        self.assertTrue(case["inputs"][1]["response_file"])
        self.assertTrue(self.rows("exclusions")[0]["expected_failure"])
        restore = self.root / "restore"
        restore.mkdir()
        objects = {r["sha256"]: r for r in self.rows("objects")}
        self.assertEqual(len({r["pack"] for r in objects.values()}), 2)
        for i in case["inputs"]:
            row = objects[i["sha256"]]
            with (self.out / row["pack"]).open("rb") as f:
                f.seek(row["offset"])
                blob = f.read(row["stored_size"])
            with zstd.ZstdDecompressor().stream_reader(blob) as reader:
                data = reader.read()
            self.assertEqual(pack.sha(data), i["sha256"])
            (restore / i["path"]).write_bytes(data)
        subprocess.run(["ld.bfd", *case["args"]], cwd=restore, check=True)
        self.assertEqual(pack.file_hash(restore / "tiny"), case["output_sha256"])
        with self.assertRaises(SystemExit):
            self.run_pack()

    def rejected(self, reason):
        self.assertEqual(self.run_pack(), 1)
        self.assertFalse(self.rows("objects"))
        self.assertIn(reason, [x["reason"] for x in self.rows("exclusions")])
        self.assertFalse(
            json.loads((self.out / "summary.json").read_bytes())["publishable"]
        )

    def test_stale_replay(self):
        self.replay["capture_sha256"] = "f" * 64
        self.rejected("missing or mismatched GNU replay")

    def test_wrong_output(self):
        self.replay["output_sha256"] = "f" * 64
        self.rejected("missing or mismatched GNU replay")

    def test_unverified(self):
        self.replay["verified"] = False
        self.rejected("missing or mismatched GNU replay")

    def test_private_object(self):
        self.needles["hostname"] = "_start"
        self.rejected("host detail")

    def test_missing_owner(self):
        del self.approved["input_owners"]["args"]
        self.rejected("unverified input owner")

    def test_corrupt_store(self):
        for p in self.root.glob("*/store/*/*.zst"):
            p.write_bytes(zstd.ZstdCompressor().compress(b"bad"))
        self.rejected("object checksum")

    def test_license(self):
        self.owner["redistributable"] = False
        with self.assertRaises(SystemExit):
            self.run_pack()
        self.assertFalse(self.out.exists())

    def test_source(self):
        self.source.write_text("changed")
        with self.assertRaises(SystemExit):
            self.run_pack()
        self.assertFalse(self.out.exists())


if __name__ == "__main__":
    unittest.main()
