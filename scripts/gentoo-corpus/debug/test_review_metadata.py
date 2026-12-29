"""Offline metadata contract tests with tiny independent pins."""

import contextlib
import hashlib
import io
import json
import tarfile
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

import pyarrow as pa
import pyarrow.parquet as pq
import review_metadata as m

CPV = "test/tiny-1-r2"
BASE = "sys/base-2"
EBUILD = "test/tiny/tiny-1-r2.ebuild"


class Metadata(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = r = Path(temp.name)
        for name in (
            "template/build",
            "template/tools",
            "captures/test__tiny-1-r2",
            "tree/test/tiny",
            "tree/eclass",
        ):
            (r / name).mkdir(parents=True)
        for name in m.BUILD:
            (r / "template/build" / name).write_text(name)
        for name in m.TOOLS:
            (r / "template/tools" / name).write_text(name)
        (r / "template/build/packages").write_text("obsolete")
        (r / "template/root-symlinks.json").write_text("[]")
        self.review = {"owners": [CPV, BASE], "packages": {CPV: {"cp": "test/tiny"}}}
        self.flags = {
            "CFLAGS": "-O0 -g",
            "CXXFLAGS": "-O0 -g3",
            "LICENSE": "MIT",
            "USE": "",
            "RESTRICT": "",
            "LDFLAGS": "",
            "INHERITED": "test",
            "A": "a.tar",
            "PRIVATE": "omit",
        }
        capture = r / "captures/test__tiny-1-r2"
        (capture / "status").write_text("0")
        (capture / "build.ns").write_text("123")
        (r / "tree" / EBUILD).write_text("test")
        (r / "tree/eclass/test.eclass").write_text("test")
        (r / "a.tar").write_bytes(b"abc")
        (r / "tree/test/tiny/Manifest").write_text(
            "DIST a.tar 3 BLAKE2B " + hashlib.blake2b(b"abc").hexdigest()
        )
        archive = {
            "file": "a.tar",
            "size": 3,
            "sha256": m.digest(b"abc"),
            "url": "https://distfiles.gentoo.org/distfiles/a.tar",
        }
        self.target = {
            "cpv": CPV,
            "effective": {},
            "files": {
                str(p.relative_to(r / "tree")): m.digest(p.read_bytes())
                for p in (r / "tree").rglob("*")
                if p.is_file()
            },
            "archives": [archive],
            **dict.fromkeys(m.RELEASE, ""),
        }
        self.base = {
            "cpv": BASE,
            "flags": {"LICENSE": "MIT"},
            "location": "var/db/pkg/" + BASE,
            "ebuild_sha256": "0" * 64,
            "build_environment_sha256": "1" * 64,
            "archives": [
                dict(
                    archive,
                    url="https://huggingface.co/datasets/kheavey/gentoo-linker-corpus-sources/resolve/pin/distfiles/aa/a.tar",
                )
            ],
        }
        pq.write_table(
            pa.Table.from_pylist(
                [
                    {
                        "cpv": BASE,
                        "file": "distfiles/aa/a.tar",
                        "size": 3,
                        "sha256": archive["sha256"],
                    }
                ]
            ),
            r / "sources",
        )
        pq.write_table(
            pa.Table.from_pylist(
                [
                    {
                        "cpv": CPV,
                        "tree_commit": "abc",
                        "keyword": "amd64",
                        "ldflags": "",
                        "package_use": "",
                        "accept_keywords": "",
                    }
                ]
            ),
            r / "release",
        )
        self.pins = {
            "tree": "abc",
            "sources": "pin",
            "release_files": {
                "src/sources.parquet": m.digest((r / "sources").read_bytes()),
                "packages.parquet": m.digest((r / "release").read_bytes()),
            },
        }
        self.save("template/recipes.json", [self.target, {"cpv": "unused/pkg-1"}])
        self.save("template/base-recipes.json", [self.base, {"cpv": "unused/pkg-1"}])

    def save(self, name, value):
        (self.root / name).write_bytes(m.encode(value))

    def run_cli(self, *extra, error=None, tree="tree", out="out"):
        r = self.root
        self.save("review", self.review)
        self.save("captures/test__tiny-1-r2/effective.json", self.flags)
        self.save("template/provenance.json", self.pins)
        root = r / "template"
        sums = "".join(
            f"{m.digest(p.read_bytes())}  {p.relative_to(root)}\n"
            for p in root.rglob("*")
            if p.is_file() and p.name != "SHA256SUMS"
        )
        (root / "SHA256SUMS").write_text(sums)
        argv = []
        for arg, path in {
            "template": "template",
            "review": "review",
            "captures": "captures",
            "tree": tree,
            "source-index": "sources",
            "distfiles": ".",
            "out": out,
        }.items():
            argv.extend(["--" + arg, str(r / path)])
        stdout, stderr = io.StringIO(), io.StringIO()
        with (
            patch.object(m, "TEMPLATE_SUMS", m.digest(sums.encode())),
            contextlib.redirect_stdout(stdout),
            contextlib.redirect_stderr(stderr),
        ):
            code = m.main([*argv, *extra])
        if error:
            self.assertEqual(code, 1)
            self.assertIn(error, stderr.getvalue())
            self.assertFalse(stdout.getvalue())
            return stderr.getvalue()
        self.assertEqual(code, 0, stderr.getvalue())
        return json.loads(stdout.getvalue())

    def test_subset_and_determinism(self):
        files = self.run_cli()
        self.assertEqual(files, self.run_cli(out="other"))
        out = self.root / "out"
        self.assertEqual(
            files,
            {
                str(p.relative_to(out)): m.digest(p.read_bytes())
                for p in out.rglob("*")
                if p.is_file()
            },
        )
        self.assertEqual(len(files), 14)
        self.assertEqual((out / "build/packages").read_text(), CPV + "\n")
        self.assertEqual(
            json.loads((out / "base-recipes.json").read_bytes()), [self.base]
        )
        self.assertEqual(
            json.loads((out / "recipes.json").read_bytes()),
            [
                dict(
                    self.target,
                    effective={k: v for k, v in self.flags.items() if k != "PRIVATE"},
                )
            ],
        )
        self.run_cli(error="destination exists")

    def test_missing_evidence(self):
        (self.root / "a.tar").unlink()
        self.review["owners"].append("sys/other-1")
        message = self.run_cli(error="missing base recipe")
        self.assertIn("a.tar", message)
        self.assertFalse((self.root / "out").exists())

    def test_missing_capture_files(self):
        capture = self.root / "captures/test__tiny-1-r2"
        (capture / "status").unlink()
        (capture / "build.ns").unlink()
        message = self.run_cli(error="missing files")
        self.assertIn("status", message)
        self.assertIn("build.ns", message)
        self.assertFalse((self.root / "out").exists())

    def test_campaign_build(self):
        build = self.root / "campaign"
        build.mkdir()
        for name in m.BUILD:
            (build / name).write_text("custom " + name)
        (build / "private").write_text("omit")
        files = self.run_cli("--build", str(build))
        self.assertNotIn("build/private", files)
        pins = json.loads((self.root / "out/provenance.json").read_bytes())
        self.assertEqual(
            pins["build_sha256"]["build/compile.sh"], m.digest(b"custom compile.sh")
        )
        self.assertEqual(files["build/packages"], m.digest((CPV + "\n").encode()))

    def test_wrong_pins(self):
        (self.root / "tree" / EBUILD).write_text("changed")
        self.run_cli(error=EBUILD)
        (self.root / "sources").write_text("changed")
        self.run_cli(error="checksum mismatch")

    def test_owners(self):
        self.review["packages"][CPV]["approved"] = {
            "id": {"input_owners": {"x": "sys/missing-1"}}
        }
        self.run_cli(error="sys/missing-1")

    def test_flags(self):
        self.flags["CFLAGS"] += ",bad -O2"
        self.run_cli(error="debug CFLAGS")
        self.flags["RESTRICT"] = "test? ( mirror )"
        self.run_cli(error="restricted")

    def test_pinned_extra(self):
        path = self.root / "extra"
        (self.root / "template/recipes.json").rename(path)
        self.save("template/recipes.json", [])
        self.run_cli("--recipes", "0" * 64, str(path), error="checksum mismatch")
        self.run_cli("--recipes", m.digest(path.read_bytes()), str(path))

    def test_release_fallback(self):
        self.save("template/recipes.json", [])
        path = self.root / "tree.tgz"
        with tarfile.open(path, "w:gz", pax_headers={"comment": "abc"}) as archive:
            archive.add(self.root / "tree", arcname="snapshot")
        self.pins["tree_archive_sha256"] = m.digest(path.read_bytes())
        args = ["--release-packages", str(self.root / "release")]
        self.run_cli(*args, tree="tree.tgz")
        row = json.loads((self.root / "out/recipes.json").read_bytes())[0]
        self.assertEqual(row["keyword"], "amd64")
        self.assertEqual(row["archives"][0]["sha256"], m.digest(b"abc"))
        (self.root / "a.tar").write_bytes(b"bad")
        self.run_cli(*args, tree="tree.tgz", out="bad", error="Manifest mismatch")


if __name__ == "__main__":
    unittest.main()
