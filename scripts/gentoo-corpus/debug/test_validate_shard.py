"""Run directly with Python, pyarrow, zstandard, gcc and GNU readelf."""

import hashlib
import io
import json
from pathlib import Path
import subprocess
import sys
import tarfile
import tempfile
import unittest

import pyarrow as pa
import pyarrow.parquet as pq
import zstandard

import validate as v


CP = "dev-libs/demo"
CPV = CP + "-1"
CASE = "a" * 24
SHA = "b" * 64


def manifest(root):
    lines = [f"{v.file_hash(path)}  {path.relative_to(root)}\n"
             for path in sorted(root.rglob("*")) if path.is_file() and path.name != "SHA256SUMS"]
    (root / "SHA256SUMS").write_text("".join(lines))


def write_table(root, name, rows):
    pq.write_table(pa.Table.from_pylist(rows), root / (name + ".parquet"))


def fixture(root, data):
    for directory in ("tools", "build", "notices", "data"):
        (root / directory).mkdir()
    for name in ("README.md", "tools/LICENSE", "tools/replay.py", "tools/fetch-case.py",
                 "build/prepare.py", "build/run.sh", "build/filter.py", "build/compile.sh",
                 "build/configure.sh", "build/capture.sh", "notices/MIT.txt",
                 "notices/dev-libs__demo-1.txt"):
        (root / name).write_text("fixture\n")
    (root / "build/packages").write_text(CPV)
    (root / "LICENSES.md").write_text(
        f"| {CPV} | MIT |\n{v.PINS['sources']}\n{v.PINS['tree']}\n")
    sha = hashlib.sha256(data).hexdigest()
    size, producers = v.dwarf(data)
    compressed = zstandard.ZstdCompressor().compress(data)
    pack = "data/pack-00000.tar"
    member = tarfile.TarInfo(sha + ".zst")
    member.size = len(compressed)
    with tarfile.open(root / pack, "w") as tar:
        tar.addfile(member, io.BytesIO(compressed))
    blob = dict(sha256=sha, size=len(data), direct_object=True, dwarf=True, debug_info_bytes=size)
    write_table(root, "objects", [dict(blob, owners=[CPV], packages=1, shared=False,
                                      release_match=False, pack=pack, member=member.name,
                                      offset=512, stored_size=member.size)])
    common = dict(cp=CP, cpv=CPV, configuration="debug")
    item = dict(blob, owner=CPV, path="demo.o", real_path="", response_file=False, symlinks="[]")
    write_table(root, "invocations", [dict(
        common, case_id=CASE, origin="debug-build", attempt="bfd", flavor="bfd", machine="x86-64",
        needs_base=False, role="shipped", output_kind="dyn", argv0="ld", cwd="/work", output="demo",
        args=["demo.o", "-o", "demo"], env="{}", inputs=[item], output_sha256=SHA, output_size=42,
        replay_status="identical", exit=0, direct_objects=1, with_debug_info=1)])
    write_table(root, "exclusions", [])
    flags = dict(cflags="-O0 -g -pipe", cxxflags="-O0 -g -pipe", ldflags="-Wl,-O1",
                 use="amd64", license="MIT", restrict="")
    name = "demo.tar.gz"
    prefix = hashlib.blake2b(name.encode()).hexdigest()[:2]
    archive = dict(file=name, size=10, sha256=SHA,
                   url=f"https://distfiles.gentoo.org/distfiles/{prefix}/{name}")
    write_table(root, "sources", [dict(archive, cpv=CPV, license="MIT")])
    write_table(root, "licenses", [dict(cpv=CPV, license="MIT", license_variants=["MIT"],
                                       uses=["target", "input"])])
    write_table(root, "packages", [dict(
        common, **flags, profile=v.PINS["profile"], tree_commit=v.PINS["tree"],
        stage="stage3-amd64-openrc-20261206T170153Z", toolchain="GCC 16.2.1_p20260926 / GNU ld 2.47",
        build_ok=True, bfd_exit=0, seconds=1.0, owners=[CPV], cases=1, excluded=0,
        archive=name, source_sha256=SHA, ebuild_sha256=SHA)])
    recipe = dict(cpv=CPV, archives=[archive], effective={k.upper(): val for k, val in flags.items()},
                  files={CP + "/demo-1.ebuild": SHA, CP + "/Manifest": SHA})
    replay = dict(reference=SHA, actual=SHA, identical=True, error="", exit=0, size=42)
    for key, value in {
        "recipes": [recipe], "base-recipes": [], "root-symlinks": v.ROOT_LINKS,
        "provenance": dict(v.PINS, flags="-O0 -g -pipe"), "producers": {sha: producers},
        "ledger": {CPV: dict(included=[CASE], excluded=[])}, "evidence": {CASE: replay},
    }.items():
        (root / (key + ".json")).write_text(json.dumps(value))
    manifest(root)


class ShardTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        with tempfile.TemporaryDirectory() as tmp:
            obj = Path(tmp) / "demo.o"
            subprocess.run(["gcc", "-O0", "-g", "-c", "-x", "c", "-", "-o", obj],
                           input=b"int main(void) {return 0;}", check=True)
            cls.data = obj.read_bytes()

    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        fixture(self.root, self.data)

    def test_valid(self):
        expected = v.file_hash(self.root / "SHA256SUMS")
        self.assertEqual(v.validate(self.root, expected),
                         dict(packages=1, cases=1, objects=1, direct=1))
        with self.assertRaisesRegex(ValueError, "untrusted"):
            v.validate(self.root, SHA)

    def test_untrusted_indexes(self):
        for option in ("release_sources", "release_objects"):
            with self.subTest(option=option), self.assertRaisesRegex(ValueError, "untrusted release"):
                v.validate(self.root, **{option: self.root / "objects.parquet"})

    def test_tables(self):
        for name, field, bad in [
            ("objects", "offset", 1024), ("objects", "stored_size", 1),
            ("objects", "packages", 2), ("objects", "dwarf", False),
            ("packages", "cases", 2), ("packages", "build_ok", False),
            ("packages", "tree_commit", "0" * 40), ("packages", "source_sha256", "0" * 64),
            ("sources", "url", "https://example.org"), ("sources", "size", 11),
            ("invocations", "with_debug_info", 0), ("invocations", "replay_status", "failed"),
            ("licenses", "license", "BSD"),
        ]:
            with self.subTest(name=name, field=field):
                rows = v.table(self.root, name)
                write_table(self.root, name, [dict(rows[0], **{field: bad})])
                manifest(self.root)
                with self.assertRaises(ValueError):
                    v.validate(self.root)
                write_table(self.root, name, rows)

    def test_json(self):
        for name, key, bad in [
            ("ledger", CPV, dict(included=[], excluded=[])),
            ("provenance", "sources", "0" * 40),
            ("evidence", CASE, dict(actual="0" * 64, reference=SHA, exit=0,
                                    error="", size=42, identical=True)),
            ("producers", hashlib.sha256(self.data).hexdigest(), ["invented"]),
        ]:
            with self.subTest(name=name):
                path = self.root / (name + ".json")
                original = path.read_text()
                path.write_text(json.dumps({**json.loads(original), key: bad}))
                manifest(self.root)
                with self.assertRaises(ValueError):
                    v.validate(self.root)
                path.write_text(original)

    def test_unlisted_and_symlink(self):
        path = self.root / "extra"
        path.write_text("unlisted")
        with self.assertRaisesRegex(ValueError, "manifest"):
            v.validate(self.root)
        path.unlink()
        path.symlink_to(self.root / "README.md")
        with self.assertRaisesRegex(ValueError, "symlink"):
            v.validate(self.root)

    def test_missing_notice_cli(self):
        (self.root / "notices/MIT.txt").unlink()
        manifest(self.root)
        run = subprocess.run([sys.executable, v.__file__, self.root], capture_output=True)
        self.assertEqual(run.returncode, 1)
        self.assertIn(b"MIT.txt", run.stderr)

    def test_bad_pack(self):
        pack = self.root / "data/pack-00000.tar"
        pack.write_bytes(pack.read_bytes() + b"x" * 512)
        with self.assertRaisesRegex(ValueError, "checksum"):
            v.validate(self.root)
        manifest(self.root)
        with self.assertRaisesRegex(ValueError, "trailer"):
            v.validate(self.root)

    def test_digest(self):
        pack = self.root / "data/pack-00000.tar"
        new = zstandard.ZstdCompressor().compress(bytes(len(self.data)))
        rows = v.table(self.root, "objects")
        rows[0]["stored_size"] = len(new)
        write_table(self.root, "objects", rows)
        member = tarfile.TarInfo(rows[0]["member"])
        member.size = len(new)
        with tarfile.open(pack, "w") as tar:
            tar.addfile(member, io.BytesIO(new))
        manifest(self.root)
        with self.assertRaisesRegex(ValueError, "object digest"):
            v.validate(self.root)


if __name__ == "__main__":
    unittest.main()
