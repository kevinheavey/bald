"""Offline regression tests for smoke-check.py dependency selection."""
from __future__ import annotations

import hashlib
import io
import runpy
import tarfile
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

sc = runpy.run_path(str(Path(__file__).with_name("smoke-check.py")))
Binpkgs = sc["Binpkgs"]


def archive(files: dict[str, bytes], mode="w") -> bytes:
    buf = io.BytesIO()
    with tarfile.open(fileobj=buf, mode=mode) as pkg:
        for name, data in files.items():
            entry = tarfile.TarInfo(name)
            entry.size = len(data)
            pkg.addfile(entry, io.BytesIO(data))
    return buf.getvalue()


def package(top, cpv, build, use="", provides="", requires="", marker="", paths=""):
    path = top / sc["_installed_path"](cpv, str(build))
    category, pf = cpv.split("/")
    fields = dict(CATEGORY=category, PF=pf, BUILD_ID=str(build), USE=use,
                  PROVIDES=provides, REQUIRES=requires)
    fields["NEEDED.ELF.2"] = paths
    inner = archive({"metadata/" + k: v.encode() for k, v in fields.items()}, "w:xz")
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(archive({pf + "/metadata.tar.xz.sig": b"signature",
                              pf + "/metadata.tar.xz": inner, pf + "/data": marker.encode()}))
    return path


class RuntimePackages(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.top = Path(tmp.name)
        self.local = self.top / "binpkgs"
        self.cache = self.local / "binhost-gentoo"
        self.pool = Binpkgs.__new__(Binpkgs)
        self.pool.sources = [({}, self.local), ({}, self.cache)]
        self.pool.remote = {}
        self.pool.cache = self.cache
        self.pool.fetch = lambda entry: self.fail("unexpected download")
        self.cpv = "media-libs/example-1.0_rc2-r1"

    def test_select_unindexed_installed_build(self):
        wrong = package(self.local, self.cpv, 16, "amd64")
        right = package(self.cache, self.cpv, 15, "amd64 X", "x86_64: libX.so")
        self.pool.sources[0][0][self.cpv] = [{"USE": "amd64", "PATH": str(wrong.relative_to(self.local))}]
        key = hashlib.md5(right.read_bytes(), usedforsecurity=False).hexdigest()
        info, get = self.pool.lookup(self.cpv, "X amd64", "15", key)
        self.assertEqual(get(), right)
        self.assertEqual(info["PROVIDES"], "x86_64: libX.so")

    def test_colliding_build_numbers(self):
        local = package(self.local, self.cpv, 5, "X", marker="local")
        cache = package(self.cache, self.cpv, 5, "X", marker="cached")
        for path in (local, cache):
            key = hashlib.md5(path.read_bytes(), usedforsecurity=False).hexdigest()
            _, get = self.pool.lookup(self.cpv, "X", "5", key)
            self.assertEqual(get(), path)
            self.assertEqual(sc["archive_digests"](get())[1], hashlib.sha256(path.read_bytes()).hexdigest())

    def test_equal_use_fallback_and_stale_index(self):
        stale = package(self.local, self.cpv, 2, "")
        other = package(self.cache, self.cpv, 9, "X")
        self.pool.sources[0][0][self.cpv] = [{"USE": "X", "PATH": str(stale.relative_to(self.local))}]
        self.assertIsNone(self.pool.lookup(self.cpv, "X", "3"))
        self.pool.remote[self.cpv] = [{"USE": "X", "PATH": str(other.relative_to(self.cache))}]
        self.assertEqual(self.pool.lookup(self.cpv, "X", "3")[1](), other)
        self.assertIsNone(self.pool.lookup(self.cpv, "X wayland", "3"))
        package(self.cache, self.cpv, 9, "wayland")
        self.assertIsNone(self.pool.lookup(self.cpv, "X", "3"))

    def test_lazy_remote_checks_archive_contents(self):
        self.pool.remote[self.cpv] = [{"USE": "X", "PROVIDES": "x86_64: libX.so", "PATH": "missing"}]
        _, fetch = self.pool.lookup(self.cpv, "X")
        self.pool.fetch = lambda entry: package(self.cache, self.cpv, 4, "X", "x86_64: libY.so")
        self.assertIsNone(fetch())
        self.pool.fetch = lambda entry: package(self.cache, self.cpv, 4, "", "x86_64: libX.so")
        self.assertIsNone(fetch())
        self.pool.fetch = lambda entry: package(self.cache, self.cpv, 4, "X", "x86_64: libX.so")
        self.assertEqual(sc["archive_entry"](fetch())["CPV"], self.cpv)

    def test_transitive_requires_and_base_flags(self):
        x = package(self.cache, self.cpv, 2, "X", "x86_64: libX.so", "x86_64: libY.so")
        y = package(self.local, "dev-libs/other-1", 1, "", "x86_64: libY.so", "x86_64: libc.so")
        target = package(self.top, "app-test/target-1", 1, requires="x86_64: libX.so")
        installed = {"target": "app-test/target-1", "packages": [
            {"cpv": self.cpv, "USE": "X", "BUILD_ID": "2"},
            {"cpv": "dev-libs/other-1", "BUILD_ID": "1"},
            {"cpv": "sys-libs/libc-1"}, {"cpv": "dev-build/something-1"}]}
        base = {self.cpv: (set(), []), "sys-libs/libc-1": (set(), ["libc.so"])}
        def plan():
            return sc["runtime_plan"](installed, [target], self.pool, base)
        self.assertEqual(plan(), ({self.cpv: x, "dev-libs/other-1": y}, []))
        base["sys-libs/libc-1"] = (set(), [])
        self.assertIn("dev-build/something-1", plan()[1])
        y.unlink()
        self.assertIn("dev-libs/other-1", plan()[1])

    def test_absolute_needed_selects_only_the_exact_path(self):
        item = "/usr/lib64/lua/5.1/lpeg.so"
        provider = package(self.cache, self.cpv, 5, provides="x86_64: lpeg.so",
                           paths=f"X86_64;{item};lpeg.so;;libc.so.6;x86_64")
        target = package(self.top, "app-test/target-1", 1, requires="x86_64: " + item)
        other = package(self.cache, "dev-libs/other-1", 3, provides="x86_64: lpeg.so",
                        paths="X86_64;/usr/lib64/other/lpeg.so;lpeg.so;;libc.so.6;x86_64")
        installed = {"target": "app-test/target-1", "packages": [
            {"cpv": self.cpv, "BUILD_ID": "5"}, {"cpv": "dev-libs/other-1", "BUILD_ID": "3"}]}
        result, missing = sc["runtime_plan"](installed, [target], self.pool, {})
        self.assertEqual(result, {self.cpv: provider})
        self.assertNotIn(other, result.values())
        self.assertFalse(missing)

    def test_standard_build_path(self):
        self.assertEqual(sc["_installed_path"](self.cpv, "5"),
                         Path("media-libs/example/example-1.0_rc2-r1-5.gpkg.tar"))
        for cpv in ("x", "x/pkg", "../name-1", "cat/name/sub-1", "x/..-1"):
            self.assertIsNone(sc["_installed_path"](cpv, "1"))
        self.assertIsNone(sc["_installed_path"](self.cpv, ""))

    def test_unambiguous_metadata_does_not_hash_image(self):
        path = package(self.cache, self.cpv, 5, "X")
        with patch.dict(sc["archive_digests"].__globals__, {"archive_digests": self.fail}):
            self.assertEqual(self.pool.lookup(self.cpv, "X", "5", "unused")[1](), path)


if __name__ == "__main__":
    unittest.main()
