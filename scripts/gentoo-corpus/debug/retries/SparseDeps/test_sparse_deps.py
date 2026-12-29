"""Offline unit checks. No Gentoo code runs here."""
import hashlib
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

import direct
import stage

sys.path.insert(0, str(stage.HERE.parents[2]))
import evidence


class SparseDeps(unittest.TestCase):
    def test_only_whole_local_archives_in_member_order(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            local = root / "local.a"
            local.touch()
            args = [str(local), "--whole-archive", str(local), "--no-whole-archive", str(local)]
            with patch("direct.subprocess.check_output", return_value="z.o\na.o\n"), patch(
                    "direct.subprocess.run") as extract:
                result = list(direct.expand(args, root, root))
                self.assertEqual(result, args[:2] + [str(root / "2/z.o"), str(root / "2/a.o")] + args[3:])
                extract.assert_called_once_with(["ar", "x", local], cwd=root / "2", check=True)
            for members in ("a.o\na.o", "../a.o", "extra.txt"):
                with patch("direct.subprocess.check_output", return_value=members):
                    with self.assertRaises(ValueError):
                        list(direct.expand(args, root, root))

    def test_cache_integrity(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "archive"
            digest = hashlib.sha256(b"correct").hexdigest()
            with self.assertRaisesRegex(ValueError, "missing"):
                stage.fetch(path, "", digest, True)
            path.write_bytes(b"corrupt")
            with self.assertRaisesRegex(ValueError, "SHA-256"):
                stage.fetch(path, "", digest, True)
            path.write_bytes(b"correct")
            self.assertEqual(stage.fetch(path, "", digest, True), path)

    def test_exact_archive_set_and_use(self):
        target = dict(archives={"a": "digest"}, use="openmp amd64")
        effective = dict(A="a", USE="amd64 openmp")
        evidence.archives(target, effective, "a\n")
        for actual in ("", "b", "a a", "a b"):
            with self.assertRaisesRegex(ValueError, "archive"):
                evidence.archives(target, effective, actual)
        for key in ("A", "USE"):
            with self.assertRaises(ValueError):
                evidence.archives(target, {**effective, key: ""}, "a")

    def test_csdp_only_ebuild_additions(self):
        cpv = "sci-libs/coinor-csdp-6.2.0"
        effective = dict(CFLAGS="-O0 -g -pipe -DNOSHORTS -DUSEGETTIME -I../include -DUSEOPENMP -fopenmp -DBIT64",
                         CXXFLAGS="-O0 -g -pipe", LDFLAGS=evidence.gate.LDFLAGS + " -fopenmp")
        evidence.flags(cpv, effective)
        with self.assertRaises(ValueError):
            evidence.flags(stage.TARGETS[0], effective)
        effective["CFLAGS"] += " -O2"
        with self.assertRaises(ValueError):
            evidence.flags(cpv, effective)

    def test_producer_flags(self):
        with patch("check_capture.subprocess.run") as readelf:
            proc = readelf.return_value
            proc.stderr = b""
            prefix = b"[ 1] .debug_info PROGBITS 0 1 20\n(DW_TAG_compile_unit)\nDW_AT_producer : GNU C "
            for flags in (b"-g -O0", b"-g3 -O0"):
                proc.stdout = prefix + flags
                self.assertEqual(evidence.gate.dwarf("fake.o")[0], 32)
            for flags in (b"-g -O0 -O2", b"-O0 -g0", b"-O0", b"-g"):
                proc.stdout = prefix + flags
                with self.assertRaisesRegex(ValueError, "non-debug"):
                    evidence.gate.dwarf("fake.o")

    def test_dependency_closure(self):
        class Rows(list):
            def to_pylist(self):
                return list(self)

        cpv = stage.TARGETS[0]
        pkg = dict(cpv=cpv, use="", tree_commit=stage.TREE,
                   dependencies='[["sci-libs/amd-2.4.6-r1", {"USE":"amd64"}]]')
        dep = dict(cpv="sci-libs/amd-2.4.6-r1", use="amd64", sha256="digest")
        root = dict(cpv=cpv, base_sha256=stage.BASE, dependencies=[dep])

        def plan():
            with patch.object(stage, "TARGETS", [cpv]), patch.object(
                    stage.pq, "read_table", side_effect=[Rows([pkg]), Rows([root])]):
                return stage.plan(Path("."))

        self.assertEqual(plan()[1], {dep["cpv"]: "digest"})
        root["base_sha256"] = "different"
        with self.assertRaisesRegex(ValueError, "base"):
            plan()
        root["base_sha256"] = stage.BASE
        dep["use"] = "amd64 test"
        with self.assertRaises(ValueError):
            plan()
        root["dependencies"] = []
        with self.assertRaisesRegex(ValueError, "uncovered"):
            plan()


if __name__ == "__main__":
    unittest.main()
