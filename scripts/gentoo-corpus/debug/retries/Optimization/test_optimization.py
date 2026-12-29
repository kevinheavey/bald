import json
import subprocess
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

from evidence import GMP, PPS, TARGETS, audit, gate, select


def record(name, phase="compile"):
    return (Path(name + ".json"), dict(output=name, cwd=f"/var/tmp/portage/{PPS}/work/src",
                                      env={"EBUILD_PHASE": phase}, flavor="bfd", exit=0,
                                      output_kind="dyn", depfile=True,
                                      output_sha256="a" * 64, output_size=4096))


class Optimization(unittest.TestCase):
    def test_selection(self):
        finals = [record(name) for name in TARGETS[PPS]]
        extra = [record("conftest"), record("ppsctl", "configure"), record("generator")]
        self.assertEqual(select(PPS, extra + finals).keys(), TARGETS[PPS].keys())
        for invalid in (finals[:-1] + extra, finals + finals[:1]):
            with self.assertRaises(ValueError):
                select(PPS, invalid)
        finals[0][1]["exit"] = 1
        with self.assertRaises(ValueError):
            select(PPS, finals)

    def test_library_and_generators(self):
        lib = ".libs/libgmpxx.so.4.7.0"
        records = [record(name) for name in ("gen-fac", ".libs/libgmp.so.10.5.0", lib)]
        for _, item in records:
            item["cwd"] = f"/var/tmp/portage/{GMP}/work/build"
        self.assertEqual(list(select(GMP, records)), [Path(lib).name])
        with self.assertRaises(ValueError):
            select(GMP, records[:-1])

    def test_every_unit_final_options(self):
        def dwarf(*flags):
            text = "[ 1] .debug_info PROGBITS 00 00 1f\n"
            for opts in flags:
                text += f"(DW_TAG_compile_unit)\nDW_AT_producer : GNU C {opts}\n"
            result = subprocess.CompletedProcess([], 0, text.encode(), b"")
            with patch.object(subprocess, "run", return_value=result):
                return gate.dwarf("object")

        self.assertEqual(dwarf("-O2 -O0 -g")[0], 31)
        for opts in ("-g", "-O0", "-O0 -O2 -g", "-O0 -g -g0", "-O0 -g -ggdb0"):
            with self.subTest(opts=opts), self.assertRaises(ValueError):
                dwarf("-O0 -g", opts)

    def test_archive_from_compile(self):
        row = dict(cpv=PPS, source=dict(file="distfiles/e7/pps-tools-1.0.3.tar.gz"),
                   ldflags=gate.LDFLAGS, use="amd64")
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            (root / "records").mkdir()
            (root / "records/installed.json").write_text(json.dumps(dict(target=PPS)))
            (root / "status").write_text("0")
            (root / "archives").write_text("pps-tools-1.0.3.tar.gz\n")
            effective = dict(A="", CFLAGS=gate.DEFAULT, CXXFLAGS=gate.DEFAULT,
                             LDFLAGS=gate.LDFLAGS, USE="amd64")
            for value in ("", "extra.tar.gz", "pps-tools-1.0.3.tar.gz other.tar"):
                effective["A"] = value
                (root / "effective.json").write_text(json.dumps(effective))
                with self.assertRaisesRegex(ValueError, "archive mismatch"):
                    audit(root, row)

    def test_compile_only(self):
        def flags(cpv, phase):
            category, pf = cpv.split("/")
            return subprocess.check_output(
                ["bash", "-c", 'source "$1"; echo "${MAKEFLAGS:-}"', "test",
                 Path(__file__).with_name("flags.sh")],
                env=dict(CATEGORY=category, PF=pf, EBUILD_PHASE=phase), text=True).strip()

        self.assertIn("CXXFLAGS=-O0", flags(GMP, "compile"))
        self.assertIn("-D_GNU_SOURCE", flags(PPS, "compile"))
        for cpv in TARGETS:
            self.assertEqual(flags(cpv, "configure"), "")
            self.assertEqual(flags(cpv + "-r9", "compile"), "")


if __name__ == "__main__":
    unittest.main()
