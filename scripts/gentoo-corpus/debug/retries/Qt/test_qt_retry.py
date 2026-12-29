"""Focused offline Qt evidence checks."""
import json
import os
from pathlib import Path
import shutil
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from check_qt import gate, select, verify
from retry_qt import binary, join, TARGETS


class QtEvidence(unittest.TestCase):
    @unittest.skipUnless(os.getenv("QT_RETRY_RUN"), "set QT_RETRY_RUN to a completed run")
    def test_real_captures(self):
        run = Path(os.environ["QT_RETRY_RUN"]).resolve()
        for cpv in TARGETS:
            seed = cpv.replace("/", "__")
            plan = json.loads((run / seed / "retry.json").read_bytes())
            with self.subTest(cpv=cpv), TemporaryDirectory() as tmp:
                root = Path(tmp).resolve() / seed
                shutil.copytree(run / "recaptured" / seed, root, symlinks=True)
                report = root / "qt-evidence.json"
                expected = json.loads(report.read_bytes())
                report.unlink()
                verify(plan, root)
                self.assertEqual(json.loads(report.read_bytes()), expected)
                with (root / "final.elf").open("ab") as f:
                    f.write(b"bad")
                with self.assertRaisesRegex(ValueError, "wrong final ELF"):
                    verify(plan, root)
                (root / "archives").write_text("wrong.tar.gz")
                with self.assertRaisesRegex(ValueError, "compile archive mismatch"):
                    verify(plan, root)

    def test_target_only(self):
        for cpv, output in TARGETS.items():
            link = dict(output=output, cwd=f"/var/tmp/portage/{cpv}/work",
                        flavor="bfd", exit=0, output_kind="dyn", depfile=True,
                        output_sha256="a" * 64, output_size=12)
            probes = [("configure", dict(link, env={"EBUILD_PHASE": "configure"})),
                      ("failed", dict(link, exit=1)), ("tool", dict(link, output="moc"))]
            with self.assertRaises(ValueError):
                select(probes, cpv)
            final = ("final", link)
            name, _, excluded = select([final, *probes], cpv)
            self.assertEqual(name, "final")
            self.assertEqual(len(excluded), 3)
            with self.assertRaises(ValueError):
                select([final, final], cpv)

    def test_last_flags(self):
        with patch.object(gate.subprocess, "run") as run:
            run.return_value.stderr = b""
            text = b"] .debug_info PROGBITS 0 0 42\n(DW_TAG_compile_unit)\n DW_AT_producer : GCC "
            for flags in (b"-O0 -g -O2", b"-g -O0 -g0", b"-O0", b"-g"):
                run.return_value.stdout = text + flags
                with self.assertRaises(ValueError):
                    gate.dwarf("fake")
            run.return_value.stdout = text + b"-g -O0"
            self.assertEqual(gate.dwarf("fake")[1], ["GCC -g -O0"])

    def test_provider_identity(self):
        build = dict(cpv="t", build_ok=True, tree_commit="abc",
                     dependencies='[["qt", {"USE":"gui","BINPKGMD5":"m"}]]')
        dep = dict(cpv="qt", use="gui", sha256="h")
        runtime = dict(cpv="t", base_sha256="b", equal_use_substitutions=[], dependencies=[dep])
        pins = dict(tree="abc", base_tar_sha256="b")
        self.assertEqual(join(build, runtime, {"h": dep}, pins)["qt"]["BINPKGMD5"], "m")
        dep["use"] = "widgets"
        with self.assertRaises(ValueError):
            join(build, runtime, {"h": dep}, pins)

    def test_corrupt_cache(self):
        with TemporaryDirectory() as tmp:
            digest = "0" * 64
            (Path(tmp) / digest).write_bytes(b"bad")
            with self.assertRaisesRegex(ValueError, "sha256 mismatch"):
                binary(Path(tmp), dict(sha256=digest), False)


if __name__ == "__main__":
    unittest.main()
