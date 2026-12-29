import io
from pathlib import Path
import subprocess
import tarfile
import tempfile
import unittest
from unittest.mock import patch

import evidence
import retry


class OCamlDeps(unittest.TestCase):
    def test_plan(self):
        packages = retry.LOCK["packages"]
        self.assertEqual(list(packages), (retry.HERE / "packages").read_text().splitlines())
        self.assertEqual(len(packages), 17)
        used = set()
        for cpv, spec in packages.items():
            deps = spec["dependencies"]
            self.assertNotIn(cpv, deps)
            self.assertIn("dev-lang/ocaml-4.14.2", deps)
            self.assertTrue(set(deps) & {"dev-ml/dune-3.20.2", "dev-ml/findlib-1.9.6-r1"})
            self.assertEqual(spec["archive"]["cpv"], cpv)
            self.assertIn("/d816a027f196fc4fa25e17e3fa50815deac0e394/distfiles/",
                          spec["archive"]["url"])
            self.assertEqual(spec["ldflags"], evidence.gate.LDFLAGS)
            used.update(deps)
        self.assertEqual(used, set(retry.LOCK["objects"]))
        self.assertEqual(len(used), 15)
        for dep in retry.LOCK["objects"].values():
            self.assertEqual(dep.get("original", False), dep["archive_md5"] == dep["build_md5"])

    def test_corrupt_cache_rejected_offline(self):
        with tempfile.TemporaryDirectory() as tmp, patch("retry.download") as fetch:
            dep = retry.LOCK["objects"]["dev-lang/ocaml-4.14.2"]
            (Path(tmp) / dep["sha256"]).write_bytes(b"wrong")
            with self.assertRaises(ValueError):
                retry.binary(Path(tmp), dep, False)
            fetch.assert_not_called()

    def test_archives(self):
        spec = retry.LOCK["packages"]["dev-ml/num-1.6-r1"]
        name = spec["archive"]["file"]
        env = dict(A=name, USE=spec["use"])
        evidence.archives(spec, env, name)
        for other in ("", name + " extra", name + " " + name):
            with self.assertRaises(ValueError):
                evidence.archives(spec, env, other)
            with self.assertRaises(ValueError):
                evidence.archives(spec, dict(env, A=other), name)

    def test_producer(self):
        for flags, valid in (("-O2 -g -O0", True), ("-O0 -g -O2", False),
                             ("-O0 -g0", False), ("-g", False)):
            data = ("] .debug_info PROGBITS 0000 0000 0010\n(DW_TAG_compile_unit)\n"
                    f"DW_AT_producer : GNU C23 {flags}\n").encode()
            result = subprocess.CompletedProcess([], 0, data, b"")
            with patch.object(evidence.gate.subprocess, "run", return_value=result):
                if valid:
                    self.assertEqual(evidence.gate.dwarf("test")[0], 16)
                else:
                    with self.assertRaises(ValueError):
                        evidence.gate.dwarf("test")

    def test_raw_traversal(self):
        with tempfile.TemporaryDirectory() as tmp:
            raw = Path(tmp) / "raw.tar"
            with tarfile.open(raw, "w") as archive:
                archive.addfile(tarfile.TarInfo("../bad"), io.BytesIO())
            with self.assertRaises(ValueError):
                evidence.unpack(raw, Path(tmp) / "capture")


if __name__ == "__main__":
    unittest.main()
