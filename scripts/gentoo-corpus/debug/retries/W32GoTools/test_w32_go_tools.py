from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import seed
import verify


class GoTools(unittest.TestCase):
    def test_offline_integrity(self):
        with tempfile.TemporaryDirectory() as tmp, patch("seed.subprocess.run") as run:
            cache = Path(tmp)
            (cache / "pilot.sums").write_bytes(b"wrong")
            with self.assertRaisesRegex(ValueError, "SHA-256 mismatch"):
                seed.prepare(cache, cache / "out")
            run.assert_not_called()

    def test_phase_and_origin(self):
        packages, links = [], []
        for cpv, case in seed.CASES.items():
            packages.append(dict(cpv=cpv, build_ok=True, use=seed.USE, ldflags="",
                                 dependencies='[["dev-lang/go-1.27.4",'
                                 '{"BINPKGMD5":"6f2572dd49a44be847a4f3106f7aa70b"}]]'))
            row = dict(cpv=cpv, case_id=case, machine="x86-64", role="shipped",
                       origin="full-build", exit=0, output_kind="dyn", flavor="lld",
                       ebuild_phase="install" if "micro" in cpv else "compile")
            links.extend([row, dict(row, origin="test-build", ebuild_phase="compile"),
                          dict(row, role="configure-probe"), dict(row, exit=1)])
        self.assertEqual(set(seed.select(packages, links)), set(verify.ARCHIVES))

    def test_go_output(self):
        cpv = "dev-db/rqlite-9.4.1"
        prefix = f"/var/tmp/portage/{cpv}/temp/"
        link = dict(mode="bfd", flavor="bfd", exit=0, env={"EBUILD_PHASE": "compile"},
                    output=prefix + "go-build123/b234/exe/a.out", output_sha256="a" * 64, args=[])
        self.assertTrue(verify.final_link(cpv, link))
        for change in (dict(output=prefix + "go-link-123/a.out"), dict(exit=1),
                       dict(flavor="lld"), dict(args=["-s"]), dict(env={})):
            self.assertFalse(verify.final_link(cpv, link | change))

    def test_compile_evidence(self):
        for cpv, names in verify.ARCHIVES.items():
            env = dict(A=" ".join(names), CFLAGS=verify.FLAGS, CXXFLAGS=verify.FLAGS,
                       LDFLAGS="", USE=seed.USE)
            release = dict(use=seed.USE, ldflags="")
            commands = ["-O2 -c file.c -O0 -g"]
            verify.check_settings(cpv, env, release, commands)
            for change in (dict(A=next(iter(names))), dict(A=env["A"] + " extra"),
                           dict(CXXFLAGS="-O2"), dict(USE="test")):
                with self.assertRaises(ValueError):
                    verify.check_settings(cpv, env | change, release, commands)
            for bad in ([], ["-c - -O0 -g"], ["-c x.c -O0 -g -O2"], ["-c x.c -O0 -g0"]):
                with self.assertRaises(ValueError):
                    verify.check_settings(cpv, env, release, bad)


if __name__ == "__main__":
    unittest.main()
