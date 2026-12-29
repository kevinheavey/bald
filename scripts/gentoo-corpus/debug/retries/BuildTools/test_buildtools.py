"""Offline tests. Pass the stage, packages and links paths to include actual pins."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

import candidates
import generate


class RetryTests(unittest.TestCase):
    def test_phase_and_probe(self):
        cpv = generate.LOGSENTRY
        cwd = f"/var/tmp/portage/{cpv}/work/logcheck-1.1.1"
        row = dict(cwd=cwd, output="./src/logtail", role="shipped", ebuild_phase="install",
                   exit=0, case_id="example")
        probe = dict(row, output="conftest", role="configure-probe")
        plan = dict(cpv=cpv, targets=generate.targets(cpv, [row, probe]))
        record = dict(row, env={"EBUILD_PHASE": "install"}, flavor="bfd", output_sha256="a" * 64)
        self.assertEqual(candidates.match(plan, record)["path"], "logcheck-1.1.1/src/logtail")
        for changes in (dict(output="conftest"), dict(exit=1), dict(cwd="/tmp"),
                        dict(env={"EBUILD_PHASE": "compile"}), dict(flavor="lld"),
                        dict(env={"EBUILD_PHASE": "install", "PF": "other"})):
            self.assertIsNone(candidates.match(plan, dict(record, **changes)))
        with self.assertRaises(ValueError):
            generate.targets(cpv, [probe])
        target, = generate.targets(generate.LIBTOOL, [probe])
        self.assertEqual(target["role"], "build-internal")

    def test_capture_report(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            links = root / "records/links-bfd"
            links.mkdir(parents=True)
            plan = dict(cpv=generate.FROTZ, release_use="unicode ncurses", release_ldflags="",
                        dependencies={"sys-libs/ncurses-x": {"SLOT": "0"}},
                        targets=[dict(path="frotz-2.55/dfrotz", phase="compile")])
            (root / "retry.json").write_text(json.dumps(plan))
            (root / "status").write_text("0")
            (root / "records/installed.json").write_text('{"packages":[]}')
            flags = dict(USE="ncurses unicode", CFLAGS=generate.FLAGS,
                         CXXFLAGS=generate.FLAGS, LDFLAGS="")
            (root / "effective.json").write_text(json.dumps(flags))
            self.assertTrue(candidates.report(root)["missing"])
            link = dict(cwd=f"/var/tmp/portage/{generate.FROTZ}/work/frotz-2.55",
                        env={"EBUILD_PHASE": "compile"}, output="dfrotz",
                        exit=0, flavor="bfd", output_sha256="a" * 64)
            (links / "one.json").write_text(json.dumps(link))
            report = candidates.report(root)
            self.assertFalse(report["missing"])
            self.assertTrue(report["dependency_differences"])
            for key, value in (("USE", ""), ("CFLAGS", "-O0 -g -O3"), ("CXXFLAGS", "-O0")):
                (root / "effective.json").write_text(json.dumps({**flags, key: value}))
                with self.assertRaises(ValueError):
                    candidates.report(root)

    def test_digest(self):
        with self.assertRaises(ValueError):
            generate.verify(Path(__file__), "0" * 64)

    @unittest.skipUnless(len(sys.argv) == 4, "supply three pinned inputs")
    def test_real_plans(self):
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp) / "generated"
            subprocess.run([sys.executable, "-B", generate.__file__, *sys.argv[1:], out], check=True)
            names = []
            for cpv in generate.PINS:
                seed = out / cpv
                script = seed / "compile.sh"
                subprocess.run(["bash", "-n", script], check=True)
                plan = json.loads((seed / "retry.json").read_text())
                self.assertIn(generate.FLAGS, script.read_text())
                self.assertIn("sys-libs/glibc-2.43-r7", plan["dependencies"])
                self.assertIn(cpv.split("/")[1] + ".ebuild", script.read_text())
                names.extend(Path(t["path"]).name for t in plan["targets"])
            self.assertCountEqual(names, "apachetop logtail testdisk photorec fidentify screen "
                                  "libltdl.so.7.3.3 dfrotz frotz liblpsolve55.so lp_solve".split())


if __name__ == "__main__":
    unittest.main(argv=sys.argv[:1])
