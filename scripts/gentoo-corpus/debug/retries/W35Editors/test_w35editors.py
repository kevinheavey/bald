"""Offline controls with optional W35_CACHE, W35_RESULTS and W35_NEGATIVE checks."""

import io
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tarfile
import tempfile
import unittest

import filter_base
import prepare

sys.path.insert(0, str(prepare.HERE.parents[2]))
import verify


class Staging(unittest.TestCase):
    def test_filter(self):
        with tempfile.TemporaryDirectory() as tmp:
            base = Path(tmp) / "base.tar"
            public = sorted(filter_base.PUBLIC)
            with tarfile.open(base, "w") as src:
                for name in [*public, "etc/portage/gnupg/pass",
                             "etc/portage/gnupg/private-keys-v1.d/key", "root/.netrc",
                             "home/user/.docker/config.json", "usr/bin/bash", "var/cache/x",
                             "var/db/repos/gentoo", "var/db/repos/gentoo/anything"]:
                    src.addfile(tarfile.TarInfo("./" + name))
            stream = io.BytesIO()
            filter_base.filtered(base, stream)
            stream.seek(0)
            with tarfile.open(fileobj=stream) as got:
                self.assertEqual(got.getnames(), ["./" + n for n in [*public, "usr/bin/bash"]])

    def test_variant(self):
        cpv = prepare.TARGETS[0]
        dep = "dev-libs/gobject-introspection-1.86.0-r1"
        owner = prepare.DONORS[dep]
        row = dict(USE="a b", SLOT="1", BINPKGMD5="1" * 32, BUILD_TIME="4")
        target = dict(build_ok=True, tree_commit=prepare.release.TREE, restrict="", use="", license="MIT",
                      dependencies=json.dumps([[cpv, {}], [dep, row]]), package_use="")
        packages = {cpv: target, owner: dict(dependencies=json.dumps([[dep, row]]))}
        runtime = {key: dict(base_sha256=prepare.release.DIGESTS["base.tar"],
                             dependencies=[], outputs=[], equal_use_substitutions=[])
                   for key in packages}
        donor = runtime[owner]
        donor["dependencies"].append(dict(cpv=dep, use="b a", sha256="2" * 64))
        self.assertIn(dep, prepare.select(cpv, packages, runtime, {})["binaries"])
        for field in row:
            with self.subTest(field=field), self.assertRaises(ValueError):
                packages[owner]["dependencies"] = json.dumps([[dep, {**row, field: "wrong"}]])
                prepare.select(cpv, packages, runtime, {})
        packages[owner]["dependencies"] = json.dumps([[dep, row]])
        donor["equal_use_substitutions"] = [dep]
        with self.assertRaisesRegex(ValueError, "substitution"):
            prepare.select(cpv, packages, runtime, {})

    def test_binhost(self):
        pins = prepare.binhost()
        for name in ("x11-misc/shared-mime-info-2.5.1", "dev-util/glib-utils-2.88.4",
                     "dev-util/itstool-2.0.7_p20250326", "x11-base/xorg-proto-2025.1"):
            self.assertIn(name, pins)
        for item in pins.values():
            self.assertRegex(item["sha256"], "^[0-9a-f]{64}$")
            self.assertTrue(item["url"].startswith(prepare.BINHOST))
        self.assertNotEqual(pins["acct-user/messagebus-0-r3"], pins["acct-group/messagebus-0-r3"])


class Capture(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name).resolve()
        (self.root / "records").mkdir()
        self.dep = "x11-libs/cairo-1.18.4-r1"
        row = dict(USE="X glib", SLOT="0", BUILD_TIME="123", BINPKGMD5="a" * 32)
        installed = {name: row.copy() for name in [self.dep, *verify.SUPPORT]}
        self.plan = dict(cpv=prepare.TARGETS[0], archives={"gedit.tar": "x", "libgd.tar": "y"},
                         license="GPL-2+", base=[],
                         installed=installed, use="python", binaries={self.dep: {}},
                         outputs=["gedit", "libgedit-49.so"])
        self.inventory = dict(target=self.plan["cpv"], packages=[
            dict(cpv=name, **data) for name, data in installed.items()])
        for pkg in self.inventory["packages"][1:]:
            pkg.update(CHOST="x86_64-pc-linux-gnu", CFLAGS="-O2 -pipe", CXXFLAGS="-O2 -pipe",
                       LDFLAGS=verify.gate.LDFLAGS)
        self.effective = dict(USE="python", A="gedit.tar libgd.tar", CHOST="x86_64-pc-linux-gnu",
                              LICENSE="GPL-2+", RESTRICT="", CFLAGS="-O0 -g -pipe -Wno-incompatible-pointer-types",
                              CXXFLAGS="-O0 -g -pipe", LDFLAGS=verify.gate.LDFLAGS)
        (self.root / "status").write_text("0\n")
        (self.root / "archives").write_text(self.effective["A"] + "\n")

    def check(self):
        (self.root / "records/installed.json").write_text(json.dumps(self.inventory))
        (self.root / "effective.json").write_text(json.dumps(self.effective))
        return verify.verify_metadata(self.root, self.plan)

    def test_compile_phase(self):
        self.assertEqual(self.check()["A"], "gedit.tar libgd.tar")
        for field, bad in [("A", "gedit.tar"), ("USE", "python test"),
                           ("CFLAGS", "-O0 -g -pipe -O2"), ("CXXFLAGS", "-O0 -g -pipe -g0"),
                           ("LDFLAGS", ""), ("CHOST", "i686-pc-linux-gnu"),
                           ("LICENSE", "unknown"), ("RESTRICT", "mirror")]:
            old = self.effective[field]
            self.effective[field] = bad
            with self.subTest(field=field), self.assertRaises(ValueError):
                self.check()
            self.effective[field] = old
        (self.root / "archives").write_text("gedit.tar libgd.tar\ngedit.tar libgd.tar\n")
        self.check()
        (self.root / "archives").write_text("gedit.tar libgd.tar\ngedit.tar\n")
        with self.assertRaisesRegex(ValueError, "A mismatch"):
            self.check()
        (self.root / "archives").write_text("gedit.tar\n")
        with self.assertRaisesRegex(ValueError, "A mismatch"):
            self.check()
        self.effective["A"] = "gedit.tar"
        with self.assertRaisesRegex(ValueError, "A mismatch"):
            self.check()

    def test_wrong_target_and_status(self):
        self.inventory["target"] = prepare.TARGETS[1]
        with self.assertRaisesRegex(ValueError, "target mismatch"):
            self.check()
        self.plan["cpv"] = prepare.TARGETS[1]
        with self.assertRaisesRegex(ValueError, "CFLAGS"):
            self.check()
        self.effective["CFLAGS"] = "-O0 -g -pipe"
        self.check()
        (self.root / "status").write_text("1\n")
        with self.assertRaisesRegex(ValueError, "build failed"):
            self.check()

    def test_source_helpers_and_base(self):
        self.plan["base"] = ["sys-libs/glibc-2.43-r7"]
        with self.assertRaisesRegex(ValueError, "missing"):
            self.check()
        self.plan["base"] = []
        self.inventory["packages"][1]["CFLAGS"] = "-O3"
        with self.assertRaisesRegex(ValueError, "tool flags"):
            self.check()

    def test_installed(self):
        rows = self.inventory["packages"]
        for field in ("BINPKGMD5", "USE", "SLOT", "BUILD_TIME"):
            old = rows[0][field]
            rows[0][field] = "wrong"
            with self.subTest(field=field), self.assertRaises(ValueError):
                self.check()
            rows[0][field] = old
        del rows[0]
        with self.assertRaisesRegex(ValueError, "missing"):
            self.check()

    def test_release_inputs(self):
        dep = "/usr/lib64/libgtk.so.0"
        link = dict(output="gedit/gedit", system={dep: "a" * 64})
        self.plan["links"] = {"gedit": link}
        record = dict(output=link["output"], inputs=[
            dict(path="/usr/lib64/libgtk.so", real=dep, sha256="a" * 64)])
        self.assertEqual(verify.reference_inputs(self.plan, record), link)
        record["inputs"][0]["sha256"] = "b" * 64
        with self.assertRaisesRegex(ValueError, "changed release input"):
            verify.reference_inputs(self.plan, record)
        record["output"] = "wrong/gedit"
        with self.assertRaisesRegex(ValueError, "output path"):
            verify.reference_inputs(self.plan, record)

    def test_complete_outputs(self):
        names = self.plan["outputs"] + sorted(verify.HELPERS)
        evidence = {key: dict(output="dir/" + name) for key, name in enumerate(names)}
        verify.coverage(self.plan, evidence)
        evidence[0] = evidence[1]
        with self.assertRaisesRegex(ValueError, "output set"):
            verify.coverage(self.plan, evidence)


@unittest.skipUnless(os.environ.get("W35_CACHE"), "set W35_CACHE for pinned-index checks")
class Release(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.cache = Path(os.environ["W35_CACHE"])
        cls.jobs, cls.sources, _ = prepare.inputs(cls.cache, False)

    def test_lock(self):
        jobs = self.jobs
        self.assertEqual(set(jobs), set(prepare.TARGETS))
        self.assertEqual([len(j["outputs"]) for j in jobs.values()], [11, 4, 1, 3, 1])
        self.assertEqual([len(j["binaries"]) for j in jobs.values()], [58, 59, 62, 58, 65])
        self.assertEqual(len(self.sources[prepare.TARGETS[0]]["files"]), 2)
        self.assertEqual(set().union(*(set(j["binaries"]) for j in jobs.values()))
                         & prepare.binhost().keys(), prepare.binhost().keys())
        self.assertEqual(len({b["sha256"] for j in jobs.values() for b in j["binaries"].values()}), 88)
        self.assertEqual(sum(len(r["system"]) for j in jobs.values() for r in j["links"].values()), 850)
        for cpv, job in jobs.items():
            with self.subTest(cpv=cpv):
                self.assertEqual(len(job["base"]), 304)
                self.assertFalse(any(n.startswith("dev-util/intltool-") for n in job["installed"]))
                self.assertTrue({"dev-util/glib-utils-2.88.4", "dev-util/itstool-2.0.7_p20250326",
                                 "x11-libs/pango-1.58.2", "x11-libs/cairo-1.18.4-r1",
                                 "x11-misc/shared-mime-info-2.5.1"} <= job["binaries"].keys())

    @unittest.skipUnless(os.environ.get("W35_RESULTS"), "set W35_RESULTS for real captures")
    def test_results(self):
        for cpv, job in self.jobs.items():
            with self.subTest(cpv=cpv):
                dest = (Path(os.environ["W35_RESULTS"]) / cpv.replace("/", "__")).resolve()
                report = json.loads((dest / "evidence.json").read_bytes())
                self.assertTrue(report["ok"])
                self.assertEqual(report["linker_sha256"], verify.gate.LINKER)
                self.assertEqual(report["cpv"], cpv)
                capture = dest / "corpus"
                self.assertEqual(report["effective"], verify.verify_metadata(capture, job))
                self.assertEqual(report["archive_sha256"], job["archives"])
                self.assertEqual((capture / "sources.sha256").read_text(),
                                 "".join(f"{sha}  {name}\n" for name, sha in job["archives"].items()))
                verify.coverage(job, report["evidence"])
                records = capture / "records/links-bfd"
                included = {row["record"] for row in report["evidence"].values()}
                excluded = {row["record"] for row in report["excluded"]}
                self.assertEqual({p.name for p in records.glob("*.json")}, included | excluded)
                self.assertFalse(included & excluded)
                for row in report["excluded"]:
                    self.assertEqual(row["reason"], "configure probe")
                for case in report["evidence"].values():
                    raw = records / case["record"]
                    self.assertEqual(case["capture_sha256"], verify.replay.sha256(raw))
                    record = json.loads(raw.read_bytes())
                    link = verify.reference_inputs(job, record)
                    self.assertEqual(case["reference"], record["output_sha256"])
                    self.assertEqual(case["release_role"], link["role"])
                    self.assertEqual(case["matched_inputs"], len(link["system"]))
                    self.assertTrue(case["identical"] and case["objects"])
                    self.assertEqual(case["status"], "identical")
                    self.assertGreater(case["compile_units"], 0)
                    self.assertGreater(case["debug_info_bytes"], 0)
                    self.assertEqual(case["exit"], 0)
                    self.assertEqual(case["actual"], case["reference"])
                    self.assertRegex(case["reference"], "^[0-9a-f]{64}$")
                    for obj in case["objects"]:
                        result = report["objects"][obj["sha256"]]
                        self.assertGreater(result["debug_info_bytes"], 0)
                        for p in result["producers"]:
                            self.assertEqual([x for x in p.split() if x.startswith("-O")][-1], "-O0")
                            self.assertIn("-g", p.split())

    @unittest.skipUnless(os.environ.get("W35_NEGATIVE") == "1", "set W35_NEGATIVE=1 to use Docker")
    def test_changed_reference(self):
        cpv = prepare.TARGETS[2]
        name = cpv.replace("/", "__")
        original = Path(os.environ["W35_RESULTS"]) / name
        good, = json.loads((original / "evidence.json").read_bytes())["evidence"].values()
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            copy = root / "changed" / name / "corpus"
            shutil.copytree(original / "corpus", copy, symlinks=True)
            path = copy / "records/links-bfd" / good["record"]
            data = json.loads(path.read_bytes())
            data["output_sha256"] = "0" * 64
            path.write_text(json.dumps(data))
            proc = subprocess.run(["bash", prepare.HERE / "run.sh", "--replay", root / "changed",
                                   self.cache, root / "out", cpv])
            self.assertEqual(proc.returncode, 1)
            report = json.loads((root / "out" / "results" / name / "evidence.json").read_bytes())
            self.assertFalse(report["ok"])
            bad, = report["evidence"].values()
            self.assertEqual(bad["status"], "differs")
            self.assertEqual(bad["actual"], good["reference"])
            self.assertEqual(bad["reference"], "0" * 64)


if __name__ == "__main__":
    unittest.main()
