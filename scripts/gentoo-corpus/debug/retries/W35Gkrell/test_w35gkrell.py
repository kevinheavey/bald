"""Offline regressions. Set W35_GKRELL_RUN to also audit a complete six-plugin run."""
from io import BytesIO
import hashlib
import json
import os
from pathlib import Path
import sys
import tarfile
import tempfile
import unittest
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parents[2])]
import retry
import verify

CLOCK = "x11-plugins/gkrellaclock-0.3.4-r2"
GTK = "x11-libs/gtk+-2.24.33-r4"
# Direct compilation units and excluded probes, respectively.
CASES = {
    CLOCK: (1, 0),
    "x11-plugins/gkrellfire-0.4.2-r2": (1, 0),
    "x11-plugins/gkrellm-bluez-0.2-r3": (6, 15),
    "x11-plugins/gkrellmss-2.6-r5": (5, 2),
    "x11-plugins/gkrellmwireless-2.0.3-r3": (1, 0),
    "x11-plugins/gkrellshoot-0.4.4-r5": (1, 0),
}


class Retry(unittest.TestCase):
    def test_scope(self):
        self.assertEqual(retry.TARGETS.keys(), CASES.keys())
        self.assertEqual(len(set(retry.TARGETS.values())), 6)
        self.assertEqual(retry.EXTRA, {
            "x11-plugins/gkrellm-bluez-0.2-r3": ["net-wireless/bluez-5.87"],
            "x11-plugins/gkrellmss-2.6-r5": ["media-libs/alsa-lib-1.2.16.1", "sci-libs/fftw-3.3.10-r1"],
        })

    @patch.object(retry, "DONORS", {})
    def test_donor(self):
        deps = [dict(cpv=str(i), use="a b", sha256=str(i)) for i in range(26)]
        row = dict(dependencies=deps, base_sha256=retry.release.DIGESTS["base.tar"],
                   equal_use_substitutions=[])
        snap = {d["cpv"]: dict(USE="b a", BINPKGMD5="original") for d in deps}
        args = ({retry.COMMON: snap}, {retry.COMMON: row}, {d["sha256"]: {} for d in deps})
        self.assertEqual(retry.binary_plan(*args)["1"]["md5"], "original")
        row["equal_use_substitutions"].append("1")
        with self.assertRaisesRegex(ValueError, "substituted"):
            retry.binary_plan(*args)
        row["equal_use_substitutions"].clear()
        snap["1"]["USE"] = "a"
        with self.assertRaises(ValueError):
            retry.binary_plan(*args)

    def test_source_selection(self):
        targets = {cpv: dict(use="amd64") for cpv in CASES}
        support = {cpv: dict(USE="amd64") for cpv in (retry.MIME, retry.XML, retry.GLIB)}
        support[retry.GKRELLM] = dict(USE="X amd64 server")
        rows = {"configurations": [], "sources": []}
        for cpv in [*targets, *support]:
            file = "sources/" + cpv + ".tgz"
            use = "server amd64" if cpv == retry.GKRELLM else "amd64"
            rows["configurations"].append(dict(cpv=cpv, use=use, files=[file],
                                                ebuild="gentoo/" + cpv, ebuild_sha256="e" * 64))
            rows["sources"].append(dict(cpv=cpv, file=file, size=123, sha256="a" * 64))

        def table(name, key, cpvs):
            return rows[name]

        archives = retry.source_plan(table, support, targets)
        self.assertEqual(archives[CLOCK]["file"], "gkrellaclock-0.3.4-r2.tgz")
        self.assertIn(retry.GLIB_UTILS, archives)
        rows["sources"].append(rows["sources"][0])
        with self.assertRaises(ValueError):
            retry.source_plan(table, support, targets)
        rows["sources"].pop()
        targets[CLOCK]["use"] = "other"
        with self.assertRaises(ValueError):
            retry.source_plan(table, support, targets)

    def test_metadata(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            (root / "records").mkdir()
            archive = "gkrellaclock-0.3.4.tar.gz"
            dep = dict(USE="X nls", SLOT="2", BINPKGMD5="a" * 32, BUILD_TIME="100")
            plan = dict(targets={CLOCK: dict(use="amd64", output="gkrellaclock.so", extra=[])},
                        archives={CLOCK: dict(file=archive, sha256="b" * 64)},
                        common=[GTK], binaries={GTK: dep}, base={}, support={})
            effective = dict(A=archive, USE="amd64", CHOST="x86_64-pc-linux-gnu", LICENSE="GPL-2",
                             RESTRICT="", CFLAGS="-O0 -g -pipe", CXXFLAGS="-O0 -g -pipe",
                             LDFLAGS=verify.gate.LDFLAGS)
            installed = dict(target=CLOCK, packages=[dict(cpv=GTK, **dep)])
            for name, data in [("status", "0"), ("build.ns", "1"), ("archive.sha256", "b" * 64),
                               ("archives", archive), ("effective.json", json.dumps(effective)),
                               ("records/installed.json", json.dumps(installed))]:
                (root / name).write_text(data)
            self.assertEqual(verify.metadata(root, plan, CLOCK), effective)

            def reject(name, data):
                file = root / name
                original = file.read_bytes()
                file.write_text(data)
                with self.subTest(name=name, data=data), self.assertRaises(ValueError):
                    verify.metadata(root, plan, CLOCK)
                file.write_bytes(original)

            reject("status", "1")
            reject("archives", archive + "\nwrong.tar")
            reject("archive.sha256", "c" * 64)
            for key, value in [("CFLAGS", "-O0 -g -pipe -O2"), ("CXXFLAGS", "-O0"),
                               ("A", "other.tgz"), ("USE", "nls")]:
                reject("effective.json", json.dumps(effective | {key: value}))
            for key in ("BINPKGMD5", "BUILD_TIME", "USE", "SLOT"):
                altered = installed["packages"][0] | {key: "different"}
                reject("records/installed.json", json.dumps(installed | {"packages": [altered]}))
            reject("records/installed.json", json.dumps(installed | {"packages": []}))

    def test_plugin_units(self):
        direct = [dict(path="gkrellaclock.o", sha256="x")]
        objects = {"x": dict(producers=["GCC -O2 -g -O0"])}
        verify.check_direct("gkrellaclock.so", direct, objects)
        for output, actual in [("gkrellaclock.so", []), ("gkrellfire.so", direct),
                               ("gkrellmss.so", direct), ("gkrellmbluez.so", direct)]:
            with self.assertRaises(ValueError):
                verify.check_direct(output, actual, objects)
        for bad in ["-g -O0 -O2", "-g -O0 -O", "-O0", "-g3 -O0", "-g"]:
            with self.assertRaises(ValueError):
                verify.check_direct("gkrellaclock.so", direct, {"x": dict(producers=[bad])})

    def test_capture_members(self):
        for name, kind in [("../file", tarfile.REGTYPE), ("/file", tarfile.REGTYPE),
                           ("file", tarfile.SYMTYPE), ("file", tarfile.LNKTYPE)]:
            stream = BytesIO()
            with tarfile.open(fileobj=stream, mode="w") as archive:
                info = tarfile.TarInfo(name)
                info.type = kind
                archive.addfile(info)
            stream.seek(0)
            with tempfile.TemporaryDirectory() as tmp, self.assertRaises(ValueError):
                verify.unpack_capture(stream, Path(tmp))

    @unittest.skipUnless(os.getenv("W35_GKRELL_RUN"), "needs a complete local run")
    def test_six_captures(self):
        run = Path(os.environ["W35_GKRELL_RUN"])
        plan = json.loads((run / "seed/inputs.json").read_bytes())
        self.assertEqual(plan["targets"].keys(), CASES.keys())
        self.assertEqual((len(plan["base"]), len(plan["common"]), len(plan["support"])), (304, 30, 8))
        self.assertEqual([n for n, p in plan["binaries"].items() if p["md5"] != p["BINPKGMD5"]],
                         [retry.BLUEZ])
        for cpv, (units, probes) in CASES.items():
            with self.subTest(cpv=cpv):
                dest = run / "recaptured" / cpv.replace("/", "__")
                proof = json.loads((dest / "evidence.json").read_bytes())
                archive = plan["archives"][cpv]
                self.assertEqual(proof["cpv"], cpv)
                self.assertTrue(proof["ok"])
                self.assertEqual(proof["status"], "identical")
                self.assertEqual(proof["linker_sha256"], verify.gate.LINKER)
                self.assertEqual((proof["reference_exit"], proof["exit"]), (0, 0))
                self.assertEqual(proof["reference"], proof["output_sha256"])
                self.assertEqual(proof["output"], retry.TARGETS[cpv])
                self.assertEqual(proof["effective"]["A"], archive["file"])
                self.assertEqual(proof["archive_sha256"], archive["sha256"])
                self.assertIn(GTK, proof["binary_providers"])
                self.assertEqual(len(proof["excluded"]), probes)
                self.assertEqual(len(proof["objects"]), units)
                self.assertTrue(all(p["debug_info_bytes"] > 0 for p in proof["objects"].values()))
                verify.check_direct(proof["output"], proof["direct_objects"], proof["objects"])
                with tarfile.open(dest / "corpus.tar") as capture:
                    for name, digest in [("reference.so", proof["reference"]),
                                         ("records/links-bfd/" + proof["record"], proof["capture_sha256"])]:
                        member = capture.getmember("./" + name)
                        self.assertTrue(member.isfile())
                        with capture.extractfile(member) as data:
                            self.assertEqual(hashlib.file_digest(data, "sha256").hexdigest(), digest)


if __name__ == "__main__":
    unittest.main()
