"""Offline unit tests. W33_RUN and W33_CONTROLS also check real captures."""

import hashlib
import json
import os
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE.parents[1]), str(HERE.parents[2])]
from retries.W33LegacyC import prepare, verify

SPLITVT = "app-misc/splitvt-1.6.6_p7"
SOBEX = "app-mobilephone/sobexsrv-1.0.1-r3"
TF = "games-mud/tf-5.0_beta8_p8-r1"
PHOTO = "media-gfx/gphotofs-1.0"
ARCHIVES = {
    SPLITVT: ("splitvt-1.6.6.tar.gz splitvt_1.6.6-7.diff.gz "
              "splitvt-1.6.6_p7-fix-build-for-clang16.patch.xz"),
    SOBEX: "sobexsrv-1.0.1.tar.gz sobexsrv-1.0.1-fix64.patch",
    TF: "tf-50b8.tar.gz tf5_5.0beta8-8.debian.tar.xz tf-allrootpatch.txt tf-allsrcpatch.txt",
    PHOTO: "gphotofs-1.0.tar.bz2",
}


class LegacyC(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name).resolve()
        self.links = self.root / "records/links-bfd"
        self.links.mkdir(parents=True)

    def test_scope(self):
        pins = prepare.PINS
        self.assertEqual(pins["base"]["sha256"], prepare.release.DIGESTS["base.tar"])
        self.assertTrue(prepare.PILOT.endswith(f"/{prepare.release.REVISION}/{prepare.release.PILOT}/"))
        self.assertEqual(set(pins["targets"]), set(ARCHIVES))
        self.assertEqual(set(verify.OUTPUTS), set(ARCHIVES))
        deps = set()
        for cpv, job in pins["targets"].items():
            self.assertCountEqual([Path(p).name for p in job["archives"]], ARCHIVES[cpv].split())
            deps.update(job["dependencies"])
            self.assertEqual(set(job["dependencies"]),
                             {lib["owner"] for lib in job.get("libraries", {}).values()})
        self.assertEqual(deps, set(pins["binaries"]))
        self.assertEqual(len(deps), 7)

    def test_offline_integrity(self):
        with patch("subprocess.run", side_effect=AssertionError("unexpected subprocess")):
            with self.assertRaises(FileNotFoundError):
                prepare.prepare(self.root, [SPLITVT], self.root / "new")
            (self.root / "SHA256SUMS").write_bytes(b"corrupt")
            with self.assertRaisesRegex(ValueError, "wrong sha256"):
                prepare.prepare(self.root, [SPLITVT], self.root / "new")

    def test_effective(self):
        # Use an empty synthetic base in the following metadata tests.
        self.enterContext(patch.dict(verify.PINS, inventory_sha256=hashlib.sha256(b"[]").hexdigest()))
        installed = dict(target=SPLITVT, packages=[], input_owners={})
        (self.root / "records/installed.json").write_text(json.dumps(installed))
        (self.root / "status").write_text("0")
        (self.root / "archives").write_text(ARCHIVES[SPLITVT])
        digests = self.root / "distfiles.sha256"
        data = verify.PINS["targets"][SPLITVT]["archives"]
        digests.write_text("".join(f"{h}  {Path(f).name}\n" for f, h in data.items()))
        good = dict(verify.FLAGS, A=ARCHIVES[SPLITVT], CHOST="x86_64-pc-linux-gnu",
                    USE=verify.PINS["targets"][SPLITVT]["use"], LICENSE="GPL-2", RESTRICT="")
        effective = self.root / "effective.json"
        effective.write_text(json.dumps(good))
        self.assertEqual(verify.metadata(self.root, SPLITVT), (good, {}))
        for key, value in (("A", ""), ("A", good["A"] + " extra"), ("USE", ""),
                           ("CFLAGS", "-O0 -g -pipe -O2"), ("CXXFLAGS", "-O0 -g0 -pipe"),
                           ("LDFLAGS", ""), ("RESTRICT", "fetch")):
            with self.subTest(key=key), self.assertRaises(ValueError):
                effective.write_text(json.dumps(dict(good, **{key: value})))
                verify.metadata(self.root, SPLITVT)
        effective.write_text(json.dumps(good))
        (self.root / "archives").write_text(" ".join(reversed(good["A"].split())))
        with self.assertRaisesRegex(ValueError, "compile A"):
            verify.metadata(self.root, SPLITVT)
        (self.root / "archives").write_text(good["A"])
        digests.write_text("wrong")
        with self.assertRaisesRegex(ValueError, "distfile SHA-256"):
            verify.metadata(self.root, SPLITVT)
        (self.root / "status").write_text("1")
        with self.assertRaisesRegex(ValueError, "build failed"):
            verify.metadata(self.root, SPLITVT)

    def test_public_bluez(self):
        self.enterContext(patch.dict(verify.PINS, inventory_sha256=hashlib.sha256(b"[]").hexdigest()))
        dep = "net-wireless/bluez-5.87"
        pkg = verify.PINS["binaries"][dep]
        row = dict(cpv=dep, USE=pkg["use"], SLOT=pkg["slot"],
                   BUILD_TIME=pkg["build_time"], BINPKGMD5=pkg["md5"])
        verify.check_installed([row], [dep])
        for rows in ([], [row, row], [dict(row, BINPKGMD5=pkg["historical_md5"])],
                     [dict(row, USE="")], [row, dict(cpv="extra/pkg-1")]):
            with self.assertRaises(ValueError):
                verify.check_installed(rows, [dep])

    def test_library_identity(self):
        libs = verify.PINS["targets"][SOBEX]["libraries"]
        inputs = [dict(path=p, sha256=lib["sha256"]) for p, lib in libs.items()]
        owners = {p: lib["owner"] for p, lib in libs.items()}
        verify.check_libraries(SOBEX, inputs, owners)
        for bad in ([], inputs[1:], [*inputs, inputs[0]], [dict(inputs[0], sha256=""), inputs[1]]):
            with self.assertRaisesRegex(ValueError, "release library"):
                verify.check_libraries(SOBEX, bad, owners)
        with self.assertRaisesRegex(ValueError, "release library"):
            verify.check_libraries(SOBEX, inputs, {})

    def test_require_one_application(self):
        link = dict(cwd=f"/var/tmp/portage/{TF}/work/src", env={"EBUILD_PHASE": "compile"},
                    output="tf", flavor="bfd", output_kind="dyn", depfile=True,
                    output_sha256="a" * 64, output_size=123, exit=0)
        (self.links / "probe.json").write_text(json.dumps(dict(link, output="conftest", exit=1)))
        (self.links / "helper.json").write_text(json.dumps(dict(link, output="makehelp")))
        with self.assertRaisesRegex(ValueError, "missing"):
            verify.select(self.root, TF)
        (self.links / "app.json").write_text(json.dumps(link))
        name, _, excluded = verify.select(self.root, TF)
        self.assertEqual(name, "app.json")
        self.assertEqual(set(excluded), {"probe.json", "helper.json"})
        for extra in (link, dict(link, output="unexpected"), dict(link, exit=1)):
            (self.links / "other.json").write_text(json.dumps(extra))
            with self.assertRaises(ValueError):
                verify.select(self.root, TF)

    def test_final_options(self):
        direct = [dict(path="gphotofs-gphotofs.o", sha256="a")]

        def inspect(flags):
            text = ("[2] .debug_info PROGBITS 0 80 3f\n(DW_TAG_compile_unit)\n"
                    f"DW_AT_producer : GNU C23 16.2.1 20260926 {flags}\n")
            with patch("subprocess.run") as readelf:
                readelf.return_value.stdout = text.encode()
                readelf.return_value.stderr = b""
                _, producers = verify.gate.dwarf("object")
            verify.check_objects("gphotofs", direct, {"a": dict(producers=producers)})

        inspect("-O2 -g -O0")
        for flags in ("-O0 -g -O1", "-O0 -g -g0", "-O0 -g3", "-g"):
            with self.subTest(flags=flags), self.assertRaises(ValueError):
                inspect(flags)
        with self.assertRaisesRegex(ValueError, "direct objects"):
            verify.check_objects("tf", direct, {})


if os.getenv("W33_RUN"):
    class RealBuilds(unittest.TestCase):
        def test_captures(self):
            import producer_gate

            out = Path(os.environ["W33_RUN"]).resolve()
            report = producer_gate.run(out / "recaptured")
            self.assertTrue(report["passed"])
            for cpv, archives in ARCHIVES.items():
                with self.subTest(cpv=cpv):
                    seed = cpv.replace("/", "__")
                    root = out / "recaptured" / seed
                    evidence = json.loads((out / "evidence" / (seed + ".json")).read_bytes())
                    effective, owners = verify.metadata(root, cpv)
                    self.assertEqual(effective["A"].split(), archives.split())
                    self.assertEqual(effective, evidence["effective"])
                    name, link, excluded = verify.select(root, cpv)
                    verify.check_libraries(cpv, link["inputs"], owners)
                    self.assertEqual(excluded, evidence["excluded"])
                    case = report["cases"][f"{seed}/records/links-bfd/{name}"]
                    self.assertEqual(case["capture_sha256"], evidence["record_sha256"])
                    self.assertEqual(case["direct_objects"], evidence["direct"])
                    self.assertEqual(evidence["objects"], {x["sha256"]: report["objects"][x["sha256"]]
                                                          for x in case["direct_objects"]})
                    verify.check_objects(link["output"], case["direct_objects"], report["objects"])
                    self.assertEqual(link["output_sha256"], evidence["replay_sha256"])

        def test_compile_overrides(self):
            logs = Path(os.environ["W33_RUN"]) / "logs"
            for cpv, option, obj in ((TF, "-Wno-error=incompatible-pointer-types", "socket.o"),
                                     (PHOTO, "-include locale.h", "gphotofs-gphotofs.o")):
                log = (logs / (cpv.replace("/", "__") + ".log")).read_text()
                line, = [s for s in log.splitlines() if option in s and "-gcc " in s]
                self.assertIn(f" -o {obj} ", line)
                self.assertEqual(line.count(option), 1)


if os.getenv("W33_CONTROLS"):
    class ControlBuilds(unittest.TestCase):
        def test_diagnostics(self):
            root = Path(os.environ["W33_CONTROLS"]).resolve()
            for mode, cpv, message in (
                    ("baseline", SPLITVT, "process_char"), ("baseline", SOBEX, None),
                    ("baseline", TF, "conflicting types for"), ("baseline", PHOTO, "LC_CTYPE"),
                    ("gnu17", SPLITVT, "TIOCGETP"), ("gnu17", TF, "socket.c:2657:27: error")):
                with self.subTest(mode=mode, cpv=cpv):
                    seed = cpv.replace("/", "__")
                    status = (root / mode / "recaptured" / seed / "status").read_text().strip()
                    evidence = root / mode / "evidence" / (seed + ".json")
                    self.assertEqual(status, "1" if message else "0")
                    self.assertEqual(evidence.exists(), message is None)
                    if message:
                        self.assertIn(message, (root / mode / "logs" / (seed + ".log")).read_text())


if __name__ == "__main__":
    unittest.main()
