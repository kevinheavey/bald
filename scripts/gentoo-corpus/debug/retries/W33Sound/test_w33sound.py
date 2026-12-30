"""Offline W33Sound controls. Set W33_CACHE and W33_RUN for full evidence checks."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import stage
import verify

CACHE = os.environ.get("W33_CACHE")
RUN = os.environ.get("W33_RUN")
ALSA = "media-sound/alsamixergui-0.9.0.1.2-r5"
ARCHIVE = "alsamixergui-0.9.0rc1-2.tar.gz"


class Controls(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = root = Path(temp.name).resolve()
        self.links = root / "records/links-bfd"
        self.links.mkdir(parents=True)
        (root / "status").write_text("0")
        (root / "archives").write_text(ARCHIVE + "\n")
        (root / "archive.sha256").write_text("a" * 64)
        self.env = dict(A=ARCHIVE, CFLAGS=verify.gate.DEFAULT, CXXFLAGS=verify.gate.DEFAULT,
                        CHOST="x86_64-pc-linux-gnu", USE="amd64", LDFLAGS=verify.gate.LDFLAGS)
        (root / "effective.json").write_text(json.dumps(self.env))
        (root / "records/installed.json").write_text(json.dumps(dict(target=ALSA, packages=[], input_owners={})))
        self.job = dict(config=dict(use="amd64"), source=dict(file="distfiles/e9/" + ARCHIVE, sha256="a" * 64),
                        binaries={}, protocol_use="amd64", ldflags=verify.gate.LDFLAGS,
                        outputs={"alsamixergui": dict(operands=["Fl_AM.o"], members=[], providers={})})
        self.link = dict(output="alsamixergui", env=dict(EBUILD_PHASE="compile"),
                         cwd=f"/var/tmp/portage/{ALSA}/work/src", flavor="bfd",
                         exit=0, output_kind="dyn", depfile=True, inputs=[],
                         output_size=2345, output_sha256="1" * 64)

    def test_exact_targets_only(self):
        for names in (["media-sound/horgand"], [ALSA, ALSA], ["../alsa"]):
            proc = subprocess.run([sys.executable, "-B", stage.HERE / "stage.py", self.root,
                                   *names, "--stage", self.root / "bad"], capture_output=True)
            self.assertEqual(proc.returncode, 2)
            self.assertIn(b"distinct exact", proc.stderr)

    def test_no_offline_refetch_or_reuse_of_corrupt_inputs(self):
        path = self.root / "object"
        digest = hashlib.sha256(b"expected").hexdigest()
        with patch.object(subprocess, "run") as run:
            with self.assertRaises(FileNotFoundError):
                stage.obtain(path, "", digest, False)
            path.write_bytes(b"wrong")
            for online in (False, True):
                with self.assertRaisesRegex(ValueError, "sha256"):
                    stage.obtain(path, "", digest, online)
            path.write_bytes(b"expected")
            with self.assertRaisesRegex(ValueError, "size"):
                stage.obtain(path, "", digest, False, {"size": 1})
            run.assert_not_called()

    def test_manifest(self):
        dist = self.root / ARCHIVE
        dist.write_bytes(b"pinned")
        path = self.root / "Manifest"
        row = (f"DIST {ARCHIVE} 6 BLAKE2B {hashlib.blake2b(b'pinned').hexdigest()} "
               f"SHA512 {hashlib.sha512(b'pinned').hexdigest()}")
        path.write_text(row)
        stage.manifest(self.root, dist)
        for change in (row.replace(" 6 ", " 7 "), row.replace("BLAKE2B ", "BLAKE2B 0"),
                       row.replace("SHA512 ", "SHA512 0"), row + "\n" + row, ""):
            path.write_text(change)
            with self.assertRaises(ValueError):
                stage.manifest(self.root, dist)

    def test_release_provider_bytes_and_owner(self):
        record = dict(inputs=[dict(path="/lib/a", real="/usr/lib/a", sha256="sha")])
        owners = {"/usr/lib/a": "cat/name-1"}
        verify.providers(record, owners, {"sha": "cat/name-1"})
        for wrong in ({"new": "cat/name-1"}, {"sha": "cat/name-2"}):
            with self.assertRaisesRegex(ValueError, "provider"):
                verify.providers(record, owners, wrong)

    def test_thin_members(self):
        thin = self.root / "thin"
        thin.write_bytes(b"!<thin>\n" + b"a.o/".ljust(48) + b"20".ljust(10) + bytes([96, 10]))
        record = dict(cwd="/work", inputs=[dict(path="libwavbreaker.a", sha256="thin")])
        header = b"\x7fELF\x02\x01" + bytes(10) + b"\x01\0>\0"
        cache = {"object": (20, header)}
        found = {}
        with self.assertRaisesRegex(ValueError, "membership"):
            verify.members(record, ["different.o"], self.root, cache, found)
        with self.assertRaisesRegex(ValueError, "missing thin member"):
            verify.members(record, ["a.o"], self.root, cache, found)
        record["inputs"].append(dict(path="/work/a.o", sha256="object"))
        with self.assertRaisesRegex(ValueError, "invalid thin object"):
            verify.members(record, ["a.o"], self.root, {"object": (3, b"bad")}, found)
        with patch.object(verify.gate, "dwarf", return_value=(25, ["GNU C -O0 -g"])) as read:
            for _ in range(2):
                result = verify.members(record, ["a.o"], self.root, cache, found)
                self.assertEqual(result, [dict(path="a.o", sha256="object")])
            read.assert_called_once_with(self.root / "object")
        self.assertEqual(found["object"]["debug_info_bytes"], 25)

    def test_wrong_installed_variant(self):
        dep = dict(SLOT="0", BUILD_TIME="1", BINPKGMD5="f" * 32, USE="X amd64")
        self.job["binaries"]["x11-libs/pango-1.58.2"] = dep
        row = dict(dep, cpv="x11-libs/pango-1.58.2")
        for field in verify.FIELDS:
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, "wrong GPKG"):
                verify.dependencies([row | {field: "other"}], self.job)
        with self.assertRaisesRegex(ValueError, "duplicate"):
            verify.dependencies([row, row], self.job)
        with self.assertRaisesRegex(ValueError, "headers"):
            verify.dependencies([row], self.job)

    def test_effective_settings(self):
        for key, bad in (("A", "other"), ("USE", "amd64 test"), ("CFLAGS", "-O0 -g -pipe -O2"),
                         ("CXXFLAGS", "-O0 -g0"), ("LDFLAGS", ""), ("CHOST", "other")):
            (self.root / "effective.json").write_text(json.dumps(self.env | {key: bad}))
            with self.subTest(key=key), self.assertRaisesRegex(ValueError, key):
                verify.settings(self.root, ALSA, self.job)
        (self.root / "effective.json").write_text(json.dumps(self.env))
        (self.root / "archives").write_text((ARCHIVE + "\n") * 2)
        with patch.object(verify, "dependencies"):
            self.assertEqual(verify.settings(self.root, ALSA, self.job)[0], self.env)
        (self.root / "archive.sha256").write_text("b" * 64)
        with self.assertRaisesRegex(ValueError, "archive hash"):
            verify.settings(self.root, ALSA, self.job)
        for wrong in ("", ARCHIVE + "\n\n", ARCHIVE + "\nother.tar", ARCHIVE + " " + ARCHIVE,
                      "alsamixergui-0.9.0.1.2.tar.gz"):
            (self.root / "archives").write_text(wrong)
            with self.assertRaisesRegex(ValueError, "compile-phase A"):
                verify.settings(self.root, ALSA, self.job)
        (self.root / "status").write_text("1")
        with self.assertRaisesRegex(ValueError, "build failed"):
            verify.settings(self.root, ALSA, self.job)

    def test_dwarf_flags_in_every_unit(self):
        for flags, good in [("-O0 -g", True), ("-O2 -g -O0", True), ("-O0 -g -O2", False),
                            ("-g -O0 -O", False), ("-O0 -g -g0", False), ("-g", False), ("-O0", False)]:
            text = ("] .debug_info PROGBITS 00 00 19\n"
                    "(DW_TAG_compile_unit)\nDW_AT_producer : GNU C -g -O0\n"
                    f"(DW_TAG_compile_unit)\nDW_AT_producer : GNU C {flags}\n")
            result = subprocess.CompletedProcess([], 0, text.encode(), b"")
            with self.subTest(flags=flags), patch.object(subprocess, "run", return_value=result):
                if good:
                    self.assertEqual(verify.gate.dwarf("file.o")[0], 25)
                else:
                    with self.assertRaisesRegex(ValueError, "non-debug"):
                        verify.gate.dwarf("file.o")

    def test_literal_debug_setting(self):
        def inspect(replay, args, record, cache, objects):
            objects["sha"] = dict(producers=["GNU C -O0 -g", "GNU C -O0 -g -g1"])
            return [dict(path="Fl_AM.o")]

        (self.links / "final.json").write_text(json.dumps(self.link))
        with patch.object(verify, "dependencies"), patch.object(verify.gate, "inspect_inputs", inspect):
            with self.assertRaisesRegex(ValueError, "final -g"):
                verify.verify(self.root, ALSA, self.job)

    def test_shipped_link_required(self):
        path = self.links / "final.json"
        (self.links / "probe.json").write_text(json.dumps(self.link | dict(output="conftest")))
        with patch.object(verify, "dependencies"), patch.object(
                verify.gate, "inspect_inputs", return_value=[dict(path="Fl_AM.o")]):
            with self.assertRaisesRegex(ValueError, "missing shipped link"):
                verify.verify(self.root, ALSA, self.job)
            path.write_text(json.dumps(self.link))
            report = verify.verify(self.root, ALSA, self.job)
            self.assertEqual(report["excluded"], {"probe.json": "configure probe"})
            self.assertEqual(list(report["links"]), ["alsamixergui"])
            for change in (dict(exit=1), dict(flavor="lld"), dict(output="other"),
                           dict(env={"EBUILD_PHASE": "configure"}), dict(output_sha256="")):
                path.write_text(json.dumps(self.link | change))
                with self.subTest(change=change), self.assertRaises(ValueError):
                    verify.verify(self.root, ALSA, self.job)
            path.write_text(json.dumps(self.link))
            duplicate = self.links / "other.json"
            duplicate.write_text(json.dumps(self.link))
            with self.assertRaisesRegex(ValueError, "unexpected link"):
                verify.verify(self.root, ALSA, self.job)
            duplicate.unlink()
            self.job["outputs"]["alsamixergui"]["operands"].append("missing.o")
            with self.assertRaisesRegex(ValueError, "operands"):
                verify.verify(self.root, ALSA, self.job)


@unittest.skipUnless(CACHE, "set W33_CACHE to the private cache root")
class Release(unittest.TestCase):
    def test_reconstruct(self):
        work = Path(CACHE)
        pilot = json.loads((work / "cache/provenance.json").read_bytes())
        plan = json.loads(stage.check(work / "plan.json", stage.PLAN).read_bytes())
        self.assertEqual(stage.generate(work, pilot, False), plan)
        self.assertEqual(stage.dependency_pins(plan), (stage.HERE / "dependencies.tsv").read_text())
        jobs = plan["jobs"]
        self.assertEqual(set(jobs), set(stage.TARGETS))
        self.assertEqual(len({s["sha256"] for j in jobs.values() for s in j["binaries"].values()}), 48)
        links = {name: out for j in jobs.values() for name, out in j["outputs"].items()}
        self.assertEqual(set(links), {"alsamixergui", "gmorgan", "horgand", "aqualung", "wavcli", "wavbreaker"})
        self.assertEqual(sum(len(o["providers"]) for o in links.values()), 196)
        self.assertEqual(sum(a.endswith(".o") for o in links.values() for a in o["operands"]), 80)
        self.assertEqual(links["wavcli"]["members"], links["wavbreaker"]["members"])
        self.assertEqual(len(links["wavcli"]["members"]), 14)
        for cpv, job in jobs.items():
            binaries = job["binaries"]
            self.assertEqual("X" in binaries["x11-libs/pango-1.58.2"]["USE"].split(), stage.GTK not in binaries)
            self.assertEqual(stage.GLVND in binaries, stage.GTK in binaries)
            self.assertEqual(stage.SAMPLERATE in binaries, cpv == stage.HORGAND)
            self.assertNotIn("test", job["config"]["use"].split())
            self.assertTrue(job["outputs"])

    def test_base_snapshot(self):
        import retry_plan

        base = retry_plan.installed(stage.check(Path(CACHE, "cache/base.tar"), retry_plan.DIGESTS["base.tar"]))
        self.assertEqual(len(base), 304)
        snapshot = {cpv: dict(USE=u, SLOT=s, BINPKGMD5=m, BUILD_TIME=t) for cpv, u, s, m, t in base}
        self.assertEqual(hashlib.sha256(json.dumps(snapshot, sort_keys=True).encode()).hexdigest(),
                         verify.BASE_VDB)

    @unittest.skipUnless(RUN, "set W33_RUN for the completed batch")
    def test_local_evidence(self):
        jobs = json.loads(stage.check(Path(CACHE, "plan.json"), stage.PLAN).read_bytes())["jobs"]
        guests = [json.loads(line) for line in Path(RUN, "isolation.jsonl").read_text().splitlines()]
        self.assertCountEqual([g["job"] for g in guests], [*jobs, "verifier"])
        for guest in guests:
            self.assertEqual((guest["network"], guest["mounts"], guest["privileged"]), ("none", 0, False))
            self.assertIn("no-new-privileges", guest["security"])
            self.assertLessEqual(set(guest["environment"]), {"PATH"})
        for cpv, job in jobs.items():
            with self.subTest(cpv=cpv):
                seed = cpv.replace("/", "__")
                capture = Path(RUN, "recaptured", seed).resolve(strict=True)
                report = verify.verify(capture, cpv, job)
                expected = {p for link in job["outputs"].values()
                            for p in link["operands"] + link["members"] if p.endswith(".o")}
                self.assertEqual(len(report["objects"]), len(expected))
                observed = json.loads(Path(RUN, "reports", seed + ".json").read_bytes())
                for link in observed["links"].values():
                    self.assertEqual(link.pop("replay_sha256"), link["sha256"])
                self.assertEqual(report, observed)


if __name__ == "__main__":
    unittest.main()
