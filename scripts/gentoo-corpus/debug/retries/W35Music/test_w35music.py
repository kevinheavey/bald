"""Offline regression tests. Set W35MUSIC_RUN for checks on all five real captures."""
import hashlib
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
from unittest.mock import patch

import base
import run
import stage

sys.path.insert(0, str(stage.DEBUG.parent))
import verify

# Target A, binary installs, final BFD links, direct debug units.
EXPECTED = {
    stage.GRIP: ("grip-4.2.4.tar.gz", 35, 1, 17),
    stage.LXMUSIC: ("lxmusic-0.4.7.tar.xz", 38, 1, 4),
    stage.QSAMPLER: ("qsampler-1.0.0.tar.gz", 49, 1, 22),
    stage.RIPPERX: ("ripperx-3.0.2.tar.gz", 33, 17, 34),
    stage.SEQ24: ("seq24-0.9.3.tar.bz2", 39, 1, 29),
}


class MusicTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name).resolve()

    def test_offline_cache_rechecks_contents(self):
        obj = dict(sha256=hashlib.sha256(b"ok").hexdigest(), size=2)
        path = self.root / obj["sha256"]
        with patch.object(stage, "download", side_effect=AssertionError("online")):
            with self.assertRaises(FileNotFoundError):
                stage.packed(self.root, obj, False)
            path.write_bytes(b"ok")
            self.assertEqual(stage.packed(self.root, obj, False), path)
            path.write_bytes(b"no")
            with self.assertRaisesRegex(ValueError, "sha256 mismatch"):
                stage.packed(self.root, obj, False)

    def test_donor_must_match_receiving_use(self):
        snapshot = {stage.GTK3: dict(USE="amd64 X", BINPKGMD5="release")}
        item = dict(cpv=stage.GTK3, use="X amd64", sha256="object")
        self.assertEqual(stage.provider(snapshot, item)["BINPKGMD5"], "release")
        with self.assertRaisesRegex(ValueError, "wrong variant"):
            stage.provider(snapshot, dict(item, use="amd64 wayland"))

    def test_refuse_substitutions_even_with_equal_use(self):
        builds = {stage.GRIP: dict(tree_commit=stage.release.TREE, deps_exit=0,
                                   build_ok=True, dependencies="[]")}
        runtime = dict(base_sha256=stage.release.DIGESTS["base.tar"],
                       dependencies=[dict(cpv="dev-libs/glib-2.88.4-r1")],
                       equal_use_substitutions=["dev-libs/glib-2.88.4-r1"])
        with self.assertRaisesRegex(ValueError, "substitution"):
            stage.plan(stage.GRIP, builds, {stage.GRIP: runtime})

    def test_base_filter(self):
        src, dest = self.root / "base.tar", io.BytesIO()
        with tarfile.open(src, "w") as tar:
            for name in ("./etc/shadow", "etc/portage/gnupg/private-keys-v1.d/key",
                         "root/.config/example", "var/cache/file", "usr/bin/tool",
                         "var/db/repos/gentoo", "omitted"):
                tar.addfile(tarfile.TarInfo(name))
        base.stream(src, dest)
        dest.seek(0)
        with tarfile.open(fileobj=dest) as tar:
            self.assertEqual(tar.getnames(), ["usr/bin/tool"])

    def test_guest_refuses_network_mounts_and_inherited_environment(self):
        for inspect in (b"bridge 0 0", b"none 1 0", b"none 0 1"):
            with self.subTest(inspect=inspect), patch.object(run, "docker") as docker:
                docker.return_value.stdout = inspect
                with self.assertRaisesRegex(ValueError, "network none"):
                    with run.guest("image"):
                        self.fail("unsafe guest started")
                self.assertEqual([c.args[0] for c in docker.call_args_list], ["create", "inspect", "rm"])

    def test_private_docker_client(self):
        with patch.object(subprocess, "run") as invoke:
            run.docker("version")
        args, kwargs = invoke.call_args
        self.assertIn("--host=unix:///var/run/docker.sock", args[0])
        self.assertEqual(set(kwargs["env"]), {"PATH", "HOME", "DOCKER_CONFIG"})
        self.assertEqual(kwargs["env"]["HOME"], kwargs["env"]["DOCKER_CONFIG"])

    def test_archive_flags_and_installed_identity(self):
        root = self.root
        (root / "records").mkdir()
        (root / "status").write_text("0")
        (root / "archives").write_text("source.tar")
        pin = dict(cpv=stage.GTK3, SLOT="3", USE="X", BUILD_TIME="42", BINPKGMD5="pinned")
        plan = dict(cpv=stage.LXMUSIC, use="amd64", recipe={"archives": [{"file": "source.tar"}]},
                    binaries={stage.GTK3: pin}, rebuild={})
        effective = dict(CFLAGS=verify.gate.DEFAULT, CXXFLAGS=verify.gate.DEFAULT, LDFLAGS=verify.gate.LDFLAGS,
                         A="source.tar", USE="amd64", CHOST="x86_64-pc-linux-gnu")

        def check(package, **changes):
            (root / "effective.json").write_text(json.dumps(dict(effective, **changes)))
            (root / "records/installed.json").write_text(json.dumps(dict(target=plan["cpv"], packages=[package])))
            verify.metadata(plan, root, {})

        check(pin)
        for change in (dict(A="other.tar"), dict(CXXFLAGS="-O0 -g -pipe -O2"), dict(USE="amd64 debug")):
            with self.subTest(change=change), self.assertRaises(ValueError):
                check(pin, **change)
        for field in ("SLOT", "USE", "BUILD_TIME", "BINPKGMD5"):
            with self.subTest(field=field), self.assertRaises(ValueError):
                check({**pin, field: "other"})

    def test_no_missing_duplicate_or_failed_final(self):
        links = self.root / "records/links-bfd"
        links.mkdir(parents=True)
        plan = {"cpv": stage.GRIP, "outputs": ["grip"]}
        rec = dict(cwd=f"/var/tmp/portage/{stage.GRIP}/work", flavor="bfd", exit=0, output="grip",
                   output_kind="dyn", output_sha256="a" * 64, output_size=1, depfile=True,
                   env=dict(EBUILD_PHASE="compile"))
        (links / "probe.json").write_text(json.dumps(dict(rec, output="conftest", exit=1)))
        with self.assertRaisesRegex(ValueError, "missing output"):
            verify.select(plan, self.root)
        (links / "one.json").write_text(json.dumps(rec))
        found, excluded = verify.select(plan, self.root)
        self.assertEqual(list(found), ["grip"])
        self.assertEqual(len(excluded), 1)
        (links / "two.json").write_text(json.dumps(rec))
        with self.assertRaisesRegex(ValueError, "duplicate output"):
            verify.select(plan, self.root)
        (links / "two.json").write_text(json.dumps(dict(rec, exit=1)))
        with self.assertRaisesRegex(ValueError, "failed link"):
            verify.select(plan, self.root)

    def test_compare_requires_bytes_and_record(self):
        output, reference = self.root / "new", self.root / "old"
        output.write_bytes(b"AB")
        reference.write_bytes(b"AB")
        digest = hashlib.sha256(b"AB").hexdigest()
        record = dict(output_size=2, output_sha256=digest)
        self.assertEqual(verify.identical(output, reference, record), digest)
        with self.assertRaisesRegex(ValueError, "differs"):
            verify.identical(output, reference, dict(record, output_sha256="0" * 64))
        reference.write_bytes(b"BA")
        with self.assertRaisesRegex(ValueError, "differs"):
            verify.identical(output, reference, record)


@unittest.skipUnless(os.environ.get("W35MUSIC_RUN"), "set W35MUSIC_RUN to a complete run")
class LiveTests(unittest.TestCase):
    @unittest.skipUnless(os.environ.get("W35MUSIC_CACHE"), "set W35MUSIC_CACHE for a negative Docker replay")
    def test_changed_linker_argument_fails_real_replay(self):
        out = Path(os.environ["W35MUSIC_RUN"]).resolve()
        name = stage.GRIP.replace("/", "__")
        plan = json.loads((out / "seeds" / name / "plan.json").read_bytes())
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            raw = root / "changed" / name
            shutil.copytree(out / "recaptured" / name, raw, symlinks=True)
            found, _ = verify.select(plan, raw)
            file, record = found["grip"]
            args = record["args"]
            args[args.index("--build-id")] = "--build-id=none"
            file.write_text(json.dumps(record))
            result = subprocess.run([sys.executable, "-B", stage.HERE / "run.py",
                                     os.environ["W35MUSIC_CACHE"], root / "out", stage.GRIP,
                                     "--replay-from", raw.parent], capture_output=True, text=True)
            self.assertEqual(result.returncode, 1, result.stderr)
            self.assertIn("ValueError: replayed output differs", result.stderr)
            self.assertFalse((root / "out" / (name + ".json")).exists())

    def test_real_captures(self):
        import producer_gate

        out = Path(os.environ["W35MUSIC_RUN"]).resolve()
        for cpv, (archive, count, links, units) in EXPECTED.items():
            with self.subTest(cpv=cpv):
                name = cpv.replace("/", "__")
                raw = out / "recaptured" / name
                seed = out / "seeds" / name
                plan = json.loads((seed / "plan.json").read_bytes())
                report = json.loads((out / (name + ".json")).read_bytes())
                log = (out / (name + ".log")).read_text(errors="replace")
                self.assertEqual(report["cpv"], cpv)
                self.assertEqual(report["effective"]["A"], archive)
                for recipe in [plan["recipe"], *(v["recipe"] for v in plan["rebuild"].values())]:
                    for dist in recipe["archives"]:
                        path = seed / "distfiles" / dist["file"]
                        self.assertEqual(verify.replay.sha256(path), dist["sha256"])
                self.assertEqual(report["binaries"], count)
                self.assertEqual(report["rebuilt"], [stage.REBUILD[cpv]] if cpv in stage.REBUILD else [])
                self.assertEqual(len(report["links"]), links)
                self.assertEqual(sum(item["units"] for item in report["links"]), units)
                found, excluded = verify.select(plan, raw)
                self.assertEqual(report["excluded"], excluded)
                self.assertEqual({item["output"] for item in report["links"]}, set(found))
                independent = producer_gate.run(raw)
                self.assertTrue(independent["passed"])
                self.assertEqual(report["objects"], independent["objects"])
                macro_debug = [obj["path"] for item in report["links"] for obj in item["direct_objects"]
                               for p in independent["objects"][obj["sha256"]]["producers"] if "-g3" in p.split()]
                self.assertEqual(macro_debug, ["src/midibus_portmidi.o"] if cpv == stage.SEQ24 else [])
                for item in report["links"]:
                    file, rec = found[item["output"]]
                    self.assertEqual(item["capture_sha256"], verify.replay.sha256(file))
                    self.assertEqual(item["case_id"], verify.gate.case_id(rec))
                    self.assertEqual(item["status"], "identical")
                    self.assertEqual(item["exit"], 0)
                    self.assertEqual(item["output_sha256"], rec["output_sha256"])
                    self.assertEqual(item["output_sha256"], verify.replay.sha256(raw / "final" / item["output"]))
                for tool in ("glib-mkenums", "glib-genmarshal"):
                    self.assertIn("/usr/bin/" + tool, log)
                self.assertIn("itstool absent", log)
                if cpv != stage.QSAMPLER:
                    before = log[:log.index(">>> Installing (1 of 1) x11-libs/gtk+-")]
                    cairo = "1.18.6" if cpv == stage.SEQ24 else "1.18.4-r1"
                    completed = [s for s in before.splitlines() if s.startswith(">>> Completed ")]
                    for dep in ("x11-libs/pango-1.58.2", "x11-libs/cairo-" + cairo,
                                "x11-misc/shared-mime-info-2.5.1"):
                        self.assertTrue(any(dep + "::gentoo" in s for s in completed), dep)
                    self.assertIn("/usr/bin/intltool-update", before)


if __name__ == "__main__":
    unittest.main()
