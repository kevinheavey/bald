"""Offline controls. Set W33_RELEASE and W33_RUN to also audit local evidence."""

import json
import os
from pathlib import Path
import re
import shlex
import shutil
import tempfile
import unittest
from unittest.mock import patch

import w33_glib as retry
import verify
import retry_plan

GEE = "dev-libs/libgee-0.20.8"
GLIB = "dev-libs/glib-2.88.4-r1"
RELEASE = os.environ.get("W33_RELEASE")
RUN = os.environ.get("W33_RUN")


class Controls(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name).resolve()
        (self.root / "records/links-bfd").mkdir(parents=True)
        (self.root / "status").write_text("0\n")
        job = retry.JOBS[GEE]
        self.name = Path(job["archive"]["file"]).name
        (self.root / "archives").write_text(self.name + "\n")
        (self.root / "target.sha256").write_text(job["archive"]["sha256"] + "  " + self.name + "\n")
        self.env = dict(A=self.name, USE=job["use"], CHOST="x86_64-pc-linux-gnu",
                        CFLAGS="-O0 -g -pipe -g3 -Wno-incompatible-pointer-types",
                        CXXFLAGS="-O0 -g -pipe", LDFLAGS=verify.gate.LDFLAGS)
        self.packages = []
        for name in job["binaries"]:
            pin = retry.LOCK["binaries"][name]
            self.packages.append(dict(cpv=name, USE=pin["use"], SLOT=pin["slot"],
                                      BINPKGMD5=pin["md5"]))
        for name in job["tools"]:
            self.packages.append(dict(cpv=name, USE=retry.LOCK["tools"][name]["use"]))
        self.write()

    def write(self):
        (self.root / "effective.json").write_text(json.dumps(self.env))
        (self.root / "records/installed.json").write_text(
            json.dumps(dict(target=GEE, packages=self.packages,
                            input_owners={"/usr/lib64/libglib-2.0.so": GLIB})))

    def test_selection(self):
        for targets in ([], [GEE, GEE], ["dev-libs/libgee"], [GEE + "-r1"]):
            with self.subTest(targets=targets), self.assertRaisesRegex(ValueError, "distinct"):
                retry.prepare(self.root, targets, None)

    def test_offline_cache_fails_closed(self):
        src = retry.JOBS[GEE]["archive"]
        with patch.object(retry.pilot, "download", side_effect=AssertionError("network")):
            with self.assertRaises(FileNotFoundError):
                retry.distfile(self.root, src, False)
            (self.root / self.name).write_bytes(b"bad")
            with self.assertRaisesRegex(ValueError, "sha256"):
                retry.distfile(self.root, src, False)
            with self.assertRaisesRegex(ValueError, "sha256"):
                retry.pilot.unpack(self.root / self.name, retry.LOCK["binaries"][GLIB], False)

    def test_compile_archive(self):
        evidence = self.root / "archives"
        evidence.write_text((self.name + "\n") * 2)
        self.assertEqual(verify.settings(self.root, GEE), self.env)
        for raw in ("", self.name + "\nother.tar\n", self.name + " extra.tar", "../" + self.name):
            evidence.write_text(raw)
            with self.subTest(raw=raw), self.assertRaisesRegex(ValueError, "compile A"):
                verify.settings(self.root, GEE)
        evidence.write_text(self.name)
        self.env["A"] = "other.tar"
        self.write()
        with self.assertRaisesRegex(ValueError, "compile A"):
            verify.settings(self.root, GEE)

    def test_flags_and_use(self):
        for key, value in (("CFLAGS", "-O0 -g -pipe"), ("CFLAGS", self.env["CFLAGS"] + " -O2"),
                           ("CXXFLAGS", "-O0 -g -pipe -g0"), ("LDFLAGS", "-s"), ("USE", "")):
            with self.subTest(key=key), patch.dict(self.env, {key: value}):
                self.write()
                with self.assertRaisesRegex(ValueError, key):
                    verify.settings(self.root, GEE)

    def test_dependency_identity(self):
        self.packages[0]["BINPKGMD5"] = "0" * 32
        self.write()
        with self.assertRaisesRegex(ValueError, "wrong binary"):
            verify.settings(self.root, GEE)
        self.packages[0]["BINPKGMD5"] = retry.LOCK["binaries"][GLIB]["md5"]
        self.packages.pop()
        self.write()
        with self.assertRaisesRegex(ValueError, "missing or wrong USE"):
            verify.settings(self.root, GEE)

    def test_archive_identity(self):
        (self.root / "target.sha256").write_text("0" * 64 + "  " + self.name)
        with self.assertRaisesRegex(ValueError, "wrong target archive hash"):
            verify.settings(self.root, GEE)

    def test_empty_or_failed_build(self):
        with self.assertRaisesRegex(ValueError, "missing outputs"):
            verify.verify(self.root, GEE)
        (self.root / "status").write_text("1")
        with self.assertRaisesRegex(ValueError, "build failed"):
            verify.verify(self.root, GEE)

    def test_failed_or_wrong_link(self):
        path = self.root / "records/links-bfd/link.json"
        record = dict(cwd=f"/var/tmp/portage/{GEE}/work", output=".libs/tests", flavor="bfd",
                      env={"EBUILD_PHASE": "compile"}, exit=1)
        path.write_text(json.dumps(record))
        with self.assertRaisesRegex(ValueError, "failed link"):
            verify.verify(self.root, GEE)
        record.update(exit=0, output_kind="dyn", depfile=True, output_sha256="0" * 64,
                      output_size=42, inputs=[dict(path="libglib-2.0.so", sha256="0" * 64)])
        path.write_text(json.dumps(record))
        with self.assertRaisesRegex(ValueError, "wrong GLib input"):
            verify.verify(self.root, GEE)

    def test_last_optimization_and_debug(self):
        for flags in ("-g -O0 -O", "-O0 -g -O2", "-O0 -g -g0", "-g", "-O0"):
            text = ("[ 8] .debug_info PROGBITS 0000 0040 0030\n"
                    f"(DW_TAG_compile_unit)\nDW_AT_producer : GNU C23 {flags}")
            with self.subTest(flags=flags), patch.object(verify.gate.subprocess, "run") as run:
                run.return_value.stdout, run.return_value.stderr = text.encode(), b""
                with self.assertRaisesRegex(ValueError, "non-debug"):
                    verify.gate.dwarf("fixture.o")


@unittest.skipUnless(RELEASE, "set W33_RELEASE to a verified release and input cache")
class Release(unittest.TestCase):
    def compare_capture(self, cpv, output, paths, inputs):
        seed = cpv.replace("/", "__")
        records = Path(RUN) / "recaptured" / seed / "records"
        evidence = json.loads((Path(RUN) / "reports" / seed / "evidence.json").read_bytes())
        link = evidence["links"][output]
        self.assertCountEqual(paths, [obj["path"] for obj in link["direct"]])
        owners = json.loads((records / "installed.json").read_bytes())["input_owners"]
        captured = json.loads((records / "links-bfd" / link["record"]).read_bytes())
        # GNU ld can add transitive inputs beyond the release's LLD dependencies.
        expected = {(i["owner"], i["sha256"]) for i in inputs
                    if i["owner"] in retry.JOBS[cpv]["binaries"]}
        actual = {(owners.get(i["path"]), i["sha256"]) for i in captured["inputs"]}
        self.assertTrue(expected)
        self.assertFalse(expected - actual)

    def test_inputs(self):
        import duckdb

        cache = Path(RELEASE)
        # The existing planner checks every index SHA-256 and subtracts the VDB
        # of the base before matching USE, slot, BINPKGMD5 and build time.
        report = retry_plan.plan(cache, set(retry.JOBS))
        self.assertEqual(report["excluded"], {})
        self.assertEqual(report["installed"], 304)
        targets = {t["cpv"]: (t, {report["dependencies"][i]["cpv"]: report["dependencies"][i]
                                  for i in cohort["dependencies"]})
                   for cohort in report["cohorts"] for t in cohort["targets"]}
        self.assertEqual(targets.keys(), retry.JOBS.keys())
        with duckdb.connect(config={"threads": 2}) as db:
            for table in ("configurations", "sources", "invocations"):
                db.read_parquet(str(cache / (table + ".parquet"))).create_view(table)
            for src in retry.LOCK["tools"].values():
                if src["file"].startswith("distfiles/"):
                    rows = db.execute("SELECT DISTINCT sha256, size FROM sources WHERE file=?",
                                      [src["file"]])
                    self.assertEqual(rows.fetchall(), [(src["sha256"], src["size"])])
            for cpv, job in retry.JOBS.items():
                target, deps = targets[cpv]
                self.assertEqual(target["use"], job["use"])
                configs = db.execute('SELECT ebuild_sha256, files FROM configurations '
                                     'WHERE cpv=? AND "use"=?', [cpv, job["use"]]).fetchall()
                src = job["archive"]
                self.assertEqual(configs, [(job["ebuild_sha256"], [src["file"]])])
                rows = db.execute("SELECT file, sha256, size FROM sources WHERE cpv=?", [cpv])
                self.assertEqual(rows.fetchall(), [(src["file"], src["sha256"], src["size"])])
                rows = db.execute("SELECT output, role, inputs FROM invocations WHERE cpv=? "
                                  "AND origin='full-build' AND exit=0 AND role IN ('shipped','test')",
                                  [cpv]).fetchall()
                outputs = {}
                for name, role, inputs in rows:
                    paths = [i["path"] for i in inputs if i["path"].endswith(".o")
                             and not i["path"].startswith("/")]
                    self.assertNotIn(name, outputs)
                    outputs[name] = dict(role=role, objects=len(paths))
                    glib = [(i["owner"], i["sha256"]) for i in inputs
                            if Path(i["path"]).name == "libglib-2.0.so"]
                    self.assertEqual(glib, [(GLIB, retry.LOCK["binaries"][GLIB]["library_sha256"])])
                    if RUN:
                        self.compare_capture(cpv, name, paths, inputs)
                self.assertEqual(outputs, job["outputs"])
                if RUN:
                    root = Path(RUN) / "recaptured" / cpv.replace("/", "__")
                    metadata = json.loads((root / "records/installed.json").read_bytes())
                    installed = {p["cpv"]: p for p in metadata["packages"]}
                    for name in job["binaries"] + job["tools"] + job.get("accounts", []):
                        row, dep = installed[name], deps[name]
                        self.assertEqual(row["SLOT"], dep["slot"])
                        self.assertEqual(retry_plan.flags(row["USE"]), dep["use"])
                        if name in job["binaries"]:
                            self.assertEqual(row["BUILD_TIME"], dep["build_time"])
                for name in job.get("accounts", ()):
                    self.assertIn(name, deps)
                for name in job["tools"]:
                    self.assertEqual(retry.LOCK["tools"][name]["use"], deps[name]["use"])
                for name in job["binaries"]:
                    p = retry.LOCK["binaries"][name]
                    self.assertEqual(p["use"], deps[name]["use"])
                    self.assertEqual(p["slot"], deps[name]["slot"])
                    self.assertEqual(p["md5"], deps[name]["binpkgmd5"])
                    self.assertIn(("dependency", p["sha256"]), deps[name]["binaries"])
                    obj = report["objects"][p["sha256"]]
                    self.assertEqual(obj, {k: p[k] for k in obj})

    def test_offline_stage(self):
        with tempfile.TemporaryDirectory() as tmp, patch.object(
                retry.pilot, "download", side_effect=AssertionError("network")):
            out = Path(tmp) / "out"
            retry.prepare(Path(RELEASE), list(retry.JOBS), out)
            for cpv, job in retry.JOBS.items():
                seed = out / cpv.replace("/", "__")
                self.assertEqual((seed / "packages").read_text(), cpv + "\n")
                self.assertEqual((seed / "binaries").read_text().splitlines(), job["binaries"])
                self.assertEqual((seed / "tools").read_text().splitlines(), job["tools"])
                for name in job["binaries"]:
                    retry.pilot.check(seed / "binpkgs" / (name + ".gpkg.tar"),
                                      retry.LOCK["binaries"][name]["sha256"])
                for name in [cpv, *job["tools"]]:
                    src = job["archive"] if name == cpv else retry.LOCK["tools"][name]
                    path = seed / "distfiles" / Path(src["file"]).name
                    retry.pilot.check(path, src["sha256"])
                    manifest = out / "tree" / retry.cp(name) / "Manifest"
                    lines = [s.split() for s in manifest.read_text().splitlines()
                             if s.startswith("DIST " + path.name + " ")]
                    line, = lines
                    self.assertEqual(int(line[2]), src["size"])
                    for key in ("BLAKE2B", "SHA512"):
                        retry.pilot.check(path, line[line.index(key) + 1], key.lower())


@unittest.skipUnless(RUN, "set W33_RUN to a completed run")
class RealCaptures(unittest.TestCase):
    def test_corrupt_object(self):
        cpv = "dev-util/gtk-update-icon-cache-3.24.42"
        seed = cpv.replace("/", "__")
        report = json.loads((Path(RUN) / "reports" / seed / "evidence.json").read_bytes())
        digest, = report["objects"]
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve() / "copy"
            shutil.copytree(Path(RUN) / "recaptured" / seed, root)
            blob = root / "store" / digest[:2] / (digest + ".zst")
            other = next(p for p in (root / "store").glob("*/*.zst") if p != blob)
            shutil.copyfile(other, blob)
            with self.assertRaisesRegex(ValueError, "corrupt store object"):
                verify.verify(root, cpv)

    def check_commands(self, log, result):
        # Ninja, libtool and plain make print the target compiler in different forms.
        gcc = re.compile(r"^(?:libtool:\s+compile:\s+|\[\s*\d+/\d+\]\s+)?x86_64-pc-linux-gnu-gcc ")
        expected = [i["path"] for link in result["links"].values() for i in link["direct"]]
        flags = result["effective"]["CFLAGS"].split()
        seen = []
        for line in log.read_text().splitlines():
            if not gcc.match(line):
                continue
            args = shlex.split(line)
            if "-c" not in args or "-o" not in args:
                continue
            obj = args[args.index("-o") + 1]
            if obj in expected:
                actual = [a for a in args if a in flags or a.startswith("-O")
                          or re.fullmatch(r"-g(?:gdb)?[0-3]?", a)]
                self.assertEqual(actual, flags, obj)
                seen.append(obj)
        self.assertCountEqual(seen, expected)

    def test_recheck(self):
        run = Path(RUN).resolve()
        self.assertEqual((run / "replay-isolation").read_text().strip(), "none 0")
        relinked = json.loads((run / "relinked.json").read_bytes())
        self.assertEqual(relinked.keys(), retry.JOBS.keys())
        base = retry_plan.installed(Path(RELEASE) / "base.tar") if RELEASE else None
        for cpv, job in retry.JOBS.items():
            name = cpv.replace("/", "__")
            dest = run / "reports" / name
            corpus = run / "recaptured" / name
            with self.subTest(cpv=cpv):
                self.assertEqual((dest / "isolation").read_text().strip(), "none 0")
                result = verify.verify(corpus, cpv)
                self.check_commands(dest / "build.log", result)
                self.assertEqual(result, json.loads((dest / "evidence.json").read_bytes()))
                self.assertEqual(relinked[cpv], {k: v["sha256"] for k, v in result["links"].items()})
                if base is not None:
                    extra = set(job["binaries"] + job["tools"] + job.get("accounts", []))
                    installed = json.loads((corpus / "records/installed.json").read_bytes())
                    records = {retry_plan.identity(p["cpv"], p) for p in installed["packages"]
                               if p["cpv"] not in extra}
                    self.assertEqual(records, base)


if __name__ == "__main__":
    unittest.main()
