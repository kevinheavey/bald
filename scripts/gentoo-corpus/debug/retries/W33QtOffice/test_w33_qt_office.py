"""Offline QtOffice controls. Set QT_OFFICE_RUN to recheck all five real jobs."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import stage
import verify


class Inputs(unittest.TestCase):
    def test_reject_unknown_versions_and_duplicates(self):
        with TemporaryDirectory() as tmp:
            dest = Path(tmp) / "plan"
            for names in ([stage.PDF + "-r1"], [stage.QPS, stage.QPS]):
                proc = subprocess.run([sys.executable, "-B", stage.__file__, tmp, *names,
                                       "--stage", dest], capture_output=True, text=True)
                self.assertEqual(proc.returncode, 2)
                self.assertIn("distinct exact QtOffice CPVs", proc.stderr)
                self.assertFalse(dest.exists())

    def test_offline_cache_miss_and_changed_bytes(self):
        with TemporaryDirectory() as tmp, patch("subprocess.run") as command:
            root = Path(tmp)
            with self.assertRaises(FileNotFoundError):
                stage.prepare(root, root, [stage.QDIR], False)
            (root / "SHA256SUMS").write_bytes(b"changed")
            with self.assertRaisesRegex(ValueError, "sha256 mismatch"):
                stage.prepare(root, root, [stage.QDIR], False)
            command.assert_not_called()

    def test_pdf_provider_sources(self):
        qt = "dev-qt/qtbase-6.11.3-r2"
        svg = "dev-qt/qtsvg-6.11.3"
        tools = "dev-qt/qttools-6.11.3"

        def snapshot(cpv, *names):
            deps = [[n, dict(USE="X", BINPKGMD5="a" * 32)] for n in names]
            return dict(cpv=cpv, tree_commit=stage.TREE, deps_exit=0,
                        build_ok=cpv != stage.PDF, dependencies=json.dumps(deps))

        def runtime(*names):
            return dict(base_sha256=stage.DIGESTS["base.tar"], equal_use_substitutions=[],
                        dependencies=[dict(cpv=n, use="X", sha256="b" * 64) for n in names])

        target = snapshot(stage.PDF, qt, svg, tools)
        gl = snapshot(stage.KONTRAST, *stage.GL_DEPS)
        rows = {stage.DIFFPDF: runtime(qt), stage.VYM: runtime(svg),
                stage.TEXWORKS: runtime(tools), stage.KONTRAST: runtime(*stage.GL_DEPS)}
        plan = stage.providers(target, rows, gl)
        self.assertEqual({n: d["source"] for n, d in plan.items()},
                         {qt: stage.DIFFPDF, svg: stage.VYM, tools: stage.TEXWORKS,
                          **dict.fromkeys(stage.GL_DEPS, stage.KONTRAST)})
        for change in (dict(base_sha256="bad"), dict(equal_use_substitutions=[svg]),
                       dict(dependencies=[]), dict(dependencies=[dict(cpv=svg, use="opengl")])):
            with self.subTest(change=change), self.assertRaises(ValueError):
                stage.providers(target, {**rows, stage.VYM: {**rows[stage.VYM], **change}}, gl)


class Evidence(unittest.TestCase):
    def test_configuration(self):
        cpv = stage.QDIR
        archive = "qdirstat-2.0.tar.gz"
        qt = "dev-qt/qtbase-6.11.3-r2"
        meta = dict(USE="gui widgets", SLOT="6/6.11.3", BUILD_TIME="1", BINPKGMD5="a" * 32)
        recipe = dict(cpv=cpv, archives=[dict(file=archive, sha256="a" * 64)])
        plan = dict(recipe=recipe, use="amd64", providers={qt: meta})
        effective = dict(A=archive, USE="amd64", CHOST="x86_64-pc-linux-gnu",
                         CFLAGS="-O0 -g -pipe", CXXFLAGS="-O0 -g -pipe", LDFLAGS=verify.gate.LDFLAGS)
        with TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            (root / "records").mkdir()
            installed = dict(target=cpv, target_distfiles=[archive], input_owners={},
                             packages=[dict(meta, cpv=qt)])
            (root / "records/installed.json").write_text(json.dumps(installed))
            (root / "status").write_text("0")
            (root / "archives").write_text(archive)
            (root / "archives.sha256").write_text("a" * 64 + "  " + archive + "\n")
            env = root / "effective.json"
            env.write_text(json.dumps(effective))
            self.assertEqual(verify.metadata(plan, root), (effective, {}))
            for change in (dict(CHOST="arm-linux"), dict(A="other.tar"), dict(USE="amd64 dbus"),
                           dict(CFLAGS="-O0 -g -pipe -g0"), dict(CXXFLAGS="-O0 -g -pipe -O2")):
                with self.subTest(change=change), self.assertRaises(ValueError):
                    env.write_text(json.dumps({**effective, **change}))
                    verify.metadata(plan, root)
            env.write_text(json.dumps(effective))
            with self.assertRaisesRegex(ValueError, "wrong provider"):
                verify.metadata(dict(plan, providers={qt: dict(meta, BINPKGMD5="b" * 32)}), root)
            with self.assertRaisesRegex(ValueError, "archive SHA-256"):
                bad = dict(recipe, archives=[dict(file=archive, sha256="b" * 64)])
                verify.metadata(dict(plan, recipe=bad), root)
            with self.assertRaisesRegex(ValueError, "Portage archive"):
                path = root / "records/installed.json"
                path.write_text(json.dumps(dict(installed, target_distfiles=[])))
                verify.metadata(plan, root)
            path.write_text(json.dumps(installed))
            with self.assertRaisesRegex(ValueError, "compile A"):
                (root / "archives").write_text(archive + " extra.tar")
                verify.metadata(plan, root)
            with self.assertRaisesRegex(ValueError, "build failed"):
                (root / "status").write_text("1")
                verify.metadata(plan, root)

    def select(self, cpv, *outputs):
        with TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            links = root / "records/links-bfd"
            links.mkdir(parents=True)
            for i, name in enumerate(outputs):
                record = dict(cwd=f"/var/tmp/portage/{cpv}/work", output=name, exit=0,
                              flavor="bfd", env={"EBUILD_PHASE": "compile"}, depfile=True,
                              output_kind="dyn", output_size=1, output_sha256="b" * 64)
                (links / f"{i}.json").write_text(json.dumps(record))
            return verify.select(root, cpv)

    def test_final_links(self):
        with self.assertRaisesRegex(ValueError, "missing final links.*libqpdfview_pdf"):
            self.select(stage.PDF, "qpdfview", "libqpdfview_image.so", "cmTC_ab12")
        helper = "resources/symbols/generate"
        links, excluded = self.select(stage.FOCUS, helper, "focuswriter", "cmTC_ab12")
        self.assertEqual(list(links), ["focuswriter"])
        self.assertEqual({x["output"] for x in excluded.values()}, {helper, "cmTC_ab12"})
        for cpv, other in ((stage.QPS, helper), (stage.FOCUS, "path/generate"),
                           (stage.QDIR, "qdirstat")):
            with self.subTest(cpv=cpv), self.assertRaisesRegex(ValueError, "unexpected or duplicate"):
                self.select(cpv, *stage.TARGETS[cpv], other)

    def test_last_producer_flags(self):
        verify.check_producer("GNU C++17 -O2 -g -O0")
        for flags in ("-g -O0 -O", "-O0 -g -Og", "-O0 -g -g0", "-O0 -g -g1",
                      "-O0", "-g", "-O0 -ggdb"):
            with self.subTest(flags=flags), self.assertRaises(ValueError):
                verify.check_producer("GNU C++17 " + flags)

    def test_macro_debug_only_for_vym_empty_unit(self):
        version = dict(path="CMakeFiles/vym.dir/src/version.cpp.o", sha256="a" * 64)
        normal = dict(path="main.cpp.o", sha256="b" * 64)
        gcc = "GNU C++17 16.2.1 20260926"
        flags = [gcc + " -g -g3 -g -O0", gcc + " -g -O0"]
        inputs = [version, normal]
        objects = {i["sha256"]: dict(producers=[p]) for i, p in zip(inputs, flags)}
        self.assertEqual(verify.direct_producers(stage.VYM, inputs, objects), flags)
        with self.assertRaisesRegex(ValueError, "unexpected compiler"):
            wrong = {normal["sha256"]: dict(producers=["GNU C++17 14.2.1 -g -O0"])}
            verify.direct_producers(stage.QPS, [normal], wrong)
        for cpv, items in ((stage.VYM, [normal]), (stage.FOCUS, inputs),
                           (stage.VYM, [dict(version, path="other.o")])):
            with self.subTest(cpv=cpv, items=items), self.assertRaisesRegex(ValueError, "unexpected -g3"):
                verify.direct_producers(cpv, items, objects)

    @unittest.skipUnless(os.getenv("QT_OFFICE_RUN"), "set QT_OFFICE_RUN for real captures")
    def test_captures(self):
        run = Path(os.environ["QT_OFFICE_RUN"]).resolve()
        jobs = {
            stage.FOCUS: (41, "focuswriter-1.8.10.tar.bz2"),
            stage.PDF: (39, "qpdfview-0.5_p2.tar.gz"),
            stage.QDIR: (32, "qdirstat-2.0.tar.gz"),
            stage.QPS: (40, "qps-2.13.0.tar.xz"),
            stage.VYM: (34, "vym-2.9.568.tar.gz"),
        }
        replay = run / "replay"
        self.assertEqual(jobs.keys(), stage.TARGETS.keys())
        isolation = "network=none mounts=0 env=0 privileged=false"
        self.assertEqual((replay / "isolation").read_text().strip(), isolation)
        self.assertEqual((replay / "exit").read_text().strip(), "0")
        matched = json.loads((replay / "replayed.json").read_bytes())
        self.assertEqual(jobs.keys(), matched.keys())
        for cpv, (count, archive) in jobs.items():
            with self.subTest(cpv=cpv):
                seed = run / "seeds" / cpv.replace("/", "__")
                stage.check(seed / "retry.json", stage.PLANS[cpv])
                plan = json.loads((seed / "retry.json").read_bytes())
                dest = run / "results" / cpv
                root = dest / "corpus"
                self.assertEqual((dest / "isolation").read_text().strip(), isolation)
                self.assertEqual((dest / "exit").read_text().strip(), "0")
                self.assertEqual(plan["recipe"]["cpv"], cpv)
                self.assertEqual(len(plan["providers"]), count)
                if cpv == stage.VYM:
                    stage.check(seed / "vym.cmake", plan["cmake_include_sha256"])
                for item in plan["recipe"]["archives"]:
                    stage.check(seed / "distfiles" / item["file"], item["sha256"])
                for dep, item in plan.get("support", {}).items():
                    name = Path(item["url"]).name
                    data = stage.check(seed / "distfiles" / name, item["sha256"]).read_bytes()
                    manifest = run / "tree" / dep.rsplit("-", 1)[0] / "Manifest"
                    entry, = [line.split() for line in manifest.read_text().splitlines()
                              if line.startswith(f"DIST {name} ")]
                    self.assertEqual(int(entry[2]), len(data))
                    for algo in ("BLAKE2B", "SHA512"):
                        self.assertEqual(hashlib.new(algo.lower(), data).hexdigest(),
                                         entry[entry.index(algo) + 1])
                for name, pkg in plan["providers"].items():
                    stage.check(seed / "binpkgs" / (name + ".gpkg.tar"), pkg["sha256"], pkg["BINPKGMD5"])
                evidence = verify.verify(plan, root)
                self.assertEqual(evidence, json.loads((dest / "evidence.json").read_bytes()))
                self.assertEqual(evidence["effective"]["A"], archive)
                self.assertEqual(matched[cpv], {n: link["sha256"] for n, link in evidence["links"].items()})
                for name, item in evidence["links"].items():
                    record = json.loads((root / "records/links-bfd" / item["record"]).read_bytes())
                    with self.assertRaisesRegex(ValueError, "wrong final ELF"):
                        verify.final_elf(root / "final" / name, dict(record, output_sha256="0" * 64), [])


if __name__ == "__main__":
    unittest.main()
