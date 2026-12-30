"""Offline negative controls and optional audit of a complete W35Puzzle build."""

import hashlib
import json
from pathlib import Path
import re
import sys
import tempfile
import unittest
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parents[1]), str(HERE.parents[2])]
import stage
import verify
from check_capture import DEFAULT, LDFLAGS, case_id, require


class StagingTests(unittest.TestCase):
    def test_offline_cache_miss(self):
        with tempfile.TemporaryDirectory() as tmp, patch("retries.GlibDeps.stage.download") as download:
            with self.assertRaises(FileNotFoundError):
                stage.prepare(Path(tmp), stage.TARGETS, Path(tmp) / "stage")
            download.assert_not_called()

    def test_only_assigned_games(self):
        self.assertEqual(set(stage.TARGETS), set(verify.OUTPUTS))
        self.assertEqual(len(stage.TARGETS), 5)
        self.assertEqual(stage.cp("games-arcade/gnome-robots-40.0"), "games-arcade/gnome-robots")
        self.assertEqual(stage.cp(stage.GWELED), "games-puzzle/gweled")


class CaptureTests(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name).resolve()
        (self.root / "records/links-bfd").mkdir(parents=True)
        (self.root / "status").write_text("0")
        self.archive = dict(cpv=stage.GWELED, file="gweled-0.9.1.tar.gz", sha256="a" * 64, license="GPL-2+")
        self.settings = dict(CFLAGS=DEFAULT, CXXFLAGS=DEFAULT, LDFLAGS=LDFLAGS, USE="amd64",
                             CHOST="x86_64-pc-linux-gnu", A=self.archive["file"], RESTRICT="", LICENSE="GPL-2+")
        self.pkg = "x11-libs/gtk+-2.24.33-r4"
        self.meta = dict(BINPKGMD5="b" * 32, BUILD_TIME="100", SLOT="2", USE="amd64 X")
        self.plan = dict(cpv=stage.GWELED, output="/usr/bin/gweled", base={}, helpers={},
                         use="amd64", binaries={self.pkg: self.meta},
                         recipe=dict(cpv=stage.GWELED, archives=[self.archive]))
        self.write("effective.json", self.settings)
        self.write("distfiles.json", {self.archive["file"]: self.archive["sha256"]})
        (self.root / "archives").write_text(self.archive["file"] + "\n")
        self.installed(dict(cpv=self.pkg, **self.meta))

    def write(self, name, data):
        (self.root / name).write_text(json.dumps(data))

    def installed(self, *packages):
        self.write("records/installed.json", dict(target=self.plan["cpv"], packages=packages))

    def test_source(self):
        self.assertEqual(verify.metadata(self.root, self.plan), (self.settings, {}))
        (self.root / "archives").write_text("wrong.tar.gz")
        with self.assertRaisesRegex(ValueError, "compile A"):
            verify.metadata(self.root, self.plan)
        (self.root / "archives").write_text(self.archive["file"])
        self.write("distfiles.json", {self.archive["file"]: "c" * 64})
        with self.assertRaisesRegex(ValueError, "distfile digest"):
            verify.metadata(self.root, self.plan)

    def test_effective_settings(self):
        for key, value in (("CFLAGS", DEFAULT + " -O2"), ("CXXFLAGS", "-O0 -pipe"),
                           ("LDFLAGS", ""), ("USE", "amd64 test"), ("A", "other.tar.xz"),
                           ("RESTRICT", "bindist")):
            with self.subTest(key=key), self.assertRaises(ValueError):
                self.write("effective.json", {**self.settings, key: value})
                verify.metadata(self.root, self.plan)

    def test_exact_vdb(self):
        pkg = dict(cpv=self.pkg, **self.meta)
        for field in self.meta:
            with self.subTest(field=field), self.assertRaises(ValueError):
                self.installed({**pkg, field: "different"})
                verify.metadata(self.root, self.plan)
        for packages in ([], [pkg, pkg], [pkg, dict(pkg, cpv=stage.GWELED)]):
            with self.subTest(packages=packages), self.assertRaises(ValueError):
                self.installed(*packages)
                verify.metadata(self.root, self.plan)

    def test_helper_rebuild_is_not_a_binary_match(self):
        self.plan["helpers"] = {stage.LXML: self.meta}
        helper = dict(self.meta, cpv=stage.LXML, BINPKGMD5="c" * 32, BUILD_TIME="101")
        self.installed(dict(cpv=self.pkg, **self.meta), helper)
        _, rebuilt = verify.metadata(self.root, self.plan)
        self.assertEqual(rebuilt[stage.LXML]["BINPKGMD5"], helper["BINPKGMD5"])
        self.installed(dict(cpv=self.pkg, **self.meta), dict(helper, USE="amd64"))
        with self.assertRaisesRegex(ValueError, "variant"):
            verify.metadata(self.root, self.plan)

    def test_complete_link_set(self):
        plan = dict(cpv="games-board/iagno-3.38.1-r1", output="/usr/bin/iagno")
        folder = "records/links-bfd/"
        record = dict(cwd=f"/var/tmp/portage/{plan['cpv']}/work/iagno-3.38.1-build",
                      env={"EBUILD_PHASE": "compile"}, output_kind="dyn", flavor="bfd",
                      depfile=True, exit=0, output_sha256="0" * 64, output_size=16)
        probe = dict(record, output="a.out", env={"EBUILD_PHASE": "configure"})
        self.write(folder + "probe.json", probe)
        for i, output in enumerate(verify.OUTPUTS[plan["cpv"]]):
            with self.assertRaisesRegex(ValueError, "missing links"):
                verify.records(self.root, plan)
            self.write(folder + f"{i}.json", dict(record, output=output))
        selected, excluded = verify.records(self.root, plan)
        self.assertEqual(len(selected), 3)
        self.assertEqual(excluded, {"probe.json": "configure probe"})
        for change in ({}, {"exit": 1}, {"flavor": "lld"}, {"output": "../iagno"}):
            with self.subTest(change=change), self.assertRaises(ValueError):
                self.write(folder + "bad.json", {**record, "output": "src/iagno", **change})
                verify.records(self.root, plan)

    def test_bytes_and_record_must_agree(self):
        data = b"\x7fELF\x02\x01" + bytes(10) + b"\x03\0>\0"
        digest = hashlib.sha256(data).hexdigest()
        record = dict(output_kind="dyn", output_size=len(data), output_sha256=digest)
        self.assertEqual(verify.compare(data, data, record), digest)
        for ref, update in ((data[:-1] + b"!", {}), (data, {"output_sha256": "f" * 64}),
                            (data, {"output_kind": "exec"}), (data, {"output_size": 0})):
            with self.subTest(update=update), self.assertRaises(ValueError):
                verify.compare(data, ref, record | update)


def audit(run):
    """Independently account for the five complete build logs and saved references."""
    expected = dict(zip(stage.TARGETS, [(23,), (13, 3), (23, 5, 5), (19, 2), (12,)], strict=True))
    require(set(expected) == set(verify.OUTPUTS), "different staging and replay lists")
    guests = ["bootstrap", *(f"{role}/{cpv.replace('/', '__')}" for cpv in expected
                             for role in ("seeds", "verify"))]
    actual = (run / "logs/isolation.log").read_text().splitlines()
    require(sorted(actual) == sorted(f"{guest} none 0 false" for guest in guests), "guest isolation")
    for cpv, counts in expected.items():
        slug = cpv.replace("/", "__")
        seed = run / "seeds" / slug
        plan = json.loads((seed / "retry.json").read_bytes())
        root = run / "recaptured" / slug
        report = json.loads((run / "evidence" / (slug + ".json")).read_bytes())
        require(cpv == report["cpv"] == plan["cpv"] and len(plan["base"]) == 304, cpv)
        settings, rebuilt = verify.metadata(root, plan)
        require(settings == report["effective"] and rebuilt == report["rebuilt_helpers"], cpv)
        for name, meta in rebuilt.items():
            package, = (run / stage.cp(name)).glob(name.split("/")[1] + "-*.gpkg.tar")
            stage.check(package, meta["BINPKGMD5"], "md5")
        for pin in plan["binaries"].values():
            stage.check(seed / "binpkgs" / pin["gpkg"], pin["sha256"])
        log = (run / "logs" / (slug + ".log")).read_text(errors="replace")
        order = re.findall(r"^>>> Completed \(\d+ of \d+\) (\S+)::gentoo", log, re.M)
        require(sorted(order) == sorted([*plan["binaries"], *rebuilt]), "incomplete install log")
        gtk, = [i for i, pkg in enumerate(order) if pkg.startswith("x11-libs/gtk+-")]
        for name in ("x11-libs/cairo", "x11-libs/pango", "x11-misc/shared-mime-info"):
            require(any(stage.cp(n) == name for n in order[:gtk]), f"missing before GTK: {name}")
        selected, excluded = verify.records(root, plan)
        require(selected.keys() == report["links"].keys() and excluded == report["excluded"], cpv)
        objects = set()
        for name, count in zip(verify.OUTPUTS[cpv], counts, strict=True):
            path, raw, r = selected[name]
            link = report["links"][name]
            ref = root / "references" / path.stem
            stage.check(ref, r["output_sha256"])
            require(ref.stat().st_size == link["size"] == r["output_size"], name)
            require(link["status"] == "identical" and link["exit"] == 0
                    and link["output_sha256"] == link["reference_sha256"] == r["output_sha256"]
                    and link["capture_sha256"] == hashlib.sha256(raw).hexdigest()
                    and link["case_id"] == case_id(r) and len(link["direct_objects"]) == count, name)
            objects.update(o["sha256"] for o in link["direct_objects"])
        require(objects == report["objects"].keys(), cpv)
        for obj in report["objects"].values():
            require(obj["debug_info_bytes"] > 0 and obj["producers"], "absent DWARF")
            for producer in obj["producers"]:
                flags = producer.split()
                require("-g" in flags and [x for x in flags if x.startswith("-O")][-1] == "-O0", producer)
        print(cpv, len(selected), "identical links,", len(objects), "direct objects")


if __name__ == "__main__":
    if len(sys.argv) == 3 and sys.argv[1] == "--run":
        audit(Path(sys.argv[2]).resolve())
    else:
        unittest.main()
