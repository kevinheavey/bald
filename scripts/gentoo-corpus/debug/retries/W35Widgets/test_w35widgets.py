"""Offline controls. Supply a run directory and optional exact CPVs to check real evidence."""

import json
from pathlib import Path
import re
import sys
import tempfile
import unittest
from unittest.mock import patch

import retry

sys.path.insert(0, str(retry.DEBUG.parent))
import verify

CPV = "dev-libs/libtimezonemap-0.4.6_p7"
GTK = "x11-libs/gtk+-3.24.52"
FILES = ["libtimezonemap_0.4.6.orig.tar.gz", "libtimezonemap_0.4.6-7.debian.tar.xz"]


class Controls(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = root = Path(temp.name).resolve()
        pin = dict(SLOT="3", USE="X introspection", BUILD_TIME="123", BINPKGMD5="a" * 32)
        hashes = {name: str(i) * 64 for i, name in enumerate(FILES)}
        (root / "archive_sha256.json").write_text(json.dumps(hashes))
        self.plan = dict(cpv=CPV, use="amd64", archives=hashes, ldflags=verify.gate.LDFLAGS,
                         dependencies={GTK: pin}, binaries={GTK: "b" * 64})
        self.env = dict(CFLAGS="-O0 -g -pipe", CXXFLAGS="-O0 -g -pipe", LDFLAGS=verify.gate.LDFLAGS,
                        USE="amd64", A=" ".join(FILES), CHOST="x86_64-pc-linux-gnu")
        (root / "effective.json").write_text(json.dumps(self.env))
        (root / "archives").write_text(" ".join(reversed(FILES)))
        (root / "status").write_text("0\n")
        (root / "records").mkdir()
        self.installed = root / "records/installed.json"
        self.installed.write_text(json.dumps(dict(target=CPV, target_distfiles=FILES,
                                                   packages=[dict(cpv=GTK, **pin)])))

    def check(self):
        return verify.metadata(self.root, self.plan)

    def test_two_archives(self):
        self.assertEqual(self.check()[0], self.env)
        for files in (FILES[:1], FILES[1:], FILES + FILES[:1], []):
            (self.root / "archives").write_text(" ".join(files))
            with self.assertRaisesRegex(ValueError, "compile A"):
                self.check()

    def test_distfile_bytes(self):
        (self.root / "archive_sha256.json").write_text(json.dumps(dict.fromkeys(FILES, "0" * 64)))
        with self.assertRaisesRegex(ValueError, "archive digest"):
            self.check()

    def test_installed(self):
        data = json.loads(self.installed.read_bytes())
        for change in (dict(target=GTK), dict(target_distfiles=FILES[:1]), dict(packages=[]),
                       dict(packages=data["packages"] * 2)):
            self.installed.write_text(json.dumps(data | change))
            with self.subTest(change=change), self.assertRaises(ValueError):
                self.check()

    def test_effective_settings(self):
        for key, value in (("A", FILES[0]), ("CFLAGS", "-O0 -g -pipe -O2"), ("USE", "amd64 test"),
                           ("CXXFLAGS", "-O0 -g -pipe -g0"), ("LDFLAGS", "-Wl,-s")):
            (self.root / "effective.json").write_text(json.dumps(self.env | {key: value}))
            with self.subTest(key=key), self.assertRaises(ValueError):
                self.check()

    def test_vala_warning_only(self):
        cpv = "dev-libs/granite-7.7.0"
        self.plan["cpv"] = cpv
        self.installed.write_text(json.dumps(json.loads(self.installed.read_bytes()) | {"target": cpv}))
        flags = self.env["CFLAGS"] + " -Wno-incompatible-pointer-types"
        effective = self.root / "effective.json"
        effective.write_text(json.dumps(self.env | {"CFLAGS": flags}))
        self.assertEqual(self.check()[0]["CFLAGS"], flags)
        effective.write_text(json.dumps(self.env | {"CFLAGS": flags + " -O2"}))
        with self.assertRaisesRegex(ValueError, "compiler flags"):
            self.check()

    def test_status(self):
        (self.root / "status").write_text("1")
        with self.assertRaisesRegex(ValueError, "failed compile"):
            self.check()

    def test_binary_variant(self):
        original = json.loads(self.installed.read_bytes())
        for key in ("BINPKGMD5", "BUILD_TIME", "USE", "SLOT"):
            wrong = original["packages"][0] | {key: "wrong"}
            self.installed.write_text(json.dumps(original | {"packages": [wrong]}))
            with self.subTest(key=key), self.assertRaisesRegex(ValueError, "wrong"):
                self.check()

    def test_distinct_exact_targets(self):
        for targets in ([CPV, CPV], [CPV.removesuffix("_p7")], ["../other"], []):
            with self.assertRaisesRegex(ValueError, "distinct exact"):
                retry.prepare(self.root, targets)

    def test_offline_cache(self):
        with patch.object(retry.pilot, "download", side_effect=AssertionError("network")):
            with self.assertRaises(FileNotFoundError):
                retry.bootstrap(self.root, False)
            (self.root / "SHA256SUMS").write_text("corrupt")
            with self.assertRaisesRegex(ValueError, "wrong sha256"):
                retry.bootstrap(self.root, False)

    def test_binhost_pins(self):
        pins = retry.binhost()
        for name in ("dev-util/glib-utils-2.88.4", "dev-util/itstool-2.0.7_p20250326",
                     "dev-util/intltool-0.51.0-r3", "x11-misc/shared-mime-info-2.5.1"):
            self.assertIn(name, pins)
        self.assertNotEqual(pins["acct-group/messagebus-0-r3"], pins["acct-user/messagebus-0-r3"])

    def test_conflicting_variants(self):
        other = self.plan | {"binaries": {GTK: "1" * 64}}
        with self.assertRaisesRegex(ValueError, "inconsistent variant"):
            retry.cache_binaries(self.root, {"a": self.plan, "b": other}, {}, False)

    def test_install_order_and_timezone_guard(self):
        events = [f">>> Completed (1 of 2) {name}::gentoo" for name in
                  ("dev-util/glib-utils-2.88.4", "x11-libs/pango-1.58.2", "x11-libs/cairo-1.18.4-r1",
                   "x11-misc/shared-mime-info-2.5.1")]
        events.extend(["glib-mkenums version 2.88.4", "glib-genmarshal version 2.88.4"])
        gtk = f">>> Emerging binary (1 of 1) {GTK}::gentoo"
        log = "\n".join([*events, gtk, "Applying compile-only.patch"])
        check_log(log, CPV)
        with self.assertRaisesRegex(ValueError, "after GTK"):
            check_log(gtk + "\n" + log, CPV)
        with self.assertRaisesRegex(ValueError, "timezone test guard"):
            check_log(log + "\nTZ_DATA_FILE=./data/cities15000.txt", CPV)

    def test_replay_compares_bytes(self):
        out = self.root / "example"
        out.write_bytes(b"\x7fELF\x02\x01" + bytes(10) + b"\x03\0>\0")
        record = dict(output_kind="dyn", output="example", output_size=20,
                      output_sha256=verify.replay.sha256(out))
        orig = self.root / "original"
        orig.write_bytes(out.read_bytes())
        self.assertEqual(verify.compare(record, out, orig), record["output_sha256"])
        out.write_bytes(out.read_bytes()[:8] + b"x" + out.read_bytes()[9:])
        with self.assertRaisesRegex(ValueError, "bytes differ"):
            verify.compare(record, out, orig)
        record.update(output_sha256=verify.replay.sha256(out))
        with self.assertRaisesRegex(ValueError, "different original"):
            verify.compare(record, out, orig)

    def test_producers(self):
        with patch.object(verify.gate.subprocess, "run") as readelf:
            readelf.return_value.stderr = b""
            for flags in ("-O0 -g -Os", "-O0 -g -g0", "-g", "-O0"):
                readelf.return_value.stdout = (
                    "[1] .debug_info PROGBITS 0 40 10\n(DW_TAG_compile_unit)\n"
                    f"DW_AT_producer : GNU C23 {flags}").encode()
                with self.subTest(flags=flags), self.assertRaisesRegex(ValueError, "non-debug"):
                    verify.gate.dwarf("example.o")


def check_log(log, cpv):
    def event(action, package):
        pattern = rf"^>>> {action} \(\d+ of \d+\) {re.escape(package)}::gentoo$"
        match = re.search(pattern, log, re.M)
        verify.require(match, f"missing {action} for {package}")
        return match.start()

    gtk = "gui-libs/gtk-4.22.5-r1" if cpv in verify.VALA else GTK
    start = event("Emerging binary", gtk)
    for name in ("x11-libs/pango-1.58.2", "x11-libs/cairo-1.18.4-r1",
                 "x11-misc/shared-mime-info-2.5.1", "dev-util/glib-utils-2.88.4"):
        verify.require(event("Completed", name) < start, f"{name} after GTK")
    for tool in ("glib-mkenums", "glib-genmarshal"):
        verify.require(f"{tool} version 2.88.4" in log[:start], f"missing {tool} check")
    if cpv == "dev-libs/gdl-3.40.0-r2":
        verify.require("intltool-update (intltool) 0.51.0" in log, "missing intltool check")
    if cpv == "dev-libs/libmateweather-1.28.2":
        verify.require("itstool 2.0.7" in log, "missing itstool check")
    if cpv == CPV:
        verify.require("Applying compile-only.patch" in log and "TZ_DATA_FILE=" not in log,
                       "timezone test guard")


def check_run(out, targets):
    """Cross-check the trusted seed, raw records, install order and replay reports."""
    verify.require(set(targets) <= set(retry.TARGETS), "unknown target")
    for cpv in targets:
        key = cpv.replace("/", "__")
        root = out / "recaptured" / key
        plan = json.loads((out / key / "plan.json").read_bytes())
        env, installed = verify.metadata(root, plan)
        report = json.loads((out / "evidence" / (key + ".json")).read_bytes())
        verify.require(report["ok"] and report["cpv"] == plan["cpv"] == cpv and env == report["effective"]
                       and report["installed"] == len(installed["packages"])
                       and report["linker_sha256"] == verify.gate.LINKER, f"wrong report for {cpv}")
        recipe = json.loads((out / key / "recipe.json").read_bytes())
        expected = {a["file"]: a["sha256"] for a in recipe["archives"]}
        verify.require(expected == plan["archives"] == report["archive_sha256"], "wrong source hashes")
        check_log((root / "build.log").read_text(errors="replace"), cpv)
        records = root / "records/links-bfd"
        names = set(report["excluded"])
        for file in names:
            row = json.loads((records / file).read_bytes())
            verify.require(verify.gate.classify(row, cpv) == "configure probe", "wrong exclusion")
        roles = verify.roles(plan)
        verify.require(roles.keys() == report["outputs"].keys(), "wrong link set")
        direct = set()
        for name, item in report["outputs"].items():
            f = retry.pilot.check(records / item["record"], item["capture_sha256"])
            row = json.loads(f.read_bytes())
            verify.require(item["actual"] == item["reference"] == row["output_sha256"]
                           and item["size"] == row["output_size"] and item["status"] == "identical"
                           and item["compared_file"] and item["role"] == roles[name]
                           and verify.gate.classify(row, cpv) is None and f.name not in names
                           and item["direct_objects"] and Path(row["output"]).name == name, "wrong replay")
            retry.pilot.check(verify.gate.regular(root, "originals/" + name), item["reference"])
            units = sum(len(report["objects"][obj["sha256"]]["producers"]) for obj in item["direct_objects"])
            verify.require(item["debug_info_bytes"] and item["compile_units"] == units, "wrong linked DWARF")
            direct.update(obj["sha256"] for obj in item["direct_objects"])
            names.add(f.name)
        verify.require(names == {p.name for p in records.glob("*.json")}, "unaccounted records")
        verify.require(direct == report["objects"].keys(), "wrong object set")
        for obj in report["objects"].values():
            verify.require(obj["debug_info_bytes"] and obj["producers"], "no DWARF")
            for producer in obj["producers"]:
                opts = producer.split()
                verify.require("-g" in opts and [o for o in opts if o.startswith("-O")][-1] == "-O0",
                               f"wrong producer {producer}")
        print(cpv, len(report["outputs"]), "identical links,", len(direct), "objects")


if __name__ == "__main__":
    if len(sys.argv) > 1 and not sys.argv[1].startswith("-"):
        check_run(Path(sys.argv[1]).resolve(), sys.argv[2:] or retry.TARGETS)
        del sys.argv[1:]
    unittest.main()
