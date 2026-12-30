"""Offline controls. Set W35_RUN to check all five real evidence bundles as well."""

from collections import Counter
from contextlib import redirect_stderr
import hashlib
from io import StringIO
import json
import os
from pathlib import Path
import sys
import tempfile
import unittest
from types import SimpleNamespace
from unittest.mock import patch

DEBUG = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(DEBUG), str(DEBUG.parent)]
from retries.W35Terminals import offline, retry, verify


SAKURA = "x11-terms/sakura-3.8.9"
VTE = "x11-libs/vte-0.84.1"
MD5 = "7c865819c3376e6966df6773bfab17c4"
WAYLAND_MD5 = "fbc57b0e4e14c051ecc6c9fb196c33d7"


class Controls(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name).resolve()
        self.plan = dict(cpv=SAKURA, shipped=["/usr/bin/sakura"], use="amd64")

    def test_reject_unassigned_and_duplicate_requests(self):
        for cpv in ("x11-terms/sakura-3.8.10", SAKURA):
            argv = ["retry.py", str(self.root), SAKURA, cpv, "--fetch"]
            with patch.object(sys, "argv", argv), redirect_stderr(StringIO()), \
                    patch.object(retry, "prepare") as prepare, self.assertRaises(SystemExit):
                retry.main()
            prepare.assert_not_called()

    def test_offline_cache_miss_and_corruption(self):
        with patch("subprocess.run") as call, patch.object(retry.sources, "urlopen") as urlopen:
            with self.assertRaises(FileNotFoundError):
                retry.prepare(self.root, self.root / "out", [SAKURA], False)
            (self.root / "SHA256SUMS").write_bytes(b"bad")
            with self.assertRaisesRegex(ValueError, "sha256 mismatch"):
                retry.prepare(self.root, self.root / "out", [SAKURA], False)
            call.assert_not_called()
            urlopen.assert_not_called()

    def test_variant_and_snapshot(self):
        dep = dict(USE="amd64", SLOT="2.91", BUILD_TIME="10", BINPKGMD5=MD5)
        snapshot = {SAKURA: dict(USE="amd64"), VTE: dep}
        build = dict(cpv=SAKURA, use="amd64", build_ok=True, deps_exit=0,
                     tree_commit=retry.release.TREE,
                     dependencies=json.dumps(list(snapshot.items())))
        runtime = dict(cpv=SAKURA, outputs=[dict(path="/usr/bin/sakura")],
                       base_sha256=retry.release.DIGESTS["base.tar"], equal_use_substitutions=[],
                       dependencies=[dict(cpv=VTE, use="amd64", sha256="a" * 64)])
        providers = retry.providers(build, runtime)
        self.assertEqual(providers[VTE]["BINPKGMD5"], MD5)
        self.plan.update(snapshot=snapshot, providers=providers, source_tools={})
        row = dict(dep, cpv=VTE)
        verify.installed_variants([row], self.plan, set())
        for key, value in (("BINPKGMD5", WAYLAND_MD5), ("BUILD_TIME", "11"),
                           ("SLOT", "3"), ("USE", "amd64 wayland")):
            with self.subTest(key=key), self.assertRaises(ValueError):
                verify.installed_variants([{**row, key: value}], self.plan, set())
        with self.assertRaises(ValueError):
            verify.installed_variants([row, row], self.plan, set())
        with self.assertRaises(ValueError):
            retry.providers(build, dict(runtime, equal_use_substitutions=[VTE]))
        runtime["dependencies"][0]["use"] = "amd64 wayland"
        with self.assertRaises(ValueError):
            retry.providers(build, runtime)

    def test_xml_tools_are_source_builds_at_the_expected_use_and_slot(self):
        xml = dict(USE="amd64 threads", SLOT="0", BINPKGMD5=MD5, BUILD_TIME="10")
        self.plan.update(providers={}, snapshot={retry.LXML: xml}, source_tools={retry.LXML: {}})
        row = dict(xml, cpv=retry.LXML, BINPKGMD5=None, BUILD_TIME="20",
                   CFLAGS="-O2 -pipe", CXXFLAGS="-O2 -pipe")
        verify.installed_variants([row], self.plan, set())
        for changed in (dict(SLOT="1"), dict(USE="amd64"), dict(BINPKGMD5=WAYLAND_MD5)):
            with self.assertRaises(ValueError):
                verify.installed_variants([{**row, **changed}], self.plan, set())

    def test_source_and_effective_flags(self):
        root = self.root
        (root / "records").mkdir()
        (root / "records/installed.json").write_text(json.dumps(dict(target=SAKURA)))
        (root / "status").write_text("0\n")
        (root / "archives").write_text("sakura.tar\n")
        (root / "archive.sha256").write_text("1" * 64)
        self.plan["recipe"] = dict(archives=[dict(file="sakura.tar", sha256="1" * 64)])
        for key, value in (("CFLAGS", "-O0 -g -pipe -O2"), ("CXXFLAGS", "-O0 -g0 -pipe"),
                           ("A", "another.tar"), ("A", "")):
            fields = dict(verify.FLAGS, A="sakura.tar")
            fields[key] = value
            (root / "effective.json").write_text(json.dumps(fields))
            with self.subTest(key=key), self.assertRaisesRegex(ValueError, "FLAGS|archive"):
                verify.metadata(root, self.plan)
        (root / "effective.json").write_text(json.dumps(dict(verify.FLAGS, A="sakura.tar")))
        (root / "archive.sha256").write_text("2" * 64)
        with self.assertRaisesRegex(ValueError, "digest"):
            verify.metadata(root, self.plan)
        (root / "status").write_text("1\n")
        with self.assertRaisesRegex(ValueError, "build failed"):
            verify.metadata(root, self.plan)

    def test_probes_do_not_satisfy_shipped_links(self):
        links = self.root / "records/links-bfd"
        links.mkdir(parents=True)
        link = dict(cwd=f"/var/tmp/portage/{SAKURA}/work/build", output="src/sakura",
                    flavor="bfd", exit=0, output_kind="dyn", output_sha256="0" * 64,
                    output_size=2, depfile=True, env=dict(EBUILD_PHASE="compile"))
        probe = dict(link, exit=1, env=dict(EBUILD_PHASE="configure"))
        (links / "1.json").write_text(json.dumps(probe))
        with self.assertRaisesRegex(ValueError, "missing links"):
            verify.records(self.root, self.plan)
        (links / "2.json").write_text(json.dumps(link))
        selected, excluded = verify.records(self.root, self.plan)
        self.assertEqual(list(selected), ["sakura"])
        self.assertEqual(excluded[0]["exit"], 1)
        for extra in (link, dict(link, output="../sakura"), dict(link, exit=1)):
            (links / "3.json").write_text(json.dumps(extra))
            with self.assertRaises(ValueError):
                verify.records(self.root, self.plan)

    def test_late_optimization_and_missing_debug(self):
        dump = (b"[ 1] .debug_info PROGBITS 0000 0010 00af\n"
                b"<0><1>: Abbrev Number: 1 (DW_TAG_compile_unit)\n"
                b"DW_AT_producer : (indirect string, offset: 0x0): GNU C11 ")
        for flags in (b"-O0 -g -O2", b"-O0 -g -g0", b"-O0", b"-g"):
            proc = SimpleNamespace(stdout=dump + flags, stderr=b"")
            with patch("subprocess.run", return_value=proc):
                with self.assertRaisesRegex(ValueError, "producer"):
                    verify.gate.dwarf("test.o")

    def test_glibc_unit_must_match_the_reference_archive(self):
        app = ("GNU C++ -g -O0", "app.cc", "/work")
        libc = ("GNU C -g -O2", "../sysdeps/pthread/pthread_atfork.c", "/glibc/nptl")
        item = dict(path="/usr/lib64/libc_nonshared.a", sha256="1" * 64)
        args = (Path("gnome-terminal-server"), dict(inputs=[item]),
                [dict(sha256="2" * 64)], self.root)
        with patch.object(verify.replay, "sha256", return_value=item["sha256"]):
            for cu in (libc, (libc[0], libc[1], "/work")):
                dumps = [Counter([app, cu]), Counter([app]), Counter([libc])]
                with patch.object(verify, "units", side_effect=dumps):
                    if cu == libc:
                        self.assertEqual(verify.check_units(*args)["package_units"], 1)
                    else:
                        with self.assertRaisesRegex(ValueError, "glibc"):
                            verify.check_units(*args)

    def test_guest_refuses_mounts_environment_and_network(self):
        docker = offline.docker_command(self.root)
        self.assertEqual(docker[:2], ["env", "-i"])
        for state in (b"bridge 0 0", b"none 1 0", b"none 0 1"):
            with patch("subprocess.check_output", side_effect=["cid", state]) as get, \
                    patch("subprocess.run") as run:
                with self.assertRaisesRegex(ValueError, "unexpected"):
                    with offline.guest(docker, "img", "x"):
                        self.fail("unisolated guest")
                create = get.call_args_list[0].args[0]
                self.assertIn("--network=none", create)
                self.assertIn("--pull=never", create)
                self.assertEqual(run.call_args.args[0], [*docker, "rm", "-f", "cid"])


# Counts are from the pinned compile runs. The first three GNOME outputs are shipped.
EXPECTED = {
    "x11-terms/gnome-terminal-3.58.0": (46, 7, {
        "gnome-terminal": 10, "gnome-terminal-server": 31, "gnome-terminal-preferences": 18,
        "test-regex": 1, "test-default": 2,
    }),
    "x11-terms/mate-terminal-1.28.1": (50, 9, {"mate-terminal": 22}),
    SAKURA: (43, 6, {"sakura": 1}),
    "x11-terms/tilda-2.0.0": (47, 12, {"tilda": 21}),
    "x11-terms/xfce4-terminal-1.2.0-r1": (49, 3, {"xfce4-terminal": 16}),
}


class Terminals(unittest.TestCase):
    def test_scope(self):
        self.assertEqual(set(retry.TARGETS), EXPECTED.keys())
        self.assertEqual(len(retry.TARGETS), 5)
        self.assertEqual(retry.release.REVISION, "74401795299e7be1654b8dd0f72a8b41ab0f639e")
        self.assertEqual(retry.sources.REV, "d816a027f196fc4fa25e17e3fa50815deac0e394")
        self.assertEqual(retry.release.PILOT, "gentoo-debug/recovery-20261230/w001/part-01")

    if "W35_RUN" in os.environ:
        def test_all_captures(self):
            run = Path(os.environ["W35_RUN"])
            for cpv, (binaries, probes, outputs) in EXPECTED.items():
                with self.subTest(cpv=cpv):
                    seed = run / cpv.replace("/", "__")
                    plan = json.loads((seed / "retry.json").read_bytes())
                    result = run / "results" / cpv
                    data = json.loads((result / "evidence.json").read_bytes())
                    self.assertTrue(data["ok"])
                    self.assertEqual(data["cpv"], cpv)
                    self.assertEqual(data["source"]["file"], data["effective"]["A"])
                    archive = seed / "distfiles" / data["effective"]["A"]
                    with archive.open("rb") as stream:
                        sha = hashlib.file_digest(stream, "sha256").hexdigest()
                    self.assertEqual(sha, data["source"]["sha256"])
                    self.assertEqual(data["linker_sha256"], verify.gate.LINKER)
                    self.assertEqual(data["binary_providers"], binaries)
                    xml = cpv.startswith(("x11-terms/gnome-", "x11-terms/mate-"))
                    tools = [retry.CYTHON, retry.LXML] if xml else []
                    self.assertEqual(data["source_tools"], tools)
                    self.assertEqual(len(data["excluded"]), probes)
                    self.assertEqual(data["evidence"].keys(), outputs.keys())
                    wayland = "wayland" in data["effective"]["USE"].split()
                    self.assertEqual(wayland, cpv.startswith("x11-terms/xfce4-"))
                    providers = plan["providers"]
                    gtk = providers["x11-libs/gtk+-3.24.52"]
                    self.assertEqual("wayland" in gtk["USE"].split(), wayland)
                    self.assertEqual(providers[VTE]["BINPKGMD5"], WAYLAND_MD5 if wayland else MD5)
                    for key in ("CFLAGS", "CXXFLAGS"):
                        self.assertEqual(data["effective"][key], "-O0 -g -pipe")
                    for name, link in data["evidence"].items():
                        self.assertTrue(link["identical"])
                        self.assertEqual(link["shipped"], not name.startswith("test-"))
                        self.assertEqual(len(link["direct_objects"]), outputs[name])
                        members = [obj for a in link["local_archives"].values()
                                   for obj in a["members"].values()]
                        self.assertEqual(len(members), 10 if name == "mate-terminal" else 0)
                        linked = sum(obj["linked"] for obj in members)
                        self.assertEqual(linked, 9 if name == "mate-terminal" else 0)
                        self.assertEqual(link["package_units"], outputs[name] + linked)
                        server = name == "gnome-terminal-server"
                        self.assertEqual(len(link["system_units"]), int(server))
                        elf = result / "corpus/finals" / name
                        self.assertEqual(elf.stat().st_mode & 0o111, 0)
                        self.assertEqual(elf.stat().st_size, link["size"])
                        with elf.open("rb") as stream:
                            digest = hashlib.file_digest(stream, "sha256").hexdigest()
                        self.assertEqual(digest, link["actual"])
                        self.assertEqual(link["actual"], link["reference"])
                    if "W35_REPLAY" in os.environ:
                        path = Path(os.environ["W35_REPLAY"]) / "results" / cpv
                        self.assertEqual(json.loads((path / "evidence.json").read_bytes()), data)


if __name__ == "__main__":
    unittest.main()
