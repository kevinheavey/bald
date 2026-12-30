"""Offline provider gap tests. Set PROVIDER_GAPS_PACKAGES for the pinned integration test."""

import contextlib
import gzip
import hashlib
import io
import json
import os
from pathlib import Path
import tempfile
import unittest
from unittest import mock

import provider_gaps as gaps


GLIB = "dev-libs/glib-2.88.4-r1"
X11 = "x11-libs/libX11-1.8.14"
PKGCONF = "dev-util/pkgconf-3.0.7"
A = "app-admin/clsync-0.4.5"
B = "app-admin/gkrellm-2.5.1"
C = "app-text/wv2-0.4.2-r4"
HEADER = "src/x.c:22:9: fatal error: glib.h: No such file or directory"
MODULE = "Package 'glib-2.0', required by 'virtual:world', not found"
PINNED = os.environ.get("PROVIDER_GAPS_PACKAGES")


def meta(use="b a", slot="0"):
    return dict(SLOT=slot, USE=use, BINPKGMD5=None, BUILD_TIME="123")


def row(target, *deps, built=True, code=0, tree=gaps.TREE):
    entries = [[d, meta()] if isinstance(d, str) else d for d in deps]
    if built:
        entries.append([target, meta()])
    return [target, tree, code, built, json.dumps(entries)]


class Diagnostics(unittest.TestCase):
    def parse(self, *lines):
        return [(x.kind, x.name, x.via, n) for x, n in gaps.diagnostics(lines).items()]

    def test_module_formats(self):
        for message in (
            MODULE,
            "No package 'glib-2.0' found",
            "Package glib-2.0 was not found in the pkg-config search path.",
            "configure: error: Package requirements (glib-2.0 >= 2.18) were not met:",
            'meson.build:8:9: ERROR: Dependency "glib-2.0" not found, tried pkgconfig and cmake',
            "--   Package 'glib-2.0', required by 'virtual:world', not found",
            "configure: error: No package 'glib-2.0' found",
            "ERROR: " + MODULE,
        ):
            with self.subTest(message=message):
                self.assertEqual(self.parse(message), [("pkg-config", "glib-2.0", "", 1)])

    def test_specific_error_over_query_and_search_path(self):
        self.assertEqual(self.parse(
            "checking for GSF... no",
            "configure: error: Package requirements (libgsf-1 >= 1.0 libxml-2.0) were not met:",
            "Package glib-2.0 was not found in the pkg-config search path.",
            "Perhaps you should add the directory containing 'glib-2.0.pc'",
            "Package 'glib-2.0', required by 'libgsf-1', not found",
        ), [("pkg-config", "glib-2.0", "libgsf-1", 5)])

    def test_multiline_and_cmake(self):
        self.assertEqual(self.parse("configure: error: Package requirements (",
                                    "  glib-2.0 >= 2.2", ") were not met:"),
                         [("pkg-config", "glib-2.0", "", 1)])
        check = ["-- Checking for module 'glib-2.0'", "--   " + MODULE]
        self.assertFalse(self.parse(*check, "-- Configuring done"))
        self.assertFalse(self.parse(*check, "CMake Error at FindSomethingElse.cmake:22 (message):"))
        self.assertEqual(self.parse(*check, "CMake Error at /modules/FindPkgConfig.cmake:22 (message):",
                                    "The following required packages were not found:", " - glib-2.0"),
                         [("pkg-config", "glib-2.0", "", 2)])
        self.assertEqual(self.parse("checking for optional...", MODULE,
                                    "make[2]: Entering directory '/build'", MODULE),
                         [("pkg-config", "glib-2.0", "", 4)])

    def test_cmake_explicit_list_and_transitive_error(self):
        heading = ["CMake Error at /modules/FindPkgConfig.cmake:22 (message):",
                   "  The following required packages were not found:", ""]
        self.assertEqual(self.parse(*heading, "  - x11", "  - glib-2.0", "  - zlib>=9",
                                    "Call Stack (most recent call first):", "  - libpng"),
                         [("pkg-config", "x11", "", 4), ("pkg-config", "glib-2.0", "", 5)])
        specific = "Package 'gio-2.0', required by 'libgsf-1', not found"
        self.assertEqual(self.parse("-- Checking for module 'libgsf-1'", "--   " + specific,
                                    *heading, "  - libgsf-1"),
                         [("pkg-config", "gio-2.0", "libgsf-1", 2)])
        self.assertFalse(self.parse("CMake Warning at FindPkgConfig.cmake:", *heading[1:], "- x11"))

    def test_headers_and_escapes(self):
        self.assertEqual(self.parse(
            "\x1b[01;31mfoo.cc:2: fatal error: \x1b[m'X11/Xlib.h' file not found",
            "a.c:1: fatal error: <glib.h>: No such file or directory",
            "a.c:1: fatal error: ‘glib.h’: No such file or directory",
            "\x1b]8;;file:///private\x1b\\file.c\x1b]8;;\x07:1: fatal error: png.h: No such file",
        ), [("header", "X11/Xlib.h", "", 1), ("header", "glib.h", "", 2),
            ("header", "png.h", "", 4)])

    def test_build_tools(self):
        for line, tool in [
            ("/bin/sh: 1: pkg-config: not found", "pkg-config"),
            ("./configure: line 42: msgfmt: command not found", "msgfmt"),
            ("make[1]: bison: No such file or directory", "bison"),
            ("meson.build:8: ERROR: Program 'flex' not found or not executable", "flex"),
            ("configure: error: help2man is required", "help2man"),
            ("  Could NOT find PkgConfig (missing: PKG_CONFIG_EXECUTABLE)", "pkg-config"),
        ]:
            with self.subTest(line=line):
                self.assertEqual(self.parse(line), [("tool", tool, "", 1)])

    def test_probe_and_success_controls(self):
        for log in [
            ["checking for GLIB... no", MODULE, "configure: error: unrelated compiler failure"],
            ["checking for optional... no", MODULE, ">>> Source configured."],
            ["CMakeFiles/CMakeScratch/TryCompile-A/a.c: " + HEADER],
            ["conftest.c:8: fatal error: glib.h: No such file or directory"],
            ["meson-private/tmp.c: " + HEADER],
            ["configure: warning: Package requirements (glib-2.0) were not met:"],
            ['Run-time dependency glib-2.0 found: NO (tried pkgconfig)'],
            ["Program msgfmt found: NO"],
            ["cat: pkg-config: No such file or directory", "stat: msgfmt: No such file or directory"],
            ["checking for bison... no", "configure: line 8: bison: command not found",
             "configure: error: C compiler does not work"],
            ["configure:71: gcc conftest.c", "gcc: fatal error: zlib.h: No such file or directory"],
            ["checking for pkg-config... no", "pkg-config --exists glib-2.0"],
            ["checking for glib.h... no", "checking for x11... yes"],
            ["#include <glib.h>", "fatal error: config.h: No such file or directory"],
            ["configure: error: Package requirements (glib-2.0 >= 4) were not met:",
             "Package 'glib-2.0' has version '2.8', required version is '>= 4'"],
            ["Package 'glib-2.0', required by 'virtual:world', not found",
             ">>> Compiling source", "x.c:3: error: conflicting types for f"],
            [MODULE, ">>> Source compiled."],
            [">>> Source compiled.", "sh: pkg-config: command not found"],
            ["cmTryCompile/test.c: " + HEADER],
            ["configure:1004: Package requirements (x11) were not met:"],
            ["++ echo configure: error: Package requirements (x11) were not met:"],
            ["printf " + HEADER],
            ["echo " + HEADER, "x.c:1: error: too many arguments to function x"],
        ]:
            with self.subTest(log=log):
                self.assertEqual(self.parse(*log), [])
        self.assertEqual(self.parse("checking for optional... no", MODULE, ">>> Compiling source", HEADER),
                         [("header", "glib.h", "", 4)])

    def test_known_unrelated_failures(self):
        evidence = Path(__file__).parent / "retries/LegacyC/results.json"
        for failure in json.loads(evidence.read_text()).values():
            self.assertFalse(self.parse(failure["error"], "make: *** [all] Error 2"))


class Batch(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.index = self.root / "packages.jsonl.gz"
        self.shared = self.root / "installed.json"
        self.shared.write_text(json.dumps(dict(packages=[dict(cpv=PKGCONF)])))

    def attempt(self, cpv, log, own=None):
        path = self.root / cpv.replace("/", "__")
        path.mkdir()
        (path / "build.log").write_bytes(log.encode() if isinstance(log, str) else log)
        if own is not None:
            (path / "records").mkdir()
            (path / "records/installed.json").write_text(json.dumps(dict(target=cpv, packages=own)))
        return path

    def fixture(self, *rows):
        # Pin each small, generated export just for this test.
        raw = b"".join((json.dumps(r) + "\n").encode() for r in rows)
        self.index.write_bytes(gzip.compress(raw))
        patch = mock.patch.object(gaps, "EXPORT_SHA256", hashlib.sha256(raw).hexdigest())
        patch.start()
        self.addCleanup(patch.stop)

    def cli(self, packages=None, shared=True):
        out = io.StringIO()
        args = [str(self.root), "--packages", str(packages or self.index)]
        if shared:
            args.extend(["--installed", str(self.shared)])
        with contextlib.redirect_stdout(out):
            gaps.main(args)
        return json.loads(out.getvalue())

    def test_shared_dedup_and_evidence(self):
        self.attempt(C, "Package 'glib-2.0', required by 'libgsf-1', not found")
        self.attempt(B, HEADER)
        self.attempt(A, "\n".join(["\x1b[31m" + MODULE + "\x1b[m"] * 8 + [HEADER]))
        deps = [GLIB, X11, "dev-util/intltool-0.51.0-r3", PKGCONF]
        self.fixture(row(A, *deps), row(B, *deps), row(C, *deps, built=False))
        report = self.cli()
        item, = report["ranked"]
        self.assertEqual((item["cpv"], item["count"], item["targets"]), (GLIB, 3, [A, B, C]))
        self.assertEqual(item["roles"]["transitive"], [C])
        self.assertEqual(item["roles"]["header"], [A, B])
        self.assertEqual(item["use"], "a b")
        self.assertEqual(item["dry_run"], "emerge --pretend --verbose --oneshot --usepkgonly "
                         "--getbinpkg=n --autounmask=n '=dev-libs/glib-2.88.4-r1'")
        self.assertEqual(report["targets"][A]["absent_cpvs"], 3)
        self.assertEqual(report["targets"][C]["release"], "build_failed")
        self.assertEqual(report["targets"][C]["evidence"][0]["required_by"], "libgsf-1")
        self.assertEqual([f["line"] for f in report["targets"][A]["evidence"]], [1, 9])
        self.assertEqual([(s["name"], s["targets"]) for s in report["shared"]],
                         [("glib.h", [A, B]), ("glib-2.0", [A, C])])
        self.fixture(row(C, *reversed(deps), built=False), row(B, *deps), row(A, *deps))
        self.assertEqual(report, self.cli())

    def test_inventory_precedence_tools_not_incidental_dependencies(self):
        self.attempt(A, "sh: pkg-config: command not found", [dict(cpv="virtual/pkgconfig-3")])
        self.attempt(B, "sh: pkg-config: command not found")
        self.attempt(C, "configure: error: Package requirements (glib-2.0) were not met:")
        self.fixture(*(row(t, GLIB, PKGCONF, "virtual/pkgconfig-3", "sys-devel/flex-2.6.4-r6")
                       for t in (B, C, A)))
        report = self.cli()
        library, tool = report["ranked"]
        self.assertEqual((library["cpv"], library["targets"]), (GLIB, [C]))
        self.assertEqual((tool["cpv"], tool["roles"]), (PKGCONF, {"build_tool": [A]}))
        self.assertEqual(report["targets"][B]["evidence"][0]["reason"], "installed")
        self.assertEqual(report["targets"][A]["inventory"], "target")

    def test_multiple_slots_and_exact_package_names(self):
        gtk2 = ("x11-libs/gtk+-2.24.33-r4", meta(slot="2"))
        gtk3 = ("x11-libs/gtk+-3.24.52", meta(slot="3/0"))
        self.attempt(A, "No package 'gtk+-3.0' found")
        self.attempt(B, "foo.c:5: fatal error: gtk/gtk.h: No such file or directory")
        self.attempt(C, MODULE)
        self.fixture(row(A, gtk2, gtk3), row(B, gtk2, gtk3), row(C, "dev-libs/glib-utils-2.3"))
        report = self.cli()
        only, = report["ranked"]
        self.assertEqual((only["cpv"], only["targets"]), (gtk3[0], [A]))
        ambiguous, = report["targets"][B]["evidence"]
        self.assertEqual(ambiguous["reason"], "ambiguous")
        self.assertEqual(ambiguous["candidates"], [gtk2[0], gtk3[0]])
        self.assertEqual(report["targets"][C]["evidence"][0]["reason"], "absent_from_release")

    def test_protocol_headers_separate_from_xlib(self):
        proto = "x11-base/xorg-proto-2025.1"
        self.attempt(A, "a.c:1: fatal error: X11/Xatom.h: No such file or directory",
                     [dict(cpv=X11)])
        self.attempt(B, "No package 'xproto' found")
        self.attempt(C, "b.c:7: fatal error: 'X11/Xlib.h' file not found")
        self.fixture(*(row(t, X11, proto) for t in (A, B, C)))
        first, second = self.cli()["ranked"]
        self.assertEqual((first["cpv"], first["targets"]), (proto, [A, B]))
        self.assertEqual((second["cpv"], second["targets"]), (X11, [C]))

    def test_module_slot_with_other_slot_installed(self):
        guile2 = ("dev-scheme/guile-2.2.7-r103", meta(slot="2.2"))
        guile3 = ("dev-scheme/guile-3.0.11-r1", meta(slot="3.0"))
        self.attempt(A, "No package 'guile-3.0' found", [dict(cpv=guile2[0], SLOT="2.2")])
        self.attempt(B, "No package 'guile-3.0' found", [dict(cpv=guile2[0])])
        self.attempt(C, "foo.c:5: fatal error: libguile.h: No such file or directory")
        self.fixture(*(row(t, guile2, guile3) for t in (A, B, C)))
        report = self.cli()
        item, = report["ranked"]
        self.assertEqual((item["cpv"], item["targets"]), (guile3[0], [A]))
        self.assertEqual(report["targets"][B]["evidence"][0]["reason"], "other_version")
        self.assertEqual(report["targets"][C]["evidence"][0]["reason"], "ambiguous")

    def test_conditional_module_and_provides(self):
        cairo = "x11-libs/cairo-1.18.4-r1"
        sdl = "media-libs/libsdl-1.2.68"
        for t in (A, B):
            self.attempt(t, "No package 'cairo-xlib' found")
        self.attempt(C, "No package 'sdl' found\nNo package 'sdl12_compat' found")
        self.fixture(row(A, (cairo, meta("glib"))), row(B, (cairo, meta("glib X"))), row(C, sdl))
        report = self.cli()
        self.assertEqual([(r["cpv"], r["targets"]) for r in report["ranked"]],
                         [(sdl, [C]), (cairo, [B])])
        disabled, = report["targets"][A]["evidence"]
        self.assertEqual((disabled["reason"], disabled["required_use"]), ("use_disabled", "X"))

    def test_wrapper_owners_and_versioned_tools(self):
        wrapper = "dev-build/automake-wrapper-20260920"
        automake = "dev-build/automake-1.19"
        ninja = "app-alternatives/ninja-1"
        self.attempt(A, "sh: aclocal: command not found")
        self.attempt(B, "sh: aclocal-1.19: command not found", [dict(cpv=wrapper)])
        self.attempt(C, "sh: ninja: command not found\nsh: valac: command not found")
        self.fixture(*(row(t, wrapper, (automake, meta(slot="1.19")), ninja,
                           "dev-build/ninja-1.13.2-r1", ("dev-lang/vala-0.56.19", meta(slot="0.56")))
                       for t in (A, B, C)))
        report = self.cli()
        self.assertEqual({r["cpv"]: r["roles"]["build_tool"] for r in report["ranked"]},
                         {wrapper: [A], automake: [B], ninja: [C]})
        self.assertEqual(report["targets"][C]["evidence"][1]["reason"], "unmapped")

    def test_ambiguous_requirements_and_self(self):
        self.attempt(A, "configure: error: Package requirements (glib-2.0 >= 2 x11) were not met:")
        self.attempt(B, MODULE)
        self.attempt(GLIB, MODULE)
        self.fixture(row(A, X11, GLIB), row(B, GLIB, "dev-libs/glib-2.80.0"), row(GLIB))
        report = self.cli()
        self.assertEqual(report["ranked"], [])
        for t in (A, B):
            self.assertEqual(report["targets"][t]["evidence"][0]["reason"], "ambiguous")
        self.assertEqual(report["targets"][GLIB]["absent_cpvs"], 0)

    def test_variant_split_and_installed_version(self):
        self.attempt(A, HEADER)
        self.attempt(B, HEADER)
        self.attempt(C, HEADER, [dict(cpv="dev-libs/glib-2.60")])
        self.fixture(row(A, (GLIB, meta("x"))), row(B, (GLIB, meta("y"))), row(C, GLIB))
        report = self.cli()
        self.assertEqual([(r["use"], r["count"]) for r in report["ranked"]], [("x", 1), ("y", 1)])
        self.assertEqual(report["targets"][C]["evidence"][0]["reason"], "other_version")

    def test_installed_variant_and_alternative(self):
        self.attempt(A, HEADER, [dict(cpv=GLIB, USE="a b", SLOT="0", BUILD_TIME="123")])
        self.attempt(B, HEADER, [dict(cpv=GLIB, USE="x y", SLOT="2", BUILD_TIME="2")])
        self.attempt(C, "No package 'jack' found", [dict(cpv="media-sound/jack2-1.9.22")])
        self.fixture(row(A, GLIB), row(B, GLIB), row(C, "media-sound/jack-audio-connection-kit-0.125"))
        report = self.cli()
        self.assertEqual(report["ranked"], [])
        self.assertNotIn("different_fields", report["targets"][A]["evidence"][0])
        self.assertEqual(report["targets"][B]["evidence"][0]["different_fields"],
                         ["SLOT", "USE", "BUILD_TIME"])
        self.assertEqual(report["targets"][C]["evidence"][0]["reason"], "alternative_installed")

    def test_raw_layout_and_redacted_shared_unknown(self):
        unknown = "Package 'unlisted', required by 'private', not found"
        root = self.attempt(A, unknown + "\n" + MODULE)
        records = root / "raw/records"
        records.mkdir(parents=True)
        (records / "installed.json").write_text(json.dumps(dict(target=A, packages=[dict(cpv=GLIB)])))
        (root / "raw/status").write_text("1\n")
        self.attempt(B, unknown + "\nNo package 'glib.h' found")
        self.fixture(row(A, GLIB), row(B, GLIB))
        report = self.cli()
        self.assertEqual(report["ranked"], [])
        common, = report["shared"]
        self.assertEqual(common, dict(kind="pkg-config", name=None, count=2, targets=[A, B],
                                     lines={A: 1, B: 1}))
        self.assertEqual(report["targets"][A]["inventory"], "target")
        self.assertNotIn("unlisted", json.dumps(report))
        self.assertNotIn("private", json.dumps(report))
        (root / "installed.json").write_text('{"packages":[]}')
        self.rejected()

    def test_no_guess_without_inputs_or_after_success(self):
        self.attempt(A, MODULE)
        self.attempt(B, MODULE, [])
        self.attempt(C, MODULE, [])
        path = self.attempt("cat/success-1", MODULE)
        (path / "raw").mkdir()
        (path / "raw/status").write_text("0\n")
        self.fixture(row(A, GLIB), row(B, GLIB, code=1), row("cat/success-1", GLIB))
        report = self.cli(shared=False)
        self.assertEqual(report["ranked"], [])
        self.assertEqual(report["targets"][A]["evidence"][0]["reason"], "no_inventory")
        self.assertEqual(report["targets"][B]["release"], "no_snapshot")
        self.assertEqual(report["targets"][C]["release"], "no_row")
        self.assertFalse(report["targets"]["cat/success-1"]["evidence"])

    def test_no_execution_or_echo(self):
        marker = self.root / "executed"
        log = f"$(touch {marker})\nNo package 'private-word' found\n".encode()
        self.attempt(A, log + b"\xff\x1b[01;31m" + HEADER.encode())
        self.fixture(row(A, GLIB))
        with mock.patch("subprocess.Popen", side_effect=AssertionError), \
                mock.patch("os.system", side_effect=AssertionError), \
                mock.patch("socket.socket", side_effect=AssertionError):
            report = self.cli()
        self.assertFalse(marker.exists())
        for word in ("private-word", "touch", str(self.root), "src/x.c"):
            self.assertNotIn(word, json.dumps(report))
        self.assertEqual([f["reason"] for f in report["targets"][A]["evidence"]],
                         ["unmapped", "missing"])

    def rejected(self, **kwargs):
        err = io.StringIO()
        with contextlib.redirect_stderr(err), self.assertRaises(SystemExit) as code:
            self.cli(**kwargs)
        self.assertEqual(code.exception.code, 2)
        for value in (str(self.root), "secret", "Traceback"):
            self.assertNotIn(value, err.getvalue())

    def test_reject_invalid_metadata_and_links(self):
        self.fixture(row(A, GLIB))
        path = self.attempt(A, HEADER)
        for bad in ("secret", '{"packages":[],"packages":[]}', '{"packages":null}',
                    json.dumps(dict(target=B, packages=[])),
                    json.dumps(dict(packages=[dict(cpv=GLIB)] * 2))):
            (path / "installed.json").write_text(bad)
            self.rejected()
        (path / "installed.json").unlink()
        (path / "installed.json").symlink_to(self.shared)
        self.rejected()
        (path / "installed.json").unlink()
        (path / "status").write_text("secret")
        self.rejected()
        (path / "status").unlink()
        (path / "build.log").unlink()
        os.mkfifo(path / "build.log")
        self.rejected()
        (path / "build.log").unlink()
        (path / "build.log").symlink_to(self.shared)
        self.rejected()

    def test_reject_unsafe_batch(self):
        self.fixture(row(A, GLIB))
        self.rejected()
        path = self.attempt(A, MODULE)
        (self.root / "app-admin__fake-1").symlink_to(path, target_is_directory=True)
        self.rejected()
        (self.root / "app-admin__fake-1").unlink()
        self.attempt("cat/pkg-1;secret", MODULE)
        self.rejected()

    def test_parquet_pin_and_selected_batch_columns(self):
        # Exercise the optional reader contract without installing PyArrow.
        self.attempt(A, HEADER)
        index = self.root / "packages.parquet"
        index.write_bytes(b"test parquet")
        parquet = mock.MagicMock()
        batch = mock.MagicMock()
        columns = {key: mock.MagicMock() for key in gaps.COLUMNS}
        columns["cpv"].to_pylist.return_value = [B, A]
        for key, value in zip(gaps.COLUMNS, row(A, GLIB), strict=True):
            columns[key].__getitem__.return_value.as_py.return_value = value
        batch.column.side_effect = columns.__getitem__
        reader = parquet.ParquetFile.return_value
        reader.iter_batches.return_value = [batch]
        with mock.patch.dict("sys.modules", {"pyarrow": mock.Mock(parquet=parquet),
                                             "pyarrow.parquet": parquet}):
            self.rejected(packages=index)
            parquet.ParquetFile.assert_not_called()
            digest = hashlib.sha256(index.read_bytes()).hexdigest()
            with mock.patch.dict(gaps.DIGESTS, {"packages.parquet": digest}):
                report = self.cli(index)
        reader.iter_batches.assert_called_once_with(batch_size=64, columns=gaps.COLUMNS)
        self.assertEqual(list(report["targets"]), [A])
        self.assertEqual(report["ranked"][0]["cpv"], GLIB)
        columns["dependencies"].__getitem__.assert_called_once_with(1)

    def test_reject_indexes(self):
        self.attempt(A, MODULE)
        self.fixture(row(A, GLIB), row(A, GLIB))
        self.rejected()
        self.fixture(row(A, GLIB, tree="0" * 40))
        self.rejected()
        self.fixture(row(A, GLIB, GLIB))
        self.rejected()
        self.index.write_bytes(gzip.compress(b""))
        self.rejected()
        self.rejected(packages=self.shared)

    @unittest.skipUnless(PINNED, "requires a local pinned release index")
    def test_pinned_batch(self):
        # Synthetic failure logs and a small simulated inventory, real release rows.
        self.attempt(A, MODULE)
        self.attempt(B, HEADER)
        self.attempt(C, "Package 'gio-2.0', required by 'libgsf-1', not found")
        self.attempt("x11-plugins/wmcalc-0.7", "wm.c:2: fatal error: 'X11/Xlib.h' file not found")
        self.attempt("x11-plugins/wmweather-2.4.8", "No package 'x11' found")
        self.attempt("dev-lang/whitespace-0.4", "sh: dos2unix: command not found")
        for math in ("sci-libs/btf-1.2.6", "sci-libs/ldl-2.2.6-r1"):
            self.attempt(math, "a.c:3: fatal error: SuiteSparse_config.h: No such file or directory")
        self.attempt("app-admin/genromfs-0.5.7", MODULE)
        self.attempt("app-admin/fetchlog-1.6", "sh: pkg-config: command not found")
        multislots = {"app-emacs/elpy-1.35.0_p20240719": "Python.h",
                      "app-i18n/im-chooser-1.7.3": "gtk/gtk.h"}
        for t, header in multislots.items():
            self.attempt(t, f"a.c:2: fatal error: {header}: No such file or directory")
        no_x = "app-accessibility/brltty-6.9.1"
        self.attempt(no_x, "No package 'cairo-xlib' found")
        partial = "net-dns/resolvconf-symlink-0"
        self.attempt(partial, HEADER)
        report = self.cli(PINNED)
        self.assertEqual(report["revision"], "74401795299e7be1654b8dd0f72a8b41ab0f639e")
        self.assertEqual(report["sources_revision"], "d816a027f196fc4fa25e17e3fa50815deac0e394")
        self.assertEqual(report["pilot"], "gentoo-debug/recovery-20261230/w001/part-01")
        self.assertEqual([(r["cpv"], r["count"]) for r in report["ranked"]],
                         [(GLIB, 3), ("sci-libs/suitesparseconfig-5.4.0", 2), (X11, 2),
                          ("app-text/dos2unix-7.5.6", 1)])
        self.assertEqual(report["ranked"][0]["binpkgmd5"], "53d54e71361346ba1eb0fb1f9b9c97cf")
        self.assertEqual(report["targets"][C]["release"], "build_failed")
        self.assertEqual(report["targets"][partial]["release"], "incomplete_snapshot")
        self.assertEqual(report["targets"][no_x]["evidence"][0]["reason"], "use_disabled")
        for t in multislots:
            finding, = report["targets"][t]["evidence"]
            self.assertEqual(finding["reason"], "ambiguous")
            self.assertEqual(len(finding["candidates"]), 2)
        self.assertEqual(report["targets"]["app-admin/genromfs-0.5.7"]["absent_cpvs"], 303)


if __name__ == "__main__":
    unittest.main()
