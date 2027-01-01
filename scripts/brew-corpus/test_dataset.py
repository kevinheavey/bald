"""Run with python3 scripts/brew-corpus/test_dataset.py."""
from concurrent.futures import ThreadPoolExecutor
import gzip
import hashlib
import io
import json
from pathlib import Path
import subprocess
import tarfile
import tempfile
import unittest
from unittest.mock import patch
import urllib.error

import dataset
import inspect_dataset
import machine
import replay
from corpus_scan import KNOWN, no_address, scan
from corpus_store import fresh

LICENCE = b"Copyright someone. Permission is hereby granted.\n"


def macho(kind, body=b""):
    return machine.ARM64+b"\0\0\0\0"+kind.to_bytes(4, "little")+body


def library(*members):
    out = b"!<arch>\n"
    for name, data in members:
        long = name.encode()+b"\0"*(-len(name) % 8)
        size = len(long)+len(data)
        out += f"#1/{len(long)}".ljust(16).encode()+b"0".ljust(12)+b"0".ljust(6)*2+b"644".ljust(8)+str(size).ljust(10).encode()+b"`\n"+long+data+b"\n"*(size % 2)
    return out


class Machine(unittest.TestCase):
    def test_kinds(self):
        self.assertEqual(machine.kind_of(macho(1)), "object")
        self.assertEqual(machine.kind_of(macho(6)), "dylib")
        self.assertEqual(machine.kind_of(macho(2)), "program")
        self.assertEqual(machine.kind_of(b"_main\n"), "text")
        self.assertIsNone(machine.kind_of(b"\1\0"))
        self.assertEqual(machine.kind_of(library(("__.SYMDEF SORTED", b"\0\1\0"), ("a.o", macho(1)))), "library")
        self.assertIsNone(machine.kind_of(library(("a", macho(2)))))

    def test_only_a_plugins_host_may_be_a_program(self):
        kinds = dict(o="object", p="program", q="program", x=None).get
        plugin = ["-bundle", "-bundle_loader", "../host", "a.o"]
        # Apple's list of inputs has the host by its full path, too.
        self.assertTrue(machine.fit(dict(arguments=plugin, files={"a.o": "o", "../host": "p", "/b/host": "p"}), kinds))
        for arguments, files in ((plugin, {"../host": "p", "other": "q"}), (["../host"], {"../host": "p"}), (plugin, {"../host": "x"})):
            self.assertFalse(machine.fit(dict(arguments=arguments, files=files), kinds))

    def test_members_are_known_in_universal_files(self):
        part = library(("a.o", macho(1, b"x")))
        fat = b"\xca\xfe\xba\xbe"+(1).to_bytes(4, "big")+b"".join(n.to_bytes(4, "big") for n in (0x100000c, 0, 64, len(part), 0))
        self.assertIn(hashlib.sha256(macho(1, b"x")).hexdigest(), machine.digests(fat.ljust(64, b"\0")+part))

    def test_differences(self):
        self.assertEqual(machine.differences({"a": [("x", 1)], "b": 1}, {"a": [["x", 1]], "b": 2}), {"b": [1, 2]})

    def test_shown(self):
        self.assertEqual(replay.shown(["a", "b"], ["b"]), {"only before": ["a"], "only now": []})
        self.assertEqual(replay.shown(["a", "b"], ["b", "a"]), [["a", "b"], ["b", "a"]])
        self.assertEqual(replay.shown(1, None), [1, None])

    def test_moved(self):
        link = dict(cwd="/private/tmp/b", files={"a.o": "", "/opt/homebrew/lib/libz.dylib": "", "/private/tmp/b/list": ""},
                    arguments=["-L/opt/homebrew/lib", "-L/usr/lib", "-Lsub", "-o", "out", "-install_name", "/opt/homebrew/lib/libz.dylib", "a.o",
                               "/opt/homebrew/lib/libz.dylib", "-exported_symbols_list", "/private/tmp/b/list", "-map", "m", "-syslibroot", "/Library/Developer/SDK"])
        self.assertEqual(machine.moved(link, "/r"), [
            "-syslibroot", "/r", "-L/r/opt/homebrew/lib", "-L/usr/lib", "-Lsub", "-install_name", "/opt/homebrew/lib/libz.dylib", "a.o",
            "/r/opt/homebrew/lib/libz.dylib", "-exported_symbols_list", "/r/private/tmp/b/list", "-syslibroot", "/Library/Developer/SDK"])


class Publish(unittest.TestCase):
    """Captures of a small made-up formula, packed, checked and fetched."""

    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        root = Path(temp.name)
        for name, value in dict(ROOT=root).items():
            started = patch.object(dataset, name, value)
            started.start()
            self.addCleanup(started.stop)
        for name, value in dict(work=root/"work", pin=root/"none.json").items():
            started = patch.object(dataset.CORPUS, name, value)
            started.start()
            self.addCleanup(started.stop)
        for cached in (dataset.formulae_of, dataset.apple_files, dataset.problem_of):
            cached.cache_clear()
        self.root = root
        self.system = "/Library/Developer/CommandLineTools/SDKs/A.sdk/usr/lib/libSystem.tbd"
        self.theirs = macho(1, b"Apple's own"*200)

    def source(self, name, *files):
        data = io.BytesIO()
        with tarfile.open(fileobj=data, mode="w:gz") as tar:
            for path, text in files:
                info = tarfile.TarInfo(f"{name}-1/{path}")
                info.size = len(text)
                tar.addfile(info, io.BytesIO(text))
        info = dict(name=name, version="1", license="MIT", homepage="", ruby_source_path=f"Formula/{name}.rb", tap_git_head="0",
                    source=dict(url=f"https://example.org/{name}-1.tar.gz", checksum=hashlib.sha256(data.getvalue()).hexdigest()))
        path = dataset.source_path(info)
        path.parent.mkdir(exist_ok=True)
        path.write_bytes(data.getvalue())
        return info

    def capture(self, run, config, inputs, infos, uses=None, debug=1, arguments=("a.o", "-o", "a")):
        place = self.root/"captures"/str(run)/f"brew-corpus-links-{config}-some"
        (place/"units").mkdir(parents=True)
        files = {}
        for name, data in inputs.items():
            sha = hashlib.sha256(data).hexdigest()
            (place/"files"/sha[:2]).mkdir(parents=True, exist_ok=True)
            (place/"files"/sha[:2]/sha).write_bytes(data)
            files[name] = sha
        link = dict(id="1", cwd="/private/tmp/some-1", output="a", arguments=list(arguments), env={}, files=files, system=[[self.system, self.system]],
                    debug=debug, seconds=1, uses=uses or {}, apple=dict(bytes=1, filetype="EXECUTE"))
        tools = dict(macos="26", clt="1", ld="ld-1", clang="clang")
        (place/"units/some.json").write_text(json.dumps(dict(config=config, formula="some", version="1", tools=tools, links=[link], left_out=[], probes=0)))
        listed = {self.system: [1, "0"*64], **{f"/x/{n}": [1, f"{n:064}"] for n in range(1, 1100)}}
        members = [hashlib.sha256(self.theirs).hexdigest(), *(f"{n:064}" for n in range(200))]
        (place/"system.json.gz").write_bytes(gzip.compress(json.dumps(dict(files=listed, members=members)).encode()))
        snapshot = self.root/"captures"/str(run)/"brew-corpus-formulae"
        snapshot.mkdir(exist_ok=True)
        (snapshot/"formulae.json").write_text(json.dumps(infos))

    def publish(self):
        place = self.root/"dataset"
        place.mkdir(exist_ok=True)
        dataset.publish(place)
        return place

    def check(self, place):
        with patch.object(inspect_dataset, "domains", return_value={"ORG", "COM"}):
            inspect_dataset.check(place)

    def test_round_trip_and_growth(self):
        info = self.source("some", ("LICENSE", LICENCE), ("a.c", b"mail me@example.org"))
        self.capture(1, "release", {"a.o": macho(1, b"\0me@example.org\0")}, [info])
        place = self.publish()
        self.check(place)
        first = (place/"data/pack-00000.tar").read_bytes()
        self.capture(2, "debug", {"a.o": macho(1, b"__DWARF")}, [info])
        dataset.formulae_of.cache_clear()
        self.publish()
        self.check(place)
        self.assertEqual((place/"data/pack-00000.tar").read_bytes(), first)
        units = dataset.fetch(place=place)
        self.assertEqual([(unit["formula"], unit["config"]) for unit in units], [("some", "debug"), ("some", "release")])

    def test_plugins(self):
        info = self.source("some", ("LICENSE", LICENCE))
        inputs = {"a.o": macho(1), "host": macho(2)}
        self.capture(1, "release", inputs, [info])
        self.assertIn("not the plugin's host", dataset.chosen()[2][-1][-1])
        self.capture(2, "release", inputs, [info], arguments=("-bundle", "-bundle_loader", "host", "a.o", "-o", "a"))
        self.check(self.publish())
        with patch.object(machine, "hosts", return_value=set()), patch.object(inspect_dataset, "ProcessPoolExecutor", ThreadPoolExecutor), \
                patch("builtins.print") as shown, self.assertRaises(SystemExit):
            self.check(self.root/"dataset")
        self.assertIn("no plugin needs", str(shown.call_args_list))

    def test_what_may_not_be_published(self):
        info = self.source("some", ("LICENSE", LICENCE))
        for number, (inputs, reason) in enumerate((
                ({"a.o": macho(1, b"\0someone.else@mail.example.org\0")}, "address"),
                ({"a.o": macho(1, b"/private/tmp/s-a1/other-20261229-1-abc/x.c")}, "built from other"),
                ({"a.a": library(("a.o", self.theirs))}, "of Apple's"))):
            for name in ("captures", "dataset"):
                if (self.root/name).exists():
                    fresh(self.root/name).rmdir()
            self.capture(number+1, "release", inputs, [info, {**info, "name": "other"}])
            place = self.publish()
            with self.subTest(reason), patch("builtins.print") as shown:
                with self.assertRaises(SystemExit):
                    self.check(place)
                self.assertIn(reason, str(shown.call_args_list))

    def test_public_domain(self):
        free = dataset.licences.licence_is_free
        self.assertTrue(free("MIT AND LicenseRef-Homebrew-public-domain"))
        self.assertFalse(free("MIT AND LicenseRef-Homebrew-cannot-represent"))
        self.assertFalse(free("GPL-2.0-only AND LicenseRef-Homebrew-public-domain"))

    def test_flagged_text_is_shown(self):
        info = self.source("some", ("LICENSE", LICENCE))
        self.capture(1, "release", {"a.o": macho(1, b"before\0someone.else@mail.example.org\0after")}, [info])
        place = self.publish()
        with patch("builtins.print") as shown, self.assertRaises(SystemExit):
            self.check(place)
        self.assertRegex(str(shown.call_args_list), r"of some: .*before.*someone\.else@mail\.example\.org.*after")

    def test_text_in_several_literals(self):
        text = b"eyJhbGciOiJub25lIn0.eyJzdWIiOiJmdWJhciIsImlhdCI6MS4wMDB9."
        self.source("some", ("a.c", b'"eyJhbGciOiJub25lIn0" // {}\n "." \\\n  "eyJzdWIiOiJmdWJhciIsImlhdCI6MS4wMDB9" "."'))
        archive = next((dataset.ROOT/"sources").iterdir())
        self.assertEqual(inspect_dataset.in_source((archive, [text, b"eyJhbGciOiJub25lIn0.eyJvdGhlciI6MX0."])), {text})

    def test_addresses(self):
        domains = {"BT", "COM", "IN", "RS", "TH"}
        for text in (b"T.-T.@T.BT", b"some.one.@example.com", b"q@B.Vy", b"F@U.TH", b"L-C@L.CAL", b"ZQH@2.3.ZS", b"8-im8NE@8.in", b"Bm.c@m.WBm", b"m0M@Gz.RS", b"ffffNcL@ffff.mL", b"y..ya@yaKy.LyaZya", b"YQ@Pha.Rs", b"q.Yc@r.s.Yk", b"Y9@1.tgm", b"Y.-Y@-Yt.Yv", b"UlyqUcGEPwvyftUxszpizOkzihviUkzihvikxsOlyq@Chakra.Parser"):
            self.assertTrue(no_address(text, domains), text)
        for text in (b"some.one@example.com", b"F@UX.TH", b"me@x.com", b"some@x.th", b"me@x-y.com", b"ab@example.com", b"brew@Tahoe.local", b"bob@Example.Com", b"someone.else@example.nowhere", b"me@host.lan", b"Me1@x.com", b"some@x.y.example.com", b"UfhvihUhlnvlmvUkxsOlyq@Chakra.Parser"):
            self.assertFalse(no_address(text, domains), text)

    def test_code_of_others(self):
        info = self.source("some", ("LICENSE", LICENCE))
        inside = {"a.o": macho(1, b"/private/tmp/gcc-20261229-1-abc/x.c")}
        self.capture(1, "release", inside, [info, {**info, "name": "gcc", "license": "GPL-3.0-or-later"}])
        kept, _, left_out = dataset.chosen()
        self.assertEqual(kept, {})
        self.assertIn("built from gcc", left_out[-1][-1])

    def test_tokens(self):
        (self.root/"files").mkdir()
        (self.root/"files/a").write_bytes(b"\0_ZN5Highs_getStringOptionValueOfSomethingLong\0__highs_splayIiRZN13HighsGFkSolve11findNonzeroEiiE3\0ghs_"+b"a1B2"*9)
        found = {text for what, text, _ in scan(self.root/"files") if what == "token"}
        self.assertEqual({text for text in found if not KNOWN.fullmatch(text)}, {b"ghs_"+b"a1B2"*9})
        self.assertEqual(len(found), 3)

    def test_left_out(self):
        some, gpl = self.source("some", ("LICENSE", LICENCE)), self.source("copyleft", ("COPYING", LICENCE))
        gpl["license"] = "GPL-3.0-or-later"
        self.capture(1, "release", {"a.o": macho(1)}, [some, gpl], uses={"copyleft": "1"})
        self.assertIn("licence: GPL-3.0-or-later", dataset.chosen()[2][-1][3])
        self.capture(2, "debug", {"a.o": macho(1)}, [some, gpl], debug=0)
        dataset.problem_of.cache_clear()
        self.assertIn(("debug", "some", 1, "a debug build without debug information"), dataset.chosen()[2])
        self.assertEqual(dataset.chosen()[0], {})

    def test_addresses_of_sources(self):
        self.assertEqual(dataset.address("https://www.apache.org/dyn/closer.lua?path=apr/apr-1.7.6.tar.bz2"), "https://archive.apache.org/dist/apr/apr-1.7.6.tar.bz2")
        self.assertEqual(dataset.address("https://example.org/a?path=b"), "https://example.org/a?path=b")

    def test_a_formula_that_changed_during_a_run(self):
        info = self.source("some", ("LICENSE", LICENCE))
        self.capture(1, "release", {"a.o": macho(1)}, [{**info, "version": "0"}])
        self.assertIn("Homebrew described 0", dataset.chosen()[2][-1][-1])
        later = self.root/"captures/2/brew-corpus-formulae"
        later.mkdir(parents=True)
        (later/"formulae.json").write_text(json.dumps([info]))
        dataset.problem_of.cache_clear()
        self.assertIn(("release", "some"), dataset.chosen()[0])

    def test_failed_downloads(self):
        info = self.source("one", ("LICENSE", LICENCE))
        dataset.source_path(info).unlink()
        gone = urllib.error.HTTPError("https://example.org", 404, "not found", {}, None)
        with patch.object(dataset.time, "sleep"), patch.object(dataset.urllib.request, "urlopen", side_effect=gone):
            self.assertIn("404", dataset.fetch_source(info))
        slow = subprocess.CalledProcessError(28, "curl")
        with (patch.object(dataset.time, "sleep"), patch.object(dataset.urllib.request, "urlopen", side_effect=TimeoutError("slow")),
              patch.object(dataset.subprocess, "run", side_effect=slow), patch.dict(dataset.UNREACHED, clear=True)):
            self.assertIn("later", dataset.fetch_source(info))
            self.assertEqual(list(dataset.UNREACHED), ["one"])
            dataset.UNREACHED.update(two="", three="", four="")
            with patch.object(dataset, "chosen", return_value=({}, {}, [("config",), ("release", "one", 1, "one: (it may be there later)")])):
                with self.assertRaisesRegex(SystemExit, "too many"):
                    self.publish()

    def test_mirrors(self):
        info = self.source("one", ("LICENSE", LICENCE))
        path = dataset.source_path(info)
        data, asked = path.read_bytes(), []
        path.unlink()
        recipe = f'''  url "https://a.org/one.tar.gz"\n  mirror "https://b.org/one.tar.gz"\n  sha256 "{info["source"]["checksum"]}"\n  resource "x" do\n    mirror "https://c.org/x"\n'''

        def answer(request, timeout):
            asked.append(request.full_url)
            if "raw.githubusercontent.com" in request.full_url:
                return io.BytesIO(recipe.encode())
            if "b.org" in request.full_url:
                return io.BytesIO(data)
            raise urllib.error.HTTPError(request.full_url, 404, "not found", {}, None)
        with patch.object(dataset.time, "sleep"), patch.object(dataset.urllib.request, "urlopen", side_effect=answer), patch.object(dataset.subprocess, "run", side_effect=lambda words, **_: open(words[words.index("-o")+1], "wb").write(data) if words[-1] == "https://b.org/one.tar.gz" else None):
            self.assertEqual(dataset.mirrors(info), ["https://b.org/one.tar.gz"])
            self.assertIsNone(dataset.fetch_source(info))
        self.assertEqual(path.read_bytes(), data)
        self.assertEqual(dataset.address("https://download.savannah.gnu.org/releases/nmh/a.tar.gz"), "https://mirror.accum.se/mirror/gnu.org/savannah/nmh/a.tar.gz")

    def test_licence_text(self):
        self.assertIn("Permission", dataset.licence_text(self.source("one", ("LICENSES/MIT.txt", LICENCE))))
        self.assertIn("granted", dataset.licence_text(self.source("lua", ("src/lua.h", b"/* a */ int b; /* Permission is hereby granted */"))))
        self.assertIn("granted", dataset.licence_text(self.source("three", ("three-license.txt", LICENCE))))
        self.assertIsNone(dataset.licence_text(self.source("four", ("other-license.txt", LICENCE))))
        self.assertIsNone(dataset.licence_text(self.source("two", ("AUTHORS", b"someone"), ("license.c", b"int a;"))))


if __name__ == "__main__":
    unittest.main()
