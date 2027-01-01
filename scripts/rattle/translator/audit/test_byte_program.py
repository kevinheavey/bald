"""Guard the distinction between original Cargo inputs and staged byte views."""
import json
from pathlib import Path
import struct
import tempfile
import unittest
from unittest.mock import patch

import byte_links
import byte_clients
from byte_program import TARGET, redirect, tree_hash, verify_build


class CargoRedirect(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        root = Path(tmp.name)
        self.views, self.old, self.used = root / "views", root / "old", root / "used"
        self.old.mkdir()
        self.used.mkdir()
        self.new = self.views / "wire" / "src"
        self.new.mkdir(parents=True)
        (self.old / "lib.rs").write_text("pub struct Wire;")
        (self.new / "lib.rs").write_text("pub struct View;")
        self.unit = dict(features=["alloc"], original_sha256=tree_hash(self.old),
                         projection=dict(original=str(self.old), source="src", projected_sha256=tree_hash(self.new.parent)))
        (self.views / "units.json").write_text(json.dumps({"units": {"wire": self.unit}}))
        self.command = ["rustc", "--target", TARGET, "--crate-name", "wire", "--crate-type", "lib",
                        "--cfg", 'feature="alloc"', str(self.old / "lib.rs")]

    def test_only_one_target_source_is_redirected(self):
        original = self.command.copy()
        redirect(self.views, self.used, self.command)
        self.assertEqual(original[:-1], self.command[:-2])
        self.assertEqual(self.command[-2:], [str(self.new / "lib.rs"), f"--remap-path-prefix={self.new}={self.old}"])
        with self.assertRaises(FileExistsError):
            redirect(self.views, self.used, original)

    def test_no_host_or_unselected_edits(self):
        for args in (self.command[3:], ["rustc", "-vV"], self.command[:4] + ["other"] + self.command[5:]):
            before = args.copy()
            redirect(self.views, self.used, args)
            self.assertEqual(before, args)
        self.assertEqual(list(self.used.iterdir()), [])

    def test_test_crate_needs_separate_receipt_and_opt_in(self):
        command = self.command[:5] + ["--test"] + self.command[7:]
        # Opt-in alone cannot authorize a pass over release-only sources.
        with self.assertRaises(ValueError):
            redirect(self.views, self.used, command, tests=True)
        (self.views / "units.json").write_text(json.dumps({"units": {"wire": self.unit}, "test_configurations": ["wire"]}))
        with self.assertRaises(ValueError):
            redirect(self.views, self.used, command)
        with self.assertRaises(ValueError):
            redirect(self.views, self.used, [*self.command, "--test"], tests=True)
        redirect(self.views, self.used, command, tests=True)
        redirect(self.views, self.used, self.command, tests=True)
        self.assertEqual({p.name for p in self.used.iterdir()}, {"wire", "wire.test"})
        self.assertEqual(command[-2:], self.command[-2:])

    def test_refuse_different_source_or_features(self):
        for args in (self.command[:-1] + [str(self.new / "lib.rs")],
                     self.command + ['--cfg=feature="std"'], self.command + ['--cfg', 'feature = "extra"'],
                     self.command + ["--crate-type=bin"], self.command + ["--cfg"],
                     self.command[:-2] + ['feature="std"', self.command[-1]]):
            with self.assertRaises(ValueError):
                redirect(self.views, self.used, args)
        (self.new / "lib.rs").write_text("pub struct Drift;")
        with self.assertRaises(ValueError):
            redirect(self.views, self.used, self.command)
        self.assertEqual(list(self.used.iterdir()), [])

    def test_joined_flags_keep_the_same_selection(self):
        args = ["rustc", f"--target={TARGET}", "--crate-name=wire", "--crate-type=lib",
                '--cfg=feature="alloc"', self.command[-1]]
        redirect(self.views, self.used, args)
        self.assertEqual(Path(args[-2]), self.new / "lib.rs")
        self.assertEqual((self.used / "wire").read_text().strip(), self.unit["projection"]["projected_sha256"])

    def test_refuse_missing_duplicate_or_stale_binary(self):
        target = self.used / "cargo"
        output = target / TARGET / "release" / "bald"
        output.parent.mkdir(parents=True)
        output.write_bytes(b"image")
        units = {"bald": dict(package_id="bald", features=[], original_sha256=tree_hash(self.old))}
        item = dict(reason="compiler-artifact", target=dict(kind=["bin"], name="bald", src_path=str(self.old / "main.rs")),
                    executable=str(output), filenames=[str(output)], features=[], fresh=False, package_id="bald",
                    profile=dict(debug_assertions=False, overflow_checks=False, test=False, opt_level="3"))
        log = target / "artifacts"
        done = dict(reason="build-finished", success=True)
        for rows in ([], [item, item, done], [dict(item, fresh=True), done], [dict(item, features=["test"]), done],
                     [item], [item, dict(done, success=False)], [done, item]):
            log.write_text("\n".join(map(json.dumps, rows)))
            with self.assertRaises(ValueError):
                verify_build(target, log, units, False)
        log.write_text("\n".join(map(json.dumps, [item, done])))
        with patch("builtins.print"):
            self.assertEqual(verify_build(target, log, units, False), output)
        output.write_bytes(b"")
        with self.assertRaises(ValueError):
            verify_build(target, log, units, False)


class CargoClients(unittest.TestCase):
    def test_edges_check_renames_features_and_package_ids(self):
        library = dict(pkg_id="bytes@1", mode="build", platform=TARGET, target=dict(kind=["lib"]), features=["alloc"])
        edge = dict(extern_crate_name="bytes", index=0)
        expected = byte_clients.edges([library], dict(dependencies=[edge]))
        reordered = dict(dependencies=[dict(edge, index=1)])
        self.assertEqual(expected, byte_clients.edges([{}, library], reordered))
        for changed in [dict(features=[]), dict(pkg_id="bytes@2"), dict(platform=None)]:
            self.assertNotEqual(expected, byte_clients.edges([{}, dict(library, **changed)], reordered))
        self.assertNotEqual(expected, byte_clients.edges([library], dict(dependencies=[dict(edge, extern_crate_name="other")])))
        with self.assertRaises(ValueError):
            byte_clients.edges([library], dict(dependencies=[edge, edge]))
        for invalid in [-1, 1, False]:
            with self.assertRaises(ValueError):
                byte_clients.edges([library], dict(dependencies=[dict(edge, index=invalid)]))

    def test_integration_binaries_must_match_the_selected_target(self):
        with tempfile.TemporaryDirectory() as tmp, patch.object(byte_clients, "CASES", {"requests": 2}):
            root = Path(tmp)
            output = root / TARGET / "release"
            output.mkdir(parents=True)
            binary = output / "requests"
            binary.write_bytes(b"compiled test")
            tests = root / "tests"
            tests.mkdir()
            source = tests / "requests.rs"
            source.write_text("#[test] fn check() {}")
            selected = dict(package_id="input@1", features=[], kind=["test"],
                            src_path=str(source), sha256=tree_hash(tests))
            artifact = dict(reason="compiler-artifact", fresh=False, package_id="input@1", features=[],
                            target=dict(name="requests", kind=["test"], src_path=str(source)),
                            executable=str(binary), filenames=[str(binary)],
                            profile=dict(test=True, opt_level="3", debug_assertions=False, overflow_checks=False))
            done = dict(reason="build-finished", success=True)

            def collect(*messages):
                log = root / "artifacts"
                log.write_text("\n".join(map(json.dumps, messages)))
                return byte_clients.artifacts(log, root, {"requests.test": selected})

            self.assertEqual(collect(artifact, done), {"requests": binary})
            for changed in [dict(fresh=True), dict(package_id="other@1"), dict(executable=str(source)),
                            dict(features=["std"]), dict(target=dict(artifact["target"], kind=["lib"]))]:
                with self.assertRaises(ValueError):
                    collect(dict(artifact, **changed), done)
            for messages in [(artifact,), (artifact, artifact, done), (artifact, dict(done, success=False), done)]:
                with self.assertRaises(ValueError):
                    collect(*messages)
            binary.unlink()
            binary.symlink_to(source)
            with self.assertRaises(ValueError):
                collect(artifact, done)

    def test_ordinal_cases_compare_fingerprints_and_drop_only_timings(self):
        rows = [
            dict(case=f"{name}-{kind}-{width}", records=count, iterations=n, ns=1, fingerprint=0)
            for name, count, n in [("empty", 0, 10000), ("single", 1, 10000), ("small", 32, 1000), ("medium", 16384, 20)]
            for kind in ["explicit", "mixed", "implicit"] for width in [16, 256]
        ]

        def results(items):
            return byte_clients.check_bench("\n".join("BENCH " + json.dumps(v) for v in items))

        self.assertEqual(results(rows), results([dict(v, ns=10) for v in reversed(rows)]))
        self.assertNotEqual(results(rows), results([dict(rows[0], fingerprint=1)] + rows[1:]))
        for bad in [rows[:-1], rows + rows[:1], [dict(rows[0], iterations=1)] + rows[1:],
                    [dict(rows[0], fingerprint=-1)] + rows[1:]]:
            with self.assertRaises(ValueError):
                results(bad)


class LinkComparisons(unittest.TestCase):
    def test_wrong_category_is_not_the_expected_error(self):
        for key, category in [("ld.bfd/brace", b"invalid-input"), ("ld.lld/cpp/hex-text", b"invalid-invocation"),
                              ("coff/roots/missing", b"symbol-resolution"),
                              ("ld.lld/byte-nodes/require/quoted/missing", b"symbol-resolution")]:
            error = b"bald: error[" + category + b"]: invalid declaration"
            byte_links.verify_error(key, error)
            for other in [b"bad input", error.replace(b"error", b"warning"), error.replace(category, b"other")]:
                with self.assertRaises(ValueError):
                    byte_links.verify_error(key, other)

    def test_version_tables_preserve_raw_spelling_and_provider_identity(self):
        raw = b'"V_\xff"'
        replacement = b'"V_\xef\xbf\xbd"'
        header = b"  0x0000: File: test.so  Cnt: 2\n"
        first = b"  0x0010:   Name: " + raw + b"  Flags: none  Version: 2\n"
        second = b"  0x0020:   Name: " + replacement + b"  Flags: none  Version: 3\n"
        table = header + first + second
        byte_links.version_names(table, [raw, replacement], b"test.so")
        byte_links.version_names(first + second, [raw, replacement])
        for other in [table + first, table.replace(raw, replacement), table.replace(raw, b"V_\xff"),
                      header + table, first + second, table.replace(b"test.so", b"other.so")]:
            with self.assertRaises(ValueError):
                byte_links.version_names(other, [raw, replacement], b"test.so")
        with self.assertRaises(ValueError):
            byte_links.version_names(table, [raw, replacement])

    def test_raw_export_member_and_rva_are_checked_independently(self):
        images = {"sample.dll": b"MZ", "sample.lib": b"!<arch>\n"}
        dll = b"Export {\n  Ordinal: 7\n  Name: alias_\xff\n  RVA: 0x1002\n}\n"
        library = b"file.dll:\n__imp_alias_\xff\nalias_\xff\n"

        def inspect(a, b):
            from subprocess import CompletedProcess
            result = [CompletedProcess([], 0, stdout=data) for data in (a, b)]
            with patch.object(byte_links.subprocess, "run", side_effect=result):
                byte_links.coff_names(images, [(7, b"alias_\xff", 0x1002)], [b"alias_\xff"])

        inspect(dll, library)
        for changed in [dll.replace(b"7", b"3"), dll.replace(b"\xff", b"\xfe"), dll.replace(b"1002", b"1001"), dll + dll]:
            with self.assertRaises(ValueError):
                inspect(changed, library)
        for changed in [library.replace(b"\xff", b"\xef\xbf\xbd"), b"", library + library]:
            with self.assertRaises(ValueError):
                inspect(dll, changed)

    def test_dynamic_names_keep_default_versions_and_raw_bytes(self):
        header = b"Symbol table '.dynsym' contains 3 entries:\n"
        empty = b"  0: 0000 0 NOTYPE LOCAL DEFAULT UND\n"
        first = b"  1: 0010 4 FUNC GLOBAL DEFAULT 1 raw_\xff@@V\n"
        second = b"  2: 0020 4 FUNC GLOBAL DEFAULT 1 alpha_*@@V\n"
        table = header + empty + first + second
        names = [b"alpha_*@@V", b"raw_\xff@@V"]
        byte_links.exported_symbols(table, names)
        for bad in [table.replace(b"@@V", b"@V"), table.replace(b"\xff", b"\xef\xbf\xbd"),
                    table.replace(b"alpha_*", b"raw_\xff"), header + empty + second, table + second]:
            with self.assertRaises(ValueError):
                byte_links.exported_symbols(bad, names)
        with self.assertRaises(ValueError):
            byte_links.exported_symbols(b"", [])

    def test_imports_preserve_raw_names_and_import_by_ordinal(self):
        header = b"Format: COFF-x86-64\n"
        module = b"Import {\n  Name: sample.dll\n"
        first = b"  Symbol: alias_\xff (4)\n"
        second = b"  Symbol:  (2)\n"
        table = header + module + first + second + b"}\n"
        imports = [(b"alias_\xff", 4), (b"", 2)]
        byte_links.check_imports(header, [])
        byte_links.check_imports(table, imports)
        for bad in [header, table.replace(b"\xff", b"\xef\xbf\xbd"), table.replace(b" (2)", b" beta (2)"),
                    table.replace(b"(4)", b"(3)"), table.replace(b"sample", b"other"), table + second,
                    table.replace(first + second, second + first), table + module + b"}\n"]:
            with self.assertRaises(ValueError):
                byte_links.check_imports(bad, imports)
        for bad in [b"", header + module + b"}\n", header + second]:
            with self.assertRaises(ValueError):
                byte_links.check_imports(bad, [])

    def test_pe_names_can_share_bytes_but_must_stay_inside_the_table(self):
        pe, section, records = 64, 88, 128
        strings = records + 3 * 18
        name = b"prefix.debug_\xff_end"
        image = bytearray(strings + 5 + len(name))
        struct.pack_into("<I", image, 0x3c, pe)
        struct.pack_into("<4s2xH4xIIH", image, pe, b"PE\0\0", 1, records, 3, 0)
        image[section:section + 3] = b"/10"
        image[records + 4] = 4
        image[records + 17] = 1  # The auxiliary record must be skipped.
        image[records + 36 + 4] = 10
        struct.pack_into("<I", image, strings, len(image) - strings)
        image[strings + 4:-1] = name
        self.assertEqual(byte_links.long_names(bytes(image)), ({name[6:]: 10}, {name: 4, name[6:]: 10}))
        for index, change in ((records + 4, 3), (section + 1, ord("9")), (strings, 255), (-1, 65),
                              (records + 36 + 17, 1)):
            bad = image.copy()
            bad[index] = change
            with self.subTest(index=index), self.assertRaises(ValueError):
                byte_links.long_names(bytes(bad))

    def test_cannot_compare_an_executable_to_itself(self):
        with tempfile.TemporaryDirectory() as tmp:
            image = Path(tmp) / "bald"
            image.write_bytes(b"executable")
            alias = image.with_name("alias")
            alias.hardlink_to(image)
            with self.assertRaises(ValueError):
                byte_links.compare(image, alias)

    def test_reject_changed_result_in_either_execution(self):
        before = (0, b"output", b"warning", {"a": b"image", "a.lib": b"archive"})
        for field, change in enumerate((1, b"other output", b"other warning", {"a": b"image"})):
            after = before[:field] + (change,) + before[field + 1:]
            for index in [1, 2, 3]:
                runs = [before] * 4
                runs[index] = after
                with patch.object(byte_links, "run", side_effect=runs), self.assertRaises(ValueError):
                    byte_links.check(("original", "projected"), None, "trial", [], {}, True)

    def test_reject_matching_fatal_errors_or_missing_outputs(self):
        for outcome in ((0, b"", b"", {}), (1, b"", b"bad option", {})):
            with patch.object(byte_links, "run", return_value=outcome), self.assertRaises((RuntimeError, ValueError)):
                byte_links.check(("original", "projected"), None, "trial", [], {}, True)

    def test_reject_matching_partial_files_on_diagnostic(self):
        outcome = (1, b"", b"bald: error[invalid-input]: missing brace", {"out.so": b"partial"})
        with patch.object(byte_links, "run", return_value=outcome), self.assertRaisesRegex(ValueError, "out.so"):
            byte_links.check(("original", "projected"), None, "ld.bfd/brace", [], {}, False)
