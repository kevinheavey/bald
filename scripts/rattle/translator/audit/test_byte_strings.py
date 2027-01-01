"""Keep the byte audit sensitive to diagnostics, source drift and partial providers."""
from hashlib import sha256
import json
import signal
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

import byte_strings as audit
import byte_family


class ByteAudit(unittest.TestCase):
    def test_slice_copy_evidence_covers_both_configurations(self):
        old, new = {}, dict(exact_slice_copies=3)
        for row in (old, new):
            audit.check_slice_copies(dict(details=row, checks=[row, row]))
        for checks in ([new], [old, new], [new, old], [old, old], [new, dict(exact_slice_copies=2)]):
            with self.assertRaisesRegex(ValueError, "exact slice copy"):
                audit.check_slice_copies(dict(details=new, checks=checks))

    def test_focused_control_checks_the_requested_clients_and_imports(self):
        record = dict(target=audit.TARGET, cases={"symbols": dict(libraries=["pattern", "bstr"])},
                      units=dict(bstr={}, memchr={}, pattern={}))
        output = self.folder / "reference.json"
        with patch.object(audit.subprocess, "run") as run:
            output.write_text(json.dumps(record))
            self.assertEqual(audit.checked_reference(self.folder, clients=["symbols"]), record)
            self.assertIn(audit.CLIENT_TEST, run.call_args.args[0])
            env = run.call_args.kwargs["env"]
            self.assertEqual(env["BALD_BYTE_CLIENTS"], str(self.folder))
            self.assertEqual(json.loads(env["BALD_BYTE_CASES"]), ["symbols"])
            for bad in (["symbols", "symbols"], ["symbols", audit.DIRECT[0]]):
                self.assertRaisesRegex(ValueError, "distinct application", audit.checked_reference, self.folder,
                                       clients=bad)
            self.assertEqual(run.call_count, 1)
            for bad in (dict(record, cases={"other": dict(libraries=["pattern"])}),
                        dict(record, units=dict(bstr={}, memchr={})),
                        dict(record, units=dict(bstr={}, pattern={})),
                        dict(record, cases={"symbols": dict(libraries=["bstr"])})):
                output.write_text(json.dumps(bad))
                with self.assertRaisesRegex(ValueError, "requested application"):
                    audit.checked_reference(self.folder, clients=["symbols"])

    def test_direct_reference_has_no_reduced_or_unrelated_inputs(self):
        cases = {name: dict(libraries=["bstr"]) for name in audit.DIRECT}
        record = dict(target=audit.TARGET, cases=cases, units=dict(bstr={}, memchr={}))
        output = self.folder / "reference.json"
        with patch.object(audit.subprocess, "run") as run:
            output.write_text(json.dumps(record))
            self.assertEqual(audit.checked_reference(self.folder, direct=True), record)
            self.assertIn(audit.DIRECT_TEST, run.call_args.args[0])
            self.assertEqual(run.call_args.kwargs["env"]["BALD_BYTE_DIRECT"], str(self.folder))
            for bad in (dict(record, cases={"byte_owners": cases["byte_owners"]}),
                        dict(record, units=dict(bstr={})),
                        dict(record, cases=dict(cases, byte_owners=dict(libraries=["other"])))):
                output.write_text(json.dumps(bad))
                with self.assertRaisesRegex(ValueError, "all direct drivers"):
                    audit.checked_reference(self.folder, direct=True)

    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.folder = Path(tmp.name)

    def test_family(self):
        deps = {"bstr": [], "other": [], "lib": ["bstr"], "downstream": ["lib"], "user": ["bstr"],
                "mixed": ["other", "lib"], "app": ["downstream", "mixed", "user"]}
        affected, selected, roots = byte_family.cohort(deps, {"other"})
        self.assertEqual(affected, set(deps) - {"other"})
        self.assertEqual(selected, {"bstr", "lib", "downstream", "user"})
        self.assertEqual(roots, {"downstream", "user"})
        self.assertEqual(byte_family.request_roots(deps, selected | {"mixed"}), {"downstream", "user", "mixed"})
        self.assertEqual(byte_family.request_roots(deps, {"bstr", "other", "app"}), {"app"})
        self.assertRaises(ValueError, byte_family.request_roots, deps, {"missing"})
        self.assertRaises(ValueError, byte_family.request_roots, dict(deps, app=["missing"]), {"app"})
        self.assertRaises(ValueError, byte_family.request_roots, dict(deps, app=["app"]), {"app"})
        self.assertRaises(ValueError, byte_family.cohort, deps, {"missing"})
        self.assertRaises(ValueError, byte_family.cohort, dict(deps, orphan=["missing"]), {"other"})

    def test_family_failures_follow_the_checked_dependency_edges(self):
        def library(name, *deps, kind="experimental", blockers=(), waiting=()):
            eligible = not (blockers or waiting)
            return dict(dependencies=deps, eligible=eligible, classification=kind,
                        label=f"//{name}" if eligible else None, blockers=blockers, blocked_by=waiting)

        graph = {
            "buffer": library("buffer"),
            "binding": library("binding", kind="partial bindings"),
            "reader": library("reader", "buffer", "binding"),
            "platform": library("platform", blockers=["unknown platform"]),
            "client": library("client", "reader", "platform", waiting=["platform"]),
        }
        stages, causes = byte_family.evidence(graph, None)
        self.assertEqual(stages["reader"], "generated without MIR evidence")
        self.assertEqual(stages["client"], "blocked before generation")
        self.assertEqual(causes["client"], {"platform"})
        failures = {
            "buffer": dict(stage="mir", label="//buffer", diagnostic=["message"]),
            "binding": dict(stage="partial bindings", label="//binding", mir=True),
            "reader": dict(stage="blocked", dependencies=["buffer"]),
        }
        stages, causes = byte_family.evidence(graph, failures)
        self.assertEqual(stages["buffer"], "MIR failure")
        self.assertEqual(stages["binding"], "partial bindings")
        self.assertEqual(stages["reader"], "blocked before MIR")
        self.assertEqual(causes["client"], {"buffer", "platform"})
        ok = {"stage": "passed MIR"}
        passed = dict(failures, reader=ok, buffer=ok)
        self.assertEqual(byte_family.evidence(graph, passed)[0]["reader"], "passed MIR")
        for invalid in [dict(failures, reader=ok), dict(failures, binding=ok),
                        dict(passed, buffer={"stage": "interface", "label": "//other"}),
                        dict(passed, binding=dict(failures["binding"], mir=False)),
                        dict(passed, client=ok), {}, dict(passed, reader=failures["reader"])]:
            with self.assertRaises(ValueError):
                byte_family.evidence(graph, invalid)
        for changed in [library("extra", "missing"), library("extra", "client"),
                        library("extra", "buffer", waiting=["buffer"])]:
            with self.assertRaises(ValueError):
                byte_family.evidence(dict(graph, extra=changed), None)

    def test_reference(self):
        (self.folder / "fixtures").mkdir()
        contents = {"source": b"fn main(){}", "client": b"fn main() { }", "stdout": b"x\xff\n", "stderr": b"!\n"}
        fields = {k: sha256(v).hexdigest() for k, v in contents.items()}
        files = {"source": "fixtures/bytes.rs", "client": "bytes.rs", "stdout": "bytes.out", "stderr": "bytes.err"}
        for field, path in files.items():
            (self.folder / path).write_bytes(contents[field])
        with patch.object(audit, "ROOT", self.folder):
            def read(rows=1):
                return audit.client(self.folder, "bytes", dict(fields, rows=rows, warnings=1))
            self.assertEqual(read(), contents)
            self.assertRaisesRegex(ValueError, "coverage", read, 2)
            for field, path in files.items():
                (self.folder / path).write_bytes(contents[field] + b" ")
                self.assertRaisesRegex(ValueError, "changed bytes " + field, read)
                (self.folder / path).write_bytes(contents[field])

    def test_execution(self):
        program = self.folder / "program"
        program.write_text("#!/bin/sh\nprintf 'out\\n'\nprintf 'err\\n' >&2\n")
        program.chmod(0o700)
        streams = {"stdout": b"out\n", "stderr": b"err\n"}
        audit.execute(program, streams, "example")
        for stream in streams:
            self.assertRaisesRegex(ValueError, stream, audit.execute, program, {**streams, stream: b""}, "example")
        program.write_text(program.read_text() + "exit 1\n")
        self.assertRaises(subprocess.CalledProcessError, audit.execute, program, streams, "example")

    def test_panic(self):
        message = b'assertion failed: name == *word\n'
        def accepted(stderr, code=-signal.SIGILL, stdout=b""):
            result = subprocess.CompletedProcess([], code, stdout, stderr)
            return audit.panic_payload(result, message)
        for header in (b"panicked: ", b"panicked at client.rs:15:7:\n"):
            full = header + message
            self.assertTrue(accepted(full))
            self.assertTrue(accepted(full, -signal.SIGABRT))
            self.assertFalse(accepted(full, 101))
            self.assertFalse(accepted(full, 0))
            self.assertFalse(accepted(full, stdout=b"returned"))
            self.assertFalse(accepted(header + b"index out of bounds\n"))
            self.assertFalse(accepted(full.replace(b"*word", b"&(*word)")))
            self.assertFalse(accepted(full + b"extra"))
        self.assertFalse(accepted(message))
        self.assertFalse(accepted(b"panicked at " + message))

    def test_library_and_hosted_runtime_are_separate(self):
        def runtime(folder, label, source, logged, *, dependencies):
            self.assertEqual((label, logged, dependencies), ("//wire", False, ["//other"]))
            (folder / "src").mkdir()
            (folder / "src/main.rs").write_bytes(source)
            return self.folder

        exe = self.folder / "queries"
        exe.write_bytes(b"hosted")
        source = b"fn main() {}"
        marker = exe.with_suffix(".unproved")
        marker.write_bytes(exe.read_bytes())
        dep = ["//wire", "//other"]
        error = "ERROR: Checking the theorem of //wire:wire failed: (Exit 1): executing RattleTheorem command\nfound 1 error"
        with (patch.object(audit.research, "bazel") as build, patch.object(audit.cpu, "translated", side_effect=runtime),
              patch("builtins.print")):
            def client(name, code, message):
                build.return_value = subprocess.CompletedProcess([], code, stderr=message)
                return audit.checked_client(self.folder / name, "main", source, dep)
            self.assertEqual(client("accepted", 0, ""), exe)
            self.assertEqual(client("rejected", 1, error), exe)
            self.assertRaises(RuntimeError, client, "incomplete", 1, "lost dependency")
            self.assertRaises(RuntimeError, client, "infra", 1, "error: out of memory")
            exe.with_suffix(".verdict").touch()
            self.assertRaisesRegex(RuntimeError, "runtime marker", client, "stale", 0, "")
            exe.with_suffix(".verdict").unlink()
            marker.write_bytes(b"other")
            self.assertRaisesRegex(RuntimeError, "runtime marker", client, "tampered", 1, error)

    def test_independent_library_checks_precede_driver_compilation(self):
        labels = {"bstr": "//bytes", "reader": "//reader", "other": "//other"}
        graph = dict(labels=labels, clients={"reader": {}})
        source = dict(client=b"fn main() {}")
        cases = {k: dict(libraries=["reader", "other"]) for k in ["one", "two"]}
        seen = []

        def check(folder, label, name, role):
            seen.append((label, role))

        def rejected(folder, name, contents, libraries):
            self.assertEqual(libraries, ["//reader", "//other"])
            seen.append((name, "driver"))
            raise ValueError("rejected runtime")

        with (patch.object(audit, "WORKSPACE", self.folder), patch.object(audit, "package", return_value=self.folder),
              patch.object(audit, "checked_reference", return_value=dict(cases=cases)),
              patch.object(audit, "client", return_value=source), patch.object(audit, "inputs", return_value=graph),
              patch.object(audit, "strict_library", side_effect=check),
              patch.object(audit, "checked_client", side_effect=rejected), patch("builtins.print")):
            with self.assertRaisesRegex(RuntimeError, "failed byte comparisons: one, two"):
                audit.compare(self.folder, list(cases), keep_going=True)
        self.assertEqual(seen, [("//bytes", "provider"), ("//reader", "consumer"),
                                ("one", "driver"), ("two", "driver")])

    def test_failed_case_does_not_supply_a_result_to_a_sibling(self):
        cases = ["bad", "good"]
        results = [ValueError("missing MIR"), None]
        with (patch.object(audit, "checked_reference", return_value=dict(cases=cases)),
              patch.object(audit, "comparison", side_effect=results) as compare, patch("builtins.print") as report):
            with self.assertRaisesRegex(RuntimeError, "failed byte comparisons: bad$"):
                audit.compare(self.folder, cases, keep_going=True)
            self.assertEqual([c.args[3] for c in compare.call_args_list], cases)
            self.assertEqual(json.loads(report.call_args.args[0]), dict(case="bad", comparison_error="missing MIR"))
            compare.reset_mock()
            compare.side_effect = results
            self.assertRaisesRegex(ValueError, "missing MIR", audit.compare, self.folder, cases)
            self.assertEqual(compare.call_count, 1)

    def test_strict_inputs_cannot_change_during_the_build(self):
        source = self.folder / "lib.rs"
        source.write_text("pub fn selected() {}")

        def change(*args, **kwargs):
            source.write_text("pub fn other() {}")
            return subprocess.CompletedProcess([], 0, stderr="")

        with patch.object(audit.research, "bazel", side_effect=change):
            self.assertRaisesRegex(RuntimeError, "changed during theorem", audit.strict_library,
                                   self.folder, "//reader", "reader", "consumer")

    def test_closed_derives(self):
        src = self.folder / "src"
        src.mkdir()
        original = b"#[derive(Debug)]\n" * 3
        file = src / "lib.rs"
        file.write_bytes(original.replace(b"#[derive(Debug)]", b" " * 16))
        reduced = audit.tree_hash(src)
        file.write_bytes(original)
        digest = audit.tree_hash(src)
        candidates = [dict(source="lib.rs", start=i, end=i + 16, reason="standalone Debug derive",
                           owners=["bstr:<T as core::fmt::Debug>::fmt"]) for i in [0, 17, 34]]
        rec = dict(package_id="one", features=["std"], original_sha256=digest, decision="application subset",
                   candidates=candidates)
        app = dict(libraries={"bstr": rec})
        change = dict(rule="closed application", application="bald", source_sha256=digest, reduced_sha256=reduced)
        entry = dict(package_id="one", features=["std"], transformations=[change])
        self.assertEqual(len(audit.checked_subset("bstr", entry, src, app)), 3)
        self.assertRaises(ValueError, audit.checked_subset, "bstr", entry, src, None)
        self.assertRaises(ValueError, audit.checked_subset, "bstr", dict(entry, transformations=[]), src, app)
        for mutation in [dict(start=1), dict(end=17), dict(reason="method"), dict(source="../other.rs"),
                         dict(owners=[]), dict(owners=["bstr:copy"])]:
            changed = dict(rec, candidates=[dict(candidates[0], **mutation), *candidates[1:]])
            self.assertRaises(ValueError, audit.checked_subset, "bstr", entry, src, dict(libraries={"bstr": changed}))
        change["reduced_sha256"] = digest
        self.assertRaises(ValueError, audit.checked_subset, "bstr", entry, src, app)
        self.assertEqual(file.read_bytes(), original)

    def test_layout_validation_is_independent_of_unused_item_validation(self):
        src = self.folder / "layout"
        src.mkdir()
        (src / "lib.rs").write_text("struct Record(u8);")
        digest = audit.tree_hash(src)
        identity = dict(package_id="one", features=["std"])
        change = dict(rule="closed application", application="bald", source_sha256=digest, reduced_sha256="0" * 64)
        entry = dict(**identity, transformations=[change])
        layout = dict(rule="checked record", scope="selected application only")
        record = dict(**identity, decision="rejected", original_sha256=digest, layout=layout,
                      layout_validated=True, candidates=[dict(reason="unused")])

        def check(rec, valid=True, name="consumer", edits=entry):
            return audit.checked_subset(name, edits, src, dict(validated=valid, libraries={name: rec}))

        only = ["layout (checked record)"]
        self.assertEqual(check(record), only)
        self.assertEqual(check(dict(record, decision="unchanged", candidates=[])), only)
        self.assertEqual(check(dict(record, decision="application subset")), [*only, "unused"])
        for patch in [dict(layout_validated=False), dict(layout_validated=1), dict(layout=None),
                      dict(layout=dict(layout, scope="other")), dict(layout={}), dict(original_sha256="different"),
                      dict(decision="application subset", candidates=[]), dict(decision="unknown")]:
            self.assertRaises(ValueError, check, dict(record, **patch))
        self.assertRaises(ValueError, check, record, False)
        self.assertRaises(ValueError, check, record, edits=dict(entry, transformations=[]))
        for name in ("bstr", "memchr"):
            self.assertRaises(ValueError, check, record, name=name)

    def test_bindings(self):
        manifest = dict(original_sha256="source", features=["x"], package_id="one", target=audit.TARGET,
                        crate="wire", declarations={"read": {}})
        (self.folder / "foreign-bindings.json").write_text(json.dumps(manifest))
        label = "//wire"
        kind = "native declarations"
        entry = dict(label=label, classification=kind, package_id="one", transformations=[dict(bindings=manifest)])
        stage = dict(mir=True, label=label, stage=kind)
        native = {}
        with patch.object(audit, "package", return_value=self.folder):
            audit.checked_mir(entry, "wire", stage, manifest, native)
            self.assertEqual(native["bindings"]["wire"], dict(kind=kind, declarations=1))
            for changed in (dict(stage="passed MIR"), dict(stage, mir=False), dict(stage, label="//other")):
                self.assertRaises(ValueError, audit.checked_mir, entry, "wire", changed, manifest, {})
            direct = dict(entry, classification="experimental")
            self.assertRaises(ValueError, audit.checked_mir, direct, "wire", stage, manifest, {})
            self.assertRaises(ValueError, audit.checked_mir, direct, "wire", dict(stage="interface"), manifest, {})
            self.assertRaises(ValueError, audit.checked_mir, entry, "wire", stage, dict(manifest, features=[]), {})


if __name__ == "__main__":
    unittest.main()
