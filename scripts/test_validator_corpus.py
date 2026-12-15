"""Controls for the application ledger and isolated replay measurements."""
import gzip
import hashlib
import io
import json
import os
import shutil
import sys
import tarfile
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from types import SimpleNamespace
import unittest
from unittest.mock import patch

from script_support import load_script, require_linux_x86_64, sha256_file

survey = load_script("validator-corpus.py")
probe = load_script("capture-validator-app.py")


class Corpus(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)

    def test_pins_are_not_coverage(self):
        rows = survey.inventory(None, ())
        self.assertEqual(len(rows), 7)
        self.assertTrue(all(row["status"] == "unmeasured" for row in rows))
        self.assertTrue(all(len(row["rsp_sha256"]) == 64 and row["manifest_files"] > 0 for row in rows))
        self.assertEqual(survey.ranked(rows)[0]["affected"], 5)

    def test_selected_workload_detects_multiple_features_and_stale_response(self):
        manifest = self.root / survey.corpus.inventory_name("mold-readme")
        files = {}
        for workload in survey.WORKLOADS:
            path = self.root / workload / "rsp"
            path.parent.mkdir()
            path.write_text("-z now --dynamic-list=exports --gdb-index")
            files[workload + "/rsp"] = sha256_file(path)
        inventory = dict(files=files, archive_md5=survey.corpus.ARCHIVE_MD5, archive_bytes=survey.corpus.ARCHIVE_BYTES)
        manifest.write_bytes(gzip.compress(json.dumps(inventory).encode()))
        with patch.object(survey.corpus, "MOLD_MANIFEST", manifest):
            row = survey.inventory(self.root, ["clang-debug"])[0]
            self.assertEqual(row["response_options"]["-z now"], 1)
            self.assertIn("dynamic export rules", row["blockers"])
            self.assertIn("generated debug metadata", row["blockers"])
            (self.root / "clang-debug/rsp").write_text("--gdb-index")
            self.assertEqual(survey.inventory(self.root, ["clang-debug"])[0]["status"], "blocked")

    def test_selected_stream_checks_archive_and_files(self):
        source = io.BytesIO()
        with tarfile.open(fileobj=source, mode="w:gz") as archive:
            for name in ["clang-release", "clang-debug"]:
                member = tarfile.TarInfo(f"bench/{name}/rsp")
                member.size = 3
                archive.addfile(member, io.BytesIO(b"obj"))
        data = source.getvalue()
        files = {"clang-release/rsp": hashlib.sha256(b"obj").hexdigest()}

        def extract(stream, pins):
            tmp = TemporaryDirectory()
            self.addCleanup(tmp.cleanup)
            return survey.unpack(io.BytesIO(stream), "clang-release", Path(tmp.name), pins)

        with patch.multiple(survey.corpus, ARCHIVE_BYTES=len(data), ARCHIVE_MD5=hashlib.md5(data).hexdigest()):
            root = extract(data, files)
            self.assertEqual((root / "clang-release/rsp").read_bytes(), b"obj")
            self.assertFalse((root / "clang-debug").exists())
            with self.assertRaisesRegex(ValueError, "pinned corpus"):
                extract(data, {"clang-release/rsp": "0" * 64})
            with self.assertRaisesRegex(ValueError, "unexpected archive member"):
                extract(data, {})
            with self.assertRaisesRegex(ValueError, "digest"):
                extract(data[:-1] + bytes([data[-1] ^ 1]), files)
            with self.assertRaisesRegex(ValueError, "size"):
                extract(data + b"!", files)

    def test_distinct_applications_then_risk(self):
        rows = [dict(application="clang", blockers={"a": "medium", "b": "high"}),
                dict(application="clang", blockers={"a": "medium", "c": "low"}),
                dict(application="godot", blockers={"c": "low"})]
        self.assertEqual([(r["reason"], r["affected"]) for r in survey.ranked(rows)],
                         [("c", 2), ("b", 1), ("a", 1)])

    def test_no_invocation_before_compiler_record_pin_check(self):
        source = self.root / "compiler.json"
        source.write_text("{}")
        with patch.object(probe.apps, "compiler_command") as command:
            with self.assertRaisesRegex(ValueError, "SHA-256 mismatch"):
                probe.freeze(source, "0" * 64, source, source, self.root / "new")
            command.assert_not_called()

    def snapshot(self, unchecked):
        digest = hashlib.sha256(b"data").hexdigest()
        (self.root / digest).write_bytes(b"data")
        data = dict(version=1, output_sha256=digest, driver_sha256="d" * 64,
                    files=[dict(sha256=digest), dict(sha256=None), dict(sha256=digest)], unchecked=unchecked)
        body = json.dumps(data).encode()
        (self.root / "manifest.json").write_bytes(body)
        return hashlib.sha256(body).hexdigest(), len(body)

    def test_count_repeated_lookups_and_image(self):
        pin, size = self.snapshot([])
        stats = survey.bytes_read(self.root, pin)
        self.assertEqual(stats["replay_bytes"], size + 12)
        self.assertEqual(stats["unique_blob_bytes"], 4)
        self.assertEqual(stats["missing"], 1)
        with self.assertRaisesRegex(ValueError, "snapshot changed"):
            survey.bytes_read(self.root, "0" * 64)

    @staticmethod
    def result(pins, code=0, message="", failed=None, eligible=True):
        stage = failed or len(pins)
        record = dict(schema="bald.validate.v1", target="x86_64-linux", mode="capture", exit_code=code,
                      capture_sha256=pins, planned_links=len(pins), verified_links=stage - 1 if code else len(pins),
                      status=["verified", "contradiction", "unsupported", "missing_or_invalid_evidence"][code],
                      summary=None if code else "verified", first_failure=message or None,
                      required=["mapping"], established=[] if code else ["mapping"],
                      profile=dict(options_eligible=eligible), failed_capture=stage if code else None,
                      counts=None if code else dict(contributed_bytes=40))
        return subprocess.CompletedProcess([], code, json.dumps(record), "")

    def check(self, code, message, eligible=True):
        args = SimpleNamespace(validator=Path(__file__), timeout=1, runs=3, max_ms=4, max_rss_kib=100)
        pin, _ = self.snapshot(["-z now", "-z relro"] if code == 2 else [])
        run = self.result([pin], code, message if code else "", eligible=eligible)
        with patch.object(subprocess, "run", return_value=run), patch.object(
            survey, "measure", return_value=dict(median_ms=5, peak_rss_kib=101)
        ):
            return survey.replay("case", self.root, pin, args)

    def test_after_rechecks_initial_pin_and_measures_both_snapshots(self):
        pin, size = self.snapshot([])
        initial = self.root / "cold"
        initial.mkdir()
        for file in self.root.iterdir():
            if file.is_file():
                shutil.copyfile(file, initial / file.name)
        args = SimpleNamespace(validator=Path(__file__), timeout=1, runs=3, max_ms=None, max_rss_kib=None)
        result = self.result([pin, pin])
        with patch.object(subprocess, "run", return_value=result) as run, patch.object(
            survey, "measure", return_value={}
        ) as measure:
            row = survey.replay("case", self.root, pin, args, after=(initial, pin))
            command = [str(args.validator.absolute()), "--replay-capture", str(self.root), pin,
                       "--after", str(initial), pin]
            self.assertEqual(run.call_args.args[0], [command[0], "--json", *command[1:]])
            self.assertEqual(measure.call_args.args[0], command)
            self.assertEqual(row["after"]["pin"], pin)
            self.assertEqual(row["after"]["replay_bytes"], size + 12)
            self.assertEqual(row["replay_bytes"], 2 * (size + 12))
            run.return_value = self.result(["0" * 64, pin])
            bad = survey.replay("case", self.root, pin, args, after=(initial, "0" * 64))
            self.assertEqual(bad["status"], "blocked")
            self.assertIn("snapshot changed", bad["error"])
            measure.assert_called_once()

    def test_named_history_preserves_prior_order_and_counts_the_whole_run(self):
        pin, size = self.snapshot([])
        cold, mid = self.root / "cold", self.root / "mid"
        for stage in [cold, mid]:
            stage.mkdir()
            for item in self.root.iterdir():
                if item.is_file():
                    shutil.copyfile(item, stage / item.name)
        args = ["validator-corpus", "--capture", "app", str(self.root), pin,
                "--capture", "single", str(self.root), pin, "--validator", __file__,
                "--json", str(self.root / "report.json"), "--runs", "0",
                "--after", "app", str(cold), pin, "--after", "app", str(mid), pin]
        result = [self.result([pin] * 3), self.result([pin])]
        with patch.object(subprocess, "run", side_effect=result) as run, patch.object(sys, "argv", args):
            self.assertEqual(survey.main(), 0)
            first, single = [call.args[0] for call in run.call_args_list]
            self.assertEqual(first, [*single, "--after", str(cold), pin, "--after", str(mid), pin])
            self.assertEqual(len(single), 5)
        report = json.loads((self.root / "report.json").read_text())
        score = report["scorecard"]
        self.assertEqual((score["planned"], score["attempted"], score["complete"]), (2, 2, 2))
        self.assertEqual((score["planned_links"], score["verified_links"]), (4, 4))
        first, single = report["captures"]
        self.assertEqual(first["replay_bytes"], 3 * (size + 12))
        self.assertEqual([row["pin"] for row in first["history"]], [pin, pin])
        self.assertNotIn("history", single)
        self.assertEqual(single["replay_bytes"], size + 12)
        args[-3] = "unknown"
        with patch.object(sys, "argv", args), patch.object(sys, "stderr"), self.assertRaises(SystemExit):
            survey.main()

    def test_checked_field_inventory_must_balance(self):
        run = self.result(["pin"])
        value = json.loads(run.stdout)
        counts = value["counts"]
        counts.update(relocation_fields=1, checked_relocations={"42": {"direct": 1}})
        run.stdout = json.dumps(value)
        self.assertEqual(survey.verdict(run, ["pin"])["counts"], counts)
        for bad in ({}, {"42": {"direct": True}}, {"42": {"direct": 1, "got_slot": 1}},
                    {"42": {}}, {"42": None}, {"2": {"field": -1}, "9": {"direct": 2}}):
            counts["checked_relocations"] = bad
            run.stdout = json.dumps(value)
            with self.assertRaisesRegex(ValueError, "inventory"):
                survey.verdict(run, ["pin"])

    def test_stage_coverage_cannot_hide_changed_options_or_field_subtypes(self):
        run = self.result(["old", "new"])
        original = json.loads(run.stdout)
        original["counts"].update(checked_relocations={"42": {"got_slot": 1}}, relocation_fields=1)
        row = dict(original["counts"], input_operands=2, selected_inputs=2, file_bytes=64, sections=1,
                   unwind_records=0, dynamic_fields=0, retained_relocations=0, folded=0,
                   excluded_debug_sections=1, excluded_debug_fields=2, excluded_debug_bytes=16)
        original["verified_totals"] = {k: v * 2 for k, v in row.items() if type(v) is int}
        original["stages"] = [dict(row, stage=n, established=["mapping"], options=dict(gc_sections=True, icf="All"))
                              for n in (1, 2)]

        def score(record):
            run.stdout = json.dumps(record)
            proof = survey.verdict(run, ["old", "new"])
            return survey.scorecard(dict(workloads=[], captures=[dict(
                status="verified", blockers={}, verdict=proof, application="demo", planned_links=2)]))

        baseline = score(original)
        self.assertFalse(survey.compare(baseline, score(original))["review"])
        for field, changed in [("options", dict(gc_sections=True)), ("checked_relocations", {"42": {"direct": 1}})]:
            after = json.loads(json.dumps(original))
            after["stages"][0][field] = changed
            self.assertEqual(survey.compare(baseline, score(after))["review"], {"demo": "changed coverage"})
        original["stages"][0]["excluded_debug_bytes"] = 1
        with self.assertRaisesRegex(ValueError, "stage totals"):
            score(original)
        original["stages"].pop()
        with self.assertRaisesRegex(ValueError, "stage count"):
            score(original)

    def test_scorecard_review_requires_the_same_pinned_coverage(self):
        pin, _ = self.snapshot([])
        old = self.root / "prior.json"
        new = self.root / "next.json"
        args = ["validator-corpus", "--capture", "demo", str(self.root), pin, "--validator", __file__,
                "--runs", "0", "--json", str(old)]
        def run(result, expected):
            with patch.object(subprocess, "run", return_value=result), patch.object(sys, "argv", args), \
                    patch.object(sys, "stdout"), patch.object(sys, "stderr"):
                self.assertEqual(survey.main(), expected)
        run(self.result([pin]), 0)
        args[-1] = str(new)
        args.extend(["--baseline", str(old)])
        run(self.result([pin]), 0)
        self.assertEqual(json.loads(new.read_bytes())["comparison"]["review"], {})
        result = self.result([pin])
        data = json.loads(result.stdout)
        data["counts"]["contributed_bytes"] -= 1
        result.stdout = json.dumps(data)
        run(result, 1)
        self.assertEqual(json.loads(new.read_bytes())["comparison"]["review"], {"demo": "changed coverage"})
        args[2] = "different"
        run(self.result([pin]), 1)
        self.assertEqual(json.loads(new.read_bytes())["comparison"]["review"], {"demo": "missing or incomplete"})

    def test_control_failure_and_unknown_progress_remain_visible(self):
        blocked = dict(application="a", status="blocked", blockers={"stale control": "high"})
        original = dict(blocked, workload="clang-release", replay=dict(
            verdict=dict(capture_sha256=["a"], verified_links=1)))
        score = survey.scorecard(dict(requested=["clang-release"], workloads=[original], captures=[blocked]))
        self.assertEqual((score["planned"], score["attempted"], score["complete"]), (2, 2, 0))
        self.assertEqual((score["planned_links"], score["verified_links"], score["unknown_progress"]), (2, 1, 1))

    def test_failure_in_prior_capture_cannot_satisfy_a_negative_control(self):
        pin, _ = self.snapshot([])
        args = SimpleNamespace(validator=Path(__file__), timeout=1, runs=3)
        prior = [(self.root, pin), (self.root, pin)]
        result = self.result([pin] * 3, 1, "contradiction: stale", failed=2)
        with patch.object(subprocess, "run", return_value=result), patch.object(survey, "measure") as measure:
            row = survey.replay("case", self.root, pin, args, history=prior)
            self.assertEqual(row["status"], "blocked")
            self.assertIn("failed prior validation", row["blockers"])
            self.assertNotIn("replay_bytes", row)
            measure.assert_not_called()
            with self.assertRaises(ValueError):
                survey.replay("case", self.root, pin, args, history=prior, after=prior[0])

    def test_reduction_preserves_the_failing_capture_and_diagnostic(self):
        args = SimpleNamespace(validator=Path(__file__), timeout=1)
        calls = []

        def check(name, directory, pin, options, history):
            self.assertEqual((pin, options.runs), ("d", 0))
            prior = "".join(digest for _, digest in history)
            calls.append(prior)
            return dict(status="blocked" if prior == "bc" else "contradiction",
                        diagnostic="same" if prior in ("abc", "bc", "ab", "b") else "different")

        sequence = [(self.root / c, c) for c in "abcde"]
        failed = dict(failed_capture=4, first_failure="same")
        with patch.object(survey, "replay", side_effect=check):
            reduced = survey.reduce_history(args, sequence, failed)
        self.assertEqual(calls, ["abc", "", "bc", "ac", "ab", "b"])
        self.assertEqual(reduced[1:], ["--replay-capture", str(self.root / "d"), "d",
                                      "--after", str(self.root / "b"), "b"])
        with patch.object(survey, "replay", return_value=dict(status="verified")):
            self.assertIsNone(survey.reduce_history(args, sequence, failed))

    def test_separate_rust_status_and_budgets(self):
        result = self.check(0, "verified 1 contributions, 2 relocation fields, 40 bytes, 0 unwind records")
        self.assertEqual(result["status"], "verified")
        self.assertEqual(result["contribution_bytes"], 40)
        self.assertEqual(len(result["blockers"]), 2)
        self.assertEqual(self.check(1, "contradiction")["status"], "contradiction")
        self.assertEqual(self.check(3, "missing")["status"], "blocked")

    def test_retain_all_unsupported_options(self):
        row = self.check(2, 'unsupported: unchecked output options ["-z now", "-z relro"]', eligible=False)
        self.assertEqual(row["status"], "unsupported")
        for option in ("-z now", "-z relro"):
            self.assertIn("unchecked " + option, row["blockers"])

    def test_ineligible_symbol_policy_reports_the_actual_rejection(self):
        diagnostic = "unsupported: symbol options outside the standalone link profile"
        row = self.check(2, diagnostic, eligible=False)
        self.assertEqual(row["blockers"][diagnostic], "high")
        self.assertFalse(any(key.startswith("unchecked ") for key in row["blockers"]))
        self.assertEqual(row["unchecked"], ["-z now", "-z relro"])

    def test_admitted_flags_do_not_hide_an_archive_blocker(self):
        diagnostic = "unsupported: DSO reference could cause an archive pull"
        row = self.check(2, diagnostic)
        self.assertIn(diagnostic, row["blockers"])
        self.assertNotIn("unchecked -z now", row["blockers"])
        self.assertEqual(row["unchecked"], ["-z now", "-z relro"])

    def test_incomplete_or_mismatched_results_never_pass(self):
        pin, _ = self.snapshot([])
        args = SimpleNamespace(validator=Path(__file__), timeout=1, runs=0)
        for result, expected in [(self.result(["wrong"]), "incomplete"),
                                 (subprocess.CompletedProcess([], 101, "", "panic"), "internal_error"),
                                 (subprocess.CompletedProcess([], 0, "verified", ""), "incomplete"),
                                 (subprocess.TimeoutExpired("checker", 1), "timeout")]:
            with patch.object(subprocess, "run", side_effect=[result]):
                row = survey.replay("case", self.root, pin, args)
                self.assertEqual((row["status"], row["outcome"]), ("blocked", expected))
        run = self.result([pin])
        for key, value in [("established", []), ("counts", None), ("verified_links", 0)]:
            run.stdout = json.dumps(dict(json.loads(self.result([pin]).stdout), **{key: value}))
            with self.assertRaisesRegex(ValueError, "incomplete replay coverage"):
                survey.verdict(run, [pin])

    def test_failed_or_changed_replay_is_not_a_sample(self):
        for result in [(1.0, 2, True, "unsupported"), (0.0, 0, False, "interrupted")]:
            with patch.object(survey.shutil, "which", return_value="/usr/bin/time"), patch.object(
                survey.bench_exec, "run", return_value=result
            ):
                with self.assertRaises(RuntimeError):
                    survey.measure(["validator"], 0, 3, 5, {})


class CompilerProbe(unittest.TestCase):
    def tools(self):
        require_linux_x86_64(self)
        keys = ["BALD_INTERNAL_TEST_GC_LINKER", "BALD_INTERNAL_TEST_SNAPSHOT", "BALD_INTERNAL_TEST_VALIDATOR"]
        if not any(os.getenv(key) for key in keys):
            self.skipTest("set linker, snapshot and validator paths to run a real compiler probe")
        return [Path(os.environ[key]).resolve(strict=True) for key in keys]

    def test_nested_responses_and_oversized_elf_tables_under_process_limits(self):
        _, _, validator = self.tools()
        import resource

        def limits():
            for key, cap in [(resource.RLIMIT_AS, 128 << 20), (resource.RLIMIT_CPU, 4)]:
                resource.setrlimit(key, (cap, cap))

        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            source = b'.globl _start\n_start: ret\n.section .note.GNU-stack,"",@progbits\n'
            subprocess.run(["as", "--64", "-o", "app.o"], cwd=root, input=source, check=True)
            subprocess.run(["ld.bfd", "--build-id=none", "-static", "-o", "app", "app.o"], cwd=root, check=True)
            (root / "args.rsp").write_text("@inner.rsp")
            (root / "inner.rsp").write_text("app.o")

            def check(code, status):
                command = [validator, "--json", "--invocation", "ld.bfd", "--no-incremental",
                           "-static", "-o", "app", "@args.rsp"]
                run = subprocess.run(command, cwd=root, preexec_fn=limits, timeout=10, capture_output=True)
                self.assertEqual((run.returncode, run.stderr), (code, b""))
                record = json.loads(run.stdout)
                self.assertEqual(record["status"], status)
                return record

            check(0, "verified")
            original = (root / "app.o").read_bytes()
            # Oversized section table, impossible string index, then impossible table offsets.
            for offset, size in [(60, 2), (62, 2), (40, 8), (32, 8)]:
                data = bytearray(original)
                data[offset:offset+size] = ((1 << (8*size)) - 257).to_bytes(size, "little")
                (root / "app.o").write_bytes(data)
                self.assertEqual(check(2, "invalid_input")["malformed_input"], 0)

    def test_reduce_a_resealed_stale_startup_inside_a_history(self):
        linker, snapshot, validator = self.tools()
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            driver = root / "ld.bfd"
            driver.symlink_to(linker)
            shim = root / "shim"
            shim.mkdir()
            wrapper = shim / "ld.bfd"
            wrapper.write_text('#!/bin/sh\nexec "$SNAPSHOT" run-edits "$STAGE" "$DRIVER" "$@" >pin\n')
            wrapper.chmod(0o700)
            subprocess.run(["ar", "rcs", "unused.a"], cwd=root, check=True)
            def publish(stage, value):
                subprocess.run(["gcc", "-B", shim, "-fuse-ld=bfd", "-fno-use-linker-plugin",
                                "-Wl,--no-fork,--incremental,--threads=1", "-pie", "unused.a", "-x", "c", "-",
                                "-o", "app"],
                               env=dict(os.environ, DRIVER=str(driver), SNAPSHOT=str(snapshot), STAGE=stage), cwd=root,
                               input=f"int main(void) {{ return {value}; }}".encode(), check=True, timeout=30)
                return root / stage, (root / "pin").read_text().strip()

            cold, pin = publish("cold", 0)
            edit, edited = publish("edit", 1)
            self.assertNotEqual(pin, edited)
            stale = survey.stale_startup(edit, json.loads((edit / "manifest.json").read_bytes()),
                                         SimpleNamespace(validator=validator, timeout=30))
            report = root / "result.json"
            args = ["survey", "--validator", str(validator), "--json", str(report), "--reduce-history", "--runs", "0",
                    "--capture", "case", str(cold), pin, "--after", "case", str(cold), pin,
                    "--after", "case", str(edit), edited, "--after", "case", str(root / "stale"), stale["pin"]]
            with patch.object(sys, "argv", args), patch.object(sys, "stdout", io.StringIO()):
                self.assertEqual(survey.main(), 1)
            row, = json.loads(report.read_text())["captures"]
            self.assertEqual((row["status"], row["verdict"]["failed_capture"]), ("blocked", 3))
            self.assertIn("unrelocated byte", row["diagnostic"])
            self.assertEqual(row["reduced_argv"], [str(validator), "--replay-capture", str(root / "stale"), stale["pin"]])
            run = subprocess.run(row["reduced_argv"], capture_output=True, text=True, timeout=30)
            self.assertEqual((run.returncode, run.stderr.strip()), (1, row["diagnostic"]))
            reducer = os.environ.get("BALD_INTERNAL_TEST_REDUCER")
            if not reducer:
                return
            (root / "unused.a").unlink()
            saved = root / "regression"
            command = [reducer, saved, "--replay-capture", cold, pin, "--after", cold, pin,
                       "--after", edit, edited, "--after", root / "stale", stale["pin"]]
            subprocess.run(command, check=True, capture_output=True, timeout=45)
            case = json.loads((saved / "regression.json").read_bytes())
            self.assertEqual(case["original_failed_capture"], 3)
            self.assertEqual(case["original_pins"], [pin, edited, stale["pin"], pin])
            self.assertEqual(case["retained_stages"], [3])
            self.assertEqual(case["first_failure"], row["diagnostic"])
            self.assertEqual(len(case["validator_args"]), 3)
            manifest = json.loads((saved / "0/manifest.json").read_bytes())
            self.assertNotIn("--threads=1", manifest["record"]["argv"])
            self.assertNotIn("unused.a", manifest["record"]["argv"])
            self.assertFalse(any(Path(f["path"]).name == "unused.a" for f in manifest["files"]))
            original = json.loads((edit / "manifest.json").read_bytes())
            self.assertTrue(any(Path(f["path"]).name == "unused.a" for f in original["files"]))
            self.assertEqual(manifest["output_sha256"], original["output_sha256"])
            self.assertEqual(sha256_file(cold / "manifest.json"), pin)
            shutil.rmtree(cold)
            shutil.rmtree(edit)
            shutil.rmtree(root / "stale")
            run = subprocess.run([validator, *case["validator_args"]], capture_output=True, text=True, timeout=30)
            self.assertEqual((run.returncode, run.stderr.strip()), (1, row["diagnostic"]))

            relocated = saved.rename(root / "moved")
            run = subprocess.run([validator, *case["relative_validator_args"]], cwd=relocated,
                                 capture_output=True, text=True, timeout=30)
            self.assertEqual((run.returncode, run.stderr.strip()), (1, row["diagnostic"]))

    def test_pinned_workload_gate(self):
        # These miniature replacements test the seven-row harness. The actual
        # CLI has no way to supply a replacement for the repository's pins.
        linker, snapshot, validator = self.tools()
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            for workload in survey.WORKLOADS:
                cwd = root / workload
                cwd.mkdir()
                if workload == "clang-release":
                    # The original response file requests --export-dynamic.
                    # GC must keep callback even without any callers or imports.
                    subprocess.run(["as", "--64", "-o", "Scrt1.o"], cwd=cwd, text=True, check=True, input="""
.globl _start, callback
.type _start,@function
_start: nop
ret
.size _start,.-_start
.section .text.callback,"ax"
.type callback,@function
callback: ret
.size callback,.-callback
""")
                    subprocess.run(["as", "--64", "-o", "api.o"], cwd=cwd, text=True, check=True,
                                   input=".globl api\n.type api,@function\napi: ret\n.size api,.-api\n")
                    subprocess.run(["ld.bfd", "-shared", "--hash-style=gnu", "-soname", "libapi.so",
                                    "-o", "libapi.so", "api.o"], cwd=cwd, check=True)
                    (cwd / "nested").write_text("Scrt1.o libapi.so")
                    (cwd / "rsp").write_text("-pie --export-dynamic --gc-sections --hash-style=gnu "
                                             "--dynamic-linker=/lib64/ld-linux-x86-64.so.2 --build-id=sha1 @nested")
                    continue
                firefox = workload.startswith("firefox")
                obj = "entry.o" if firefox else "Scrt1.o"
                subprocess.run(["as", "--64", "-o", obj], input=".globl _start\n_start: nop\nret\n",
                               cwd=cwd, text=True, check=True)
                if firefox:
                    subprocess.run(["as", "--64", "-o", "crti.o"], input='.section .init,"ax"\n nop\nret\n',
                                   cwd=cwd, text=True, check=True)
                    obj += " crti.o"
                (cwd / "nested").write_text(obj)
                (cwd / "rsp").write_text("-static --build-id=sha1 @nested")
            manifest = root / survey.corpus.inventory_name("mold-readme")
            output = root / "report.json"
            command = ["survey", "--linker", str(linker), "--snapshot", str(snapshot), "--validator", str(validator),
                       "--inputs", str(root), "--json", str(output), "--runs", "0"]

            def run(expected, *names, base=command):
                survey.corpus.save_inventory(root, "mold-readme")
                args = [*base, *(arg for name in names for arg in ["--workload", name])]
                with (patch.object(survey.corpus, "MOLD_MANIFEST", manifest), patch.object(sys, "argv", args),
                      patch.object(sys, "stdout", io.StringIO())):
                    self.assertEqual(survey.main(), expected)
                return json.loads(output.read_text())

            with patch.dict(survey.corpus.SUITES, {"mold-readme": tuple(survey.WORKLOADS)}):
                report = run(0)
                self.assertEqual(report["workload_results"], {"verified": 7})
                self.assertEqual(report["workload_blockers"], [])
                for row in report["workloads"]:
                    self.assertEqual(row["argv"][:3], ["--no-incremental", "@rsp", "--no-fork"])
                    self.assertNotEqual(row["replay"]["pin"], row["control"]["pin"])
                    self.assertEqual(row["replay"]["output_sha256"], row["control"]["output_sha256"])
                    self.assertEqual(row["control"]["status"], "contradiction")
                    self.assertIn("unrelocated byte", row["control"]["diagnostic"])

                stream = io.BytesIO()
                with tarfile.open(fileobj=stream, mode="w:gz") as archive:
                    archive.add(root / "clang-release", "bench/clang-release")
                data = stream.getvalue()
                streamed = command.copy()
                index = streamed.index("--inputs")
                streamed[index:index + 2] = ["--archive", "-"]
                with (patch.multiple(survey.corpus, ARCHIVE_BYTES=len(data), ARCHIVE_MD5=hashlib.md5(data).hexdigest()),
                      patch.object(sys, "stdin", SimpleNamespace(buffer=io.BytesIO(data)))):
                    report = run(0, "clang-release", base=streamed)
                    self.assertEqual(report["workload_results"], {"verified": 1})

                with patch.object(survey, "seal_workload", side_effect=KeyboardInterrupt), self.assertRaises(KeyboardInterrupt):
                    run(1, "clang-debug")
                partial = json.loads(output.read_text())
                self.assertEqual(partial["in_progress"], "clang-debug")
                self.assertNotIn("workload_results", partial)

                # A byte-identical object from a neighbouring workload still
                # isn't the input named by this workload's pinned inventory.
                (root / "clang-debug/nested").write_text("../godot-release/Scrt1.o")
                (root / "clang-release/rsp").write_text("-static --bogus @nested")
                report = run(1, "clang-debug", "clang-release", "godot-release")
                self.assertEqual(report["workload_results"], {"blocked": 2, "verified": 1})
                self.assertEqual(sum(r["status"] == "unmeasured" for r in report["workloads"]), 4)
                self.assertIn("failed capture", report["workloads"][0]["blockers"])
                self.assertIn("--bogus", report["workloads"][1]["diagnostic"])

                with patch.object(survey, "stale_startup", return_value=dict(status="verified")):
                    report = run(1, "godot-release")
                self.assertEqual(report["workload_results"], {"blocked": 1})
                self.assertIn("stale startup", report["workload_blockers"][0]["reason"])

    def test_driver_response_and_thin_member_survive_relocation(self):
        linker, snapshot, validator = self.tools()
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "ld.bfd").symlink_to(linker)
            for name, code in [("entry", ".globl _start\n_start: call hello\nret\n"),
                               ("hello", ".globl hello\nhello: ret\n")]:
                subprocess.run(["as", "--64", "-o", name + ".o"], input=code, cwd=root, text=True, check=True)
            subprocess.run(["ar", "crsT", "libhello.a", "hello.o"], cwd=root, check=True)
            (root / "inputs.rsp").write_text("libhello.a\n")
            compiler = Path(__file__).resolve().with_name("route-capture-compiler.py")
            environment = dict(os.environ, BALD_CAPTURE_COMPILER=shutil.which("gcc"), BALD_CAPTURE_DIR=str(root))
            subprocess.run([sys.executable, compiler, "-fno-use-linker-plugin", "-static", "-nostdlib",
                            "-Wl,--no-incremental,--no-fork,--build-id=none,-e,_start", "-B", str(root),
                            "-fuse-ld=bfd", "entry.o", "-Wl,@inputs.rsp", "-o", "app"],
                           cwd=root, env=environment, check=True)
            source, = root.glob("compiler-*.json")
            frozen = root / "frozen"
            pin = probe.freeze(source, sha256_file(source), root / "ld.bfd", snapshot, frozen)
            for name in ["inputs.rsp", "libhello.a", "hello.o", "entry.o", "app", "ld.bfd"]:
                (root / name).unlink()
            args = SimpleNamespace(validator=validator, runs=0, timeout=30)
            moved = frozen.rename(root / "relocated snapshot")
            self.assertEqual(survey.replay("thin", moved, pin, args)["status"], "verified")
            files = json.loads((moved / "manifest.json").read_bytes())["files"]
            member, = [f for f in files if Path(f["path"]).name == "hello.o"]
            (moved / member["sha256"]).unlink()
            self.assertEqual(survey.replay("thin", moved, pin, args)["status"], "blocked")


if __name__ == "__main__":
    unittest.main()
