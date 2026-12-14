"""Checks for repeated validator replay, without building Bald or requiring GNU time."""
import copy
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from script_support import load_script, require_linux_x86_64

scale = load_script("verify-validator-scale.py")


class Scale(unittest.TestCase):
    def setUp(self):
        require_linux_x86_64(self)
        scratch = TemporaryDirectory()
        self.addCleanup(scratch.cleanup)
        self.root = Path(scratch.name)
        self.capture = self.root / "capture"
        self.work = self.root / "work"
        self.capture.mkdir()
        self.work.mkdir()
        self.tools = dict(linker="ld", validator="validator")
        self.history = dict(origin=dict(package="bald", pin="source", linker_sha256="ld",
                                        share_inputs=True, edit_function="add"),
                            validator_sha256="validator", stages=[])
        self.profile = dict(stages=[], rss_with_history_kib=200, rss_after_history_drop_kib=150)
        routes = [None, "startup", "null-link", "replace-link", "replace-link", "null-link"]
        pins = ["source", "cold", "cold", "leaf", "dep", "dep"]
        for i, label in enumerate(scale.STAGES):
            stage = dict(stage=label, pin=pins[i], route=routes[i],
                         validation=dict(status="verified", blockers={}, pin=pins[i], image_bytes=100))
            if label in ("leaf", "dependency"):
                stage["stale"] = dict(status="contradiction")
            self.history["stages"].append(stage)
            if i:
                (self.work / label).mkdir()
                self.profile["stages"].append(dict(stage=i, pin=pins[i], image_bytes=100, load_ms=5,
                                                   validate_ms=20, process_peak_kib=500, rss_after_image_drop_kib=200))

    def checked(self, history):
        return scale.checked_stages(history, "bald", "add", "source", self.tools)

    def measure(self, profile):
        with patch.object(scale.subprocess, "check_output", return_value=json.dumps(profile)) as run:
            result = scale.measure("profiler", self.capture, self.work, self.checked(self.history))
        command = ["profiler", self.work / "restart", "dep"]
        for stage in self.history["stages"][1:-1]:
            command.extend(["--after", self.work / stage["stage"], stage["pin"]])
        run.assert_called_once_with(command)
        return result

    def test_reject_route_drift_stale_acceptance_and_unrelated_histories(self):
        self.checked(self.history)
        for index, changes in [(3, {"route": "startup"}), (4, {"route": "startup"}),
                               (5, {"pin": "changed"}), (3, {"stale": {"status": "verified"}})]:
            bad = copy.deepcopy(self.history)
            bad["stages"][index].update(changes)
            with self.assertRaises(ValueError):
                self.checked(bad)
        with self.assertRaises(ValueError):
            self.checked(dict(self.history, validator_sha256="other"))

    def test_missing_and_mismatched_profiles(self):
        for key, value in [("pin", "another"), ("stage", 4), ("image_bytes", 101)]:
            bad = copy.deepcopy(self.profile)
            bad["stages"][2][key] = value
            with self.assertRaisesRegex(ValueError, "leaf: wrong profile"):
                self.measure(bad)
        with self.assertRaises(ValueError):
            self.measure(dict(stages=self.profile["stages"][:-1]))

    def test_retained_blocks_count_shared_blobs_once_and_ignore_symlink_targets(self):
        source = self.capture / "blob"
        source.write_bytes(b"x" * 4096)
        outside = self.root / "driver"
        outside.write_bytes(b"y" * 32768)
        for name in scale.STAGES[1:]:
            (self.work / name / "blob").hardlink_to(source)
        extra = self.work / "leaf" / "extra"
        extra.write_bytes(b"z" * 8192)
        link = self.work / "driver"
        link.symlink_to(outside)
        result = self.measure(self.profile)
        expected = self.capture.stat().st_blocks + source.stat().st_blocks
        for row in result["stages"]:
            expected += (self.work / row["stage"]).stat().st_blocks
            if row["stage"] == "leaf":
                expected += extra.stat().st_blocks
            self.assertEqual(row["prefix_allocated_bytes"], 512 * expected)
        expected += self.work.stat().st_blocks + link.lstat().st_blocks
        self.assertEqual(result["retained_allocated_bytes"], 512 * expected)

    def test_external_live_directory_is_bound_to_the_trial_and_counted_once(self):
        output = self.root / "live"
        output.mkdir()
        (output / "cache").write_bytes(b"x" * 8192)
        (self.work / "shared").hardlink_to(output / "cache")
        before = self.measure(copy.deepcopy(self.profile))
        self.history["origin"]["output_dir"] = str(output)
        with self.assertRaisesRegex(ValueError, "does not belong"):
            scale.checked_stages(self.history, "bald", "add", "source", self.tools, self.root / "other")
        stages = scale.checked_stages(self.history, "bald", "add", "source", self.tools, output)
        with patch.object(scale.subprocess, "check_output", return_value=json.dumps(self.profile)):
            after = scale.measure("profiler", self.capture, self.work, stages, output=output)
        self.assertEqual(after["stages"], before["stages"])
        self.assertEqual(after["output_allocated_bytes"], output.stat().st_blocks * 512)
        self.assertEqual(after["retained_allocated_bytes"],
                         before["retained_allocated_bytes"] + after["output_allocated_bytes"])

    def test_replay_growth_does_not_inflate_publication_counts(self):
        samples = self.profile["stages"]
        for i in range(12):
            samples.append(dict(samples[-1], stage=len(samples)+1, rss_after_image_drop_kib=200+i*10))
        stages = self.checked(self.history)
        with patch.object(scale.subprocess, "check_output", return_value=json.dumps(self.profile)) as run:
            trial = scale.measure("profiler", self.capture, self.work, stages, 12)
        self.assertEqual(len(trial["stages"]), 5)
        self.assertEqual(run.call_args.args[0].count("--after"), 16)
        self.assertEqual(trial["steady"]["rss_after_image_drop_kib"],
                         dict(first=210, last=300, delta=90, maximum=310))
        samples[6]["pin"] = "wrong"
        with patch.object(scale.subprocess, "check_output", return_value=json.dumps(self.profile)):
            with self.assertRaisesRegex(ValueError, "changed steady replay"):
                scale.measure("profiler", self.capture, self.work, stages, 12)

    def test_review_route_changes_missing_controls_and_coverage(self):
        sample = self.measure(self.profile)
        for row in sample["stages"]:
            row["validation"]["verdict"] = dict(established=["mapping"], excluded={}, counts={"sections": 2})
        report = dict(status="verified", planned=2, completed=2, package="bald", tools_sha256={},
                      steady_replays=12, trials=[dict(copy.deepcopy(sample), direction=d, repetition=1)
                                                for d in ("add", "remove")])
        changed = copy.deepcopy(report)
        self.assertFalse(scale.compare(report, changed)["review"])
        leaf = changed["trials"][0]["stages"][2]
        leaf.update(route="startup", fallback="inspection limit")
        leaf["validation"]["verdict"]["counts"]["sections"] = 1
        changed["trials"][1]["stages"][1]["pin"] = "other"
        changed["trials"][1]["stages"][1]["validation"]["pin"] = "other"
        diff = scale.compare(report, changed)
        self.assertEqual(diff["review"], {"add/1/leaf": ["route changed", "changed coverage"]})
        self.assertEqual(diff["route_changes"]["add/1/leaf"][1]["route"], "startup")
        self.assertEqual(len(diff["matched_pin_deltas"]), 8)
        self.assertEqual(diff["verified_links"], 10)
        leaf["stale"]["status"] = "verified"
        with self.assertRaisesRegex(ValueError, "missing stale"):
            scale.compare(report, changed)

    def test_summary_keeps_directions_routes_and_stages_separate(self):
        trial = dict(self.measure(self.profile), direction="add")
        repeat = copy.deepcopy(trial)
        repeat["stages"][2]["validate_ms"] = 40
        repeat["stages"][3]["route"] = "startup"
        rows = scale.summary([trial, repeat, dict(trial, direction="remove")])
        self.assertEqual(len(rows), 11)
        self.assertEqual(rows[2]["validate_ms"], dict(median=30, maximum=40))
        self.assertEqual(rows[3]["count"], 1)


if __name__ == "__main__":
    unittest.main()
