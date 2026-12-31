"""Regression tests for the boundary of the clean generation comparison."""
from pathlib import Path
from hashlib import sha256
import tempfile
import unittest

from repeat import TARGET, compare, fingerprint, normalize, scripts, tree_hash, verified_support, verify_roots


class DifferenceTests(unittest.TestCase):
    def test_versioned_request_keeps_the_selected_package_and_target(self):
        package = "registry+https://example.invalid/#sample-lib@1.2.3"
        def unit(name, identity):
            return dict(pkg_id=identity, mode="build", platform=TARGET, target=dict(name=name))

        graph = {"units": [unit("sample", package), unit("local", "path+file:///local#1.0.0")], "roots": [0]}
        plan = {"packages": {"sample": {"package_id": package}}, "roots": ["sample"]}
        verify_roots(["sample-lib@1.2.3"], plan, graph)
        verify_roots(["sample-lib"], plan, graph)
        with self.assertRaises(ValueError):
            verify_roots(["sample-lib@1.2.3"], plan, dict(graph, units=[unit("other", package)]))
        for request in ["sample-lib@1.2", "sample-lib@1.2.4", "sample@1.2.3", "unrelated", "sample-lib@"]:
            with self.assertRaises(ValueError):
                verify_roots([request], plan, graph)
        for selection in [[1], [0, 1]]:
            with self.assertRaises(ValueError):
                verify_roots(["sample-lib@1.2.3"], plan, dict(graph, roots=selection))
        local = {"packages": {"local": {"package_id": graph["units"][1]["pkg_id"]}}, "roots": ["local"]}
        verify_roots(["local"], local, dict(graph, roots=[1]))

    def test_all_helpers_match_their_probe(self):
        labels = {"rt_prefix": "//x/rt_prefix", "rt_errno": "//y/rt_errno"}
        reports = {"plan.json": {"source_forms": {"support": dict.fromkeys(labels.values())}}}
        for name, label in labels.items():
            reports[name[3:] + "-probe.json"] = {"label": label, "status": {"stage": "passed MIR"}}
        self.assertEqual(verified_support(reports), labels)
        del reports["errno-probe.json"]
        with self.assertRaises(ValueError):
            verified_support(reports)
        reports["errno-probe.json"] = reports["prefix-probe.json"]
        with self.assertRaises(ValueError):
            verified_support(reports)

    def test_check_raw_log_before_path_normalization(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp).resolve()
            log = root / "cargo/build/pkg/123/run/stdout"
            log.parent.mkdir(parents=True)
            raw = f"cargo:rustc-link-search=native={root}/cargo/build/pkg/123/out\n".encode()
            log.write_bytes(raw)
            record = {"package_id": "pkg", "stdout_sha256": sha256(raw).hexdigest()}
            canonical = scripts([record], root)
            self.assertNotEqual(canonical, [record])
            log.write_bytes(raw.replace(b"native", b"framework"))
            with self.assertRaises(ValueError):
                scripts([record], root)

    def test_diagnostics(self):
        a, b = Path("/tmp/trial-a"), Path("/tmp/trial-b")
        left = normalize({"error": f"{a}/stage/.tmpABCDEF/src/a.rs:9", "cargo": f"{a}/cargo"}, a)
        right = normalize({"error": f"{b}/stage/.tmpZZZZZZ/src/a.rs:9", "cargo": f"{b}/cargo"}, b)
        self.assertEqual(compare(left, right), [])
        right["error"] = right["error"].replace(":9", ":8")
        self.assertEqual(compare(left, right), ["error/<value>"])
        self.assertNotEqual(fingerprint(left), fingerprint(right))
        self.assertNotEqual(normalize("/src/.tmpABCDEF/foo", a), normalize("/src/.tmpZZZZZZ/foo", b))
        with self.assertRaises(ValueError):
            normalize({f"{a}/.tmpABCDEF/f": 1, f"{a}/.tmpZZZZZZ/f": 2}, a)

    def test_nested_changes_and_metadata_types(self):
        left = {"edits": [{"hash": "abcd"}, {"accepted": True}]}
        right = {"edits": [{"hash": "abce"}, {"accepted": 1}, {}]}
        self.assertEqual(compare(left, right), [
            "edits/0/hash/<value>", "edits/1/accepted/<value>", "edits/<length>"])

    def test_file_or_build_changes_count(self):
        with tempfile.TemporaryDirectory() as folder:
            stage = Path(folder)
            src = stage / "lib.rs"
            src.write_bytes(b"pub fn first() {}")
            graph = {"labels": {"pkg": "label"}, "status": "failed", "digest": tree_hash(stage)}
            src.write_bytes(b"pub fn other() {}")
            self.assertEqual(compare(graph, dict(graph, digest=tree_hash(stage))), ["digest/<value>"])
            self.assertEqual(compare(graph, dict(graph, labels={})), ["labels/pkg"])
            self.assertEqual(compare(graph, dict(graph, status="succeeded")), ["status/<value>"])
            (stage / "source").symlink_to(src)
            with self.assertRaises(RuntimeError):
                tree_hash(stage)
