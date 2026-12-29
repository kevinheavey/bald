"""Local controls for the debug checker. Only test-authored bytes go to host tools."""

import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

import check_capture as check

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import replay


CPV = "app-test/example-1.2-r1"
FLAGS = dict(CFLAGS=check.DEFAULT, CXXFLAGS=check.DEFAULT, LDFLAGS=check.LDFLAGS)


class CaptureTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name).resolve()
        self.links = self.root / "records/links-bfd"
        self.links.mkdir(parents=True)
        (self.root / "records/installed.json").write_text(json.dumps({"target": CPV}))
        (self.root / "effective.json").write_text(json.dumps(FLAGS))
        (self.root / "status").write_text("0\n")
        self.scratch = self.root / "scratch"
        self.scratch.mkdir()
        self.record = dict(argv0="ld", cwd=f"/var/tmp/portage/{CPV}/work/src",
                           output="example", output_kind="exec", output_sha256="a" * 64,
                           output_size=20, flavor="bfd", depfile=True, exit=0,
                           args=["-o", "example", "a.lo"], inputs=[])
        self.report = dict(cpv=CPV, ok=False, evidence={}, excluded=[], objects={})

    def save(self, **changes):
        (self.links / "one.json").write_text(json.dumps(self.record | changes))

    def run_gate(self):
        check.validate(replay, self.root, self.root, self.scratch, self.report, FLAGS, 30)

    def compile(self, flags, name="a.lo"):
        obj = self.root / "fixture"
        subprocess.run(["gcc", *flags, "-x", "c", "-c", "-o", obj, "-"],
                       input=b"int example(void) { return 42; }", check=True)
        digest = replay.sha256(obj)
        blob = self.root / "store" / digest[:2] / (digest + ".zst")
        blob.parent.mkdir(parents=True, exist_ok=True)
        subprocess.run(["zstd", "-q", "-o", blob, obj], check=True)
        self.record["inputs"].append(dict(path=name, size=obj.stat().st_size, sha256=digest))
        self.save()
        return blob

    def test_exact_metadata(self):
        self.assertEqual(check.metadata(self.root, CPV, FLAGS), FLAGS)
        with self.assertRaisesRegex(ValueError, "target mismatch"):
            check.metadata(self.root, CPV[:-1] + "2", FLAGS)
        for key in FLAGS:
            with self.subTest(key=key), self.assertRaisesRegex(ValueError, key):
                check.metadata(self.root, CPV, FLAGS | {key: FLAGS[key] + " -O2"})
        (self.root / "status").write_text("1")
        with self.assertRaisesRegex(ValueError, "build failed"):
            self.run_gate()

    def test_identity_and_flavor(self):
        for changes in [dict(env={"PF": "example-1.2"}), dict(cwd=self.record["cwd"].replace("r1", "r10")),
                        dict(flavor="lld"), dict(output_sha256=""), dict(depfile=False)]:
            with self.subTest(changes=changes), self.assertRaises(ValueError):
                check.classify(self.record | changes, CPV)

    def test_probes_and_failures_cannot_pass(self):
        for n, (output, status) in enumerate([("conftest", 1), ("cmTC_72a", 0),
                                              ("meson-private/test", 0), ("real", 2),
                                              ("a.out", 0), ("/dev/null", 0)]):
            (self.links / f"{n}.json").write_text(json.dumps(self.record | dict(output=output, exit=status)))
        with self.assertRaisesRegex(ValueError, "no eligible"):
            self.run_gate()
        self.assertEqual(len(self.report["excluded"]), 6)
        self.assertEqual(sum(x["expected_failure"] for x in self.report["excluded"]), 1)

    def test_corrupt_store(self):
        self.compile(["-O0", "-g"]).write_bytes(b"invalid")
        with self.assertRaisesRegex(ValueError, "corrupt store"):
            self.run_gate()

    def test_missing_debug_among_good_objects(self):
        self.compile(["-O0", "-g"])
        self.record["args"].append("other")
        self.compile(["-O0"], "other")
        with self.assertRaisesRegex(ValueError, "DWARF"):
            self.run_gate()

    def test_optimized_dwarf(self):
        self.compile(["-g", "-O0", "-O2"])
        with self.assertRaisesRegex(ValueError, "non-debug"):
            self.run_gate()

    def test_only_direct_operands(self):
        self.compile(["-g", "-O0"], "unused.o")
        with self.assertRaisesRegex(ValueError, "no direct"):
            self.run_gate()

    def test_unsafe_paths(self):
        blob = self.compile(["-g"])
        self.record["inputs"][0]["symlinks"] = [dict(link="/a", target="../../escape")]
        self.save()
        with self.assertRaisesRegex(ValueError, "unsafe symlink"):
            self.run_gate()
        blob.unlink()
        blob.symlink_to(self.root / "fixture")
        with self.assertRaisesRegex(ValueError, "unsafe file"):
            check.regular(self.root, blob.relative_to(self.root))

    def test_replay_must_supply_matching_bytes(self):
        self.compile(["-g", "-O2", "-O0"])
        binary = self.root / replay.REFERENCE["ref-bfd"][0].lstrip("/")
        binary.parent.mkdir(parents=True)
        binary.write_bytes(b"test")
        with patch.object(check, "LINKER", replay.sha256(binary)), \
             patch.object(replay, "prepare_tools", return_value={"bfd": (None, [])}), \
             patch.object(replay, "replay_record", return_value=dict(status="identical", exit=0,
                                                                     output_sha256="b" * 64)) as link:
            with self.assertRaisesRegex(ValueError, "GNU ld replay"):
                self.run_gate()
            args = link.call_args.args[0]
            self.assertEqual(args.linker, "ref-bfd")
            self.assertTrue(args.compare_bytes)
            self.assertFalse(self.report["ok"])


if __name__ == "__main__":
    unittest.main()
