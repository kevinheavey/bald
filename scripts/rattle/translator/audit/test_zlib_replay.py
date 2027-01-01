"""Negative controls for recording, test discovery and diagnostics."""
from collections import Counter
from pathlib import Path
from struct import pack
import tempfile
import unittest
import zlib

import zlib_cargo as cargo
import zlib_release as release
import zlib_replay as replay


def action(name, messages):
    return (f"ERROR: BUILD: Checking the theorem of //stage/zlib_rs:zlib_rs{name} failed: (Exit 1): "
            "error executing RattleTheorem command\n" + "\n".join(messages) + f"\nfound {len(messages)} errors\n")


class Replay(unittest.TestCase):
    def test_config_domain(self):
        config = pack("<iiiii", 9, 8, -9, 1, 4)
        self.assertEqual(replay.choices(config * 100), bytes([10, 9, 21, 20, 9, 0, 5, 4]) * 100)
        for bad in (config, config * 101, pack("<iiiii", 9, 8, -8, 1, 4) * 100,
                    pack("<iiiii", 9, 7, 15, 1, 4) * 100):
            with self.assertRaises(ValueError):
                replay.choices(bad)

    def test_truncated_calls(self):
        row = pack("<II", 3, 1) + b"abc" + pack("<I", zlib.crc32(b"abc", 1))
        self.assertEqual(replay.records(row * 2, True), [(1, b"abc")] * 2)
        for end in range(1, len(row)):
            with self.assertRaises(ValueError):
                replay.records(row[:end], True)
        for i in range(len(row)):
            wrong = bytearray(row)
            wrong[i] ^= 1
            with self.assertRaises(ValueError):
                replay.records(wrong, True)

    def test_calls_match_property_arguments(self):
        name = "crc32::test::crc_fold_is_crc32fast"
        row = pack("<II", 1, 43) + b"a"
        with tempfile.TemporaryDirectory() as d:
            trace = Path(d)
            arguments = trace / "arguments.bin"
            arguments.write_bytes(row * 100)
            (trace / "crc.bin").write_bytes((row + pack("<I", zlib.crc32(b"a", 43))) * 100)
            stats = Counter()
            _, expected = replay.data(name, trace, stats)
            self.assertEqual(stats, dict(properties=100, crc32fast=100))
            self.assertEqual(expected, {"replayed.bin": pack("<I", 100), "checked.bin": pack("<Q", 1300)})
            for wrong in (row * 99, row * 101, (row[:-1] + b"b") * 100):
                arguments.write_bytes(wrong)
                with self.assertRaises(ValueError):
                    replay.data(name, trace, Counter())

    def test_exact_oracle(self):
        with tempfile.TemporaryDirectory() as d:
            trace = Path(d)
            expected = replay.folds()
            self.assertEqual(len(expected), 896 * 4)
            self.assertEqual(expected[:8], bytes(8))
            (trace / "fold.bin").write_bytes(expected[:-1])
            with self.assertRaises(ValueError):
                replay.data(cargo.VALID, trace, Counter())
            (trace / "fold.bin").write_bytes(expected)
            (trace / "extra").touch()
            with self.assertRaises(ValueError):
                replay.data(cargo.VALID, trace, Counter())

    def test_unexpected_or_ignored_tests(self):
        for body in ("", "1 zlib_rs::bad ignored\n", "a zlib_rs::a\na zlib_rs::b\n",
                     "1 zlib_rs::foo\n2 zlib_rs::foo\n", "a zlib_rs::foo\n", "a bad::foo panics "):
            with self.assertRaises(ValueError):
                replay.tests(body)

    def test_proof_diagnostics_are_attributed(self):
        imports = ([f"__codec_detect_{i}" for i in range(8)]
                   + ["allocate::" + name for name in ("calloc", "free", "posix_memalign")]
                   + ["crc32::pclmulqdq::checksum_" + name for name in ("copy", "finish", "fold")])
        errors = [f"error: a proved function uses `zlib_rs::{name}`, which is foreign and unsafe" for name in imports]
        missing = (["error: no macro named `quickcheck` is in scope"] * 3
                   + ["error: no macro named `offset_of` is in scope"] * 5)
        label = "//stage/zlib_rs"
        base = action("", errors)
        unresolved = action(".tests", missing)
        resolved = action(".tests", errors)
        self.assertEqual(release.check_diagnostics(label, base + unresolved)["imports"], imports)
        self.assertEqual(release.check_diagnostics(label, resolved + base, replay=True)["test_macros"], {})
        for diagnostic in (base + unresolved, base, base + resolved.replace("foreign", "other"),
                           base + resolved.replace("found 14", "found 12"),
                           action("", errors[:-1] + errors[:1]) + action(".tests", errors[1:] + errors[-1:])):
            with self.assertRaises((RuntimeError, ValueError)):
                release.check_diagnostics(label, diagnostic, replay=True)


if __name__ == "__main__":
    unittest.main()
