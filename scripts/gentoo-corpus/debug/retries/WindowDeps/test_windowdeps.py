"""Local fixture tests, plus an optional audit of the public release indexes."""
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

import retry

sys.path[:0] = [str(retry.DEBUG), str(retry.DEBUG.parent)]
import evidence

PINS = retry.PINS


class WindowDeps(unittest.TestCase):
    def test_archives(self):
        recipe = {"archives": [{"file": "a"}, {"file": "b"}]}
        evidence.verify_archives("b a", recipe)
        for bad in ("", "a", "a a", "a b c"):
            with self.assertRaises(ValueError):
                evidence.verify_archives(bad, recipe)

    def test_ranges(self):
        self.assertEqual(len(PINS["targets"]), 11)
        self.assertEqual(len(PINS["binary"]), 20)
        for spec in PINS["binary"].values():
            self.assertEqual(spec["offset"] % 512, 0)
            self.assertGreater(spec["stored_size"], 0)
            self.assertRegex(spec["sha256"], "^[a-f0-9]{64}$")
            self.assertRegex(spec["md5"], "^[a-f0-9]{32}$")

    def test_cache(self):
        with tempfile.TemporaryDirectory() as tmp, patch("retry.sp.run") as run:
            path = Path(tmp) / "test.gpkg"
            path.write_bytes(b"")
            sha = "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
            retry.fetch(path, "", sha, False)
            with self.assertRaises(ValueError):
                retry.fetch(path, "", sha, False, dict(md5="0" * 32))
            path.write_bytes(b"bad")
            with self.assertRaises(ValueError):
                retry.fetch(path, "", sha, False)
            run.assert_not_called()

    def test_producers(self):
        sample = b"[ 1] .debug_info PROGBITS 0 0 11\n(DW_TAG_compile_unit)\nDW_AT_producer : GNU C "
        with patch("check_capture.subprocess.run") as read:
            read.return_value.stderr = b""
            read.return_value.stdout = sample + b"-g -O2 -O0"
            self.assertEqual(evidence.gate.dwarf(None)[0], 17)
            for flags in (b"-g -O0 -O2", b"-g0 -O0", b"-O0"):
                read.return_value.stdout = sample + flags
                with self.assertRaises(ValueError):
                    evidence.gate.dwarf(None)

    def test_exclude_imake(self):
        cpv = "x11-misc/xtitle-1.0.4"
        record = dict(cwd="/var/tmp/portage/" + cpv + "/work", output="imakeXYZ",
                      env={"EBUILD_PHASE": "configure"}, flavor="bfd", exit=0)
        self.assertEqual(evidence.gate.classify(record, cpv), "configure probe")


def audit(root):
    import pyarrow.parquet as pq

    def table(name, columns):
        sha = {
            "runtime": "96809a1c395dac2c02c58aac39bca353dc8ef572342279cde1a078d97454d2ff",
            "objects": "0c82b5f1612d2baee71571449e0adca3f33c5931b1cc6d3ef267805f6fb9ee42",
            "packages": "5a1cf236ec31604aab5a8f4d89249a40b5620f6223e36fd30e1b3c2541c05c51",
        }[name]
        path = retry.fetch(root / (name + ".parquet"), retry.URL + name + ".parquet", sha, True)
        return pq.read_table(path, columns=columns)

    donor = "app-accessibility/accerciser-3.48.0"
    packages = table("packages", ["cpv", "dependencies"])
    claims = {c: dict(json.loads(packages["dependencies"][i].as_py()))
              for i, c in enumerate(packages["cpv"].to_pylist())
              if c in PINS["targets"] or c == donor}
    assert set(claims) == set(PINS["targets"]) | {donor}
    binaries = PINS["binary"]
    runtime = table("runtime", ["dependencies"])
    matches = {(d["cpv"], d["sha256"], d["use"]) for rows in runtime["dependencies"].to_pylist()
               for d in rows if d["cpv"] in binaries}
    objects = table("objects", ["sha256", "pack", "offset", "stored_size"])
    index = {sha: i for i, sha in enumerate(objects["sha256"].to_pylist())}
    for cpv, spec in binaries.items():
        source = [claims[c][cpv] for c in PINS["targets"] if cpv in claims[c]]
        if cpv in ("x11-libs/libXrandr-1.5.5", "x11-libs/libXrender-0.9.13"):
            source.append(claims[donor][cpv])
        assert source, cpv
        for claim in source:
            assert claim["BINPKGMD5"] == spec["md5"], cpv
            assert (cpv, spec["sha256"], claim["USE"]) in matches, cpv
        for name in ("pack", "offset", "stored_size"):
            assert objects[name][index[spec["sha256"]]].as_py() == spec[name], cpv
    print("Release indexes agree with all 20 binary pins")


if __name__ == "__main__":
    if len(sys.argv) == 3 and sys.argv[1] == "--audit":
        audit(Path(sys.argv[2]))
    else:
        unittest.main()
