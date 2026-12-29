"""Local regression for Gentoo29Pack and Gentoo29Validate.

Run beside pack.py, test_pack_recovery.py and validate.py with Pack's Python
dependencies, gcc, ld.bfd, readelf and zstd. With no arguments only the
synthetic Pack fixture runs. Optionally pass --public PART --sources INDEX
for a local copy of kheavey/gentoo-linker-corpus at
ccdc15369331c3f30017552b19ee2e2250848f6e, gentoo-debug/recovery-20261229-b/w001/part-01
and kheavey/gentoo-linker-corpus-sources at d816a027f196fc4fa25e17e3fa50815deac0e394.
On a standalone worker checkout put the Gentoo29Pack debug directory
(013dc4b764abc535655b65f12fcc5867e778d9f8) on PYTHONPATH, keeping its
parent build-dataset.py and scan-host-details.py from main. This checkout
includes the validator fixes against e2ce5bdd09deaf49abec9f53256d8cef97f4952f.
Never supply coordinator captures. No downloaded code is executed.
"""

import argparse
import contextlib
import hashlib
import io
import json
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

import pyarrow as pa
import pyarrow.parquet as pq
import zstandard

import pack
import test_pack_recovery
import validate

MANIFEST = "007cee97735b379933ba6a0880298b8872a81e5b8722f694b1a46fe5d8af035f"
FETCH = Path(__file__).resolve().parents[1] / "fetch-case.py"


def load(path):
    return json.loads(path.read_bytes())


def manifest(root):
    paths = sorted(p for p in root.rglob("*") if p.is_file() and p.name != "SHA256SUMS")
    (root / "SHA256SUMS").write_text(
        "".join(f"{pack.file_hash(p)}  {p.relative_to(root)}\n" for p in paths)
    )


def fetch(root, dest, case):
    cid = case["case_id"]
    subprocess.run(
        [sys.executable, FETCH, "--base", root, "--out", dest, cid], check=True
    )
    record = load(dest / "cases" / f"{cid}.json")
    for key in ("case_id", "cpv", "args", "cwd", "output", "output_sha256", "role"):
        if record[key] != case[key]:
            raise AssertionError(f"changed {key} for {cid}")
    for group in ("inputs", "response_files"):
        expected = []
        for item in case["inputs"]:
            if item["response_file"] != (group == "response_files"):
                continue
            entry = {key: item[key] for key in ("path", "sha256", "size")}
            if item["real_path"]:
                entry["real"] = item["real_path"]
            if links := json.loads(item["symlinks"]):
                entry["symlinks"] = links
            expected.append(entry)
            sha = entry["sha256"]
            blob = dest / "store" / sha[:2] / f"{sha}.zst"
            with zstandard.ZstdDecompressor().stream_reader(blob.read_bytes()) as stream:
                raw = stream.read()
            if len(raw) != item["size"] or pack.sha(raw) != sha:
                raise AssertionError(f"changed object {sha}")
        if record[group] != expected:
            raise AssertionError(f"changed {group} for {cid}")


class Roundtrip(unittest.TestCase):
    def test_offline(self):
        fixture = test_pack_recovery.Recovery()
        self.addCleanup(fixture.doCleanups)
        fixture.setUp()
        root, meta, out = fixture.root, fixture.meta, fixture.out
        # case_id uses args, not output. Make the failed probe a distinct command.
        probe = root / "test__tiny-1/records/links-bfd/2.json"
        probe.write_text(json.dumps(dict(load(probe), args=["-o", "conftest", "@args"])))
        recipe = load(meta / "recipes.json")[0]
        recipe["files"]["test/tiny/Manifest"] = pack.file_hash(fixture.source)
        prefix = hashlib.blake2b(b"tiny.c").hexdigest()[:2]
        recipe["archives"][0]["url"] = f"https://distfiles.gentoo.org/distfiles/{prefix}/tiny.c"
        (meta / "recipes.json").write_text(json.dumps([recipe]))
        (meta / "provenance.json").write_text(json.dumps(dict(validate.PINS, flags="-O0 -g")))
        (meta / "LICENSES.md").write_text(f"| test/tiny-1 | MIT |\n{pack.SOURCES}\n{pack.TREE}\n")
        notice = "notices/test__tiny-1.txt"
        (meta / notice).write_text("Synthetic fixture only")
        fixture.owner["notices"].append(notice)
        shutil.copyfile(FETCH, meta / "tools/fetch-case.py")
        fixture.review.update(
            stage="stage3-amd64-openrc-20261206T170153Z",
            toolchain="GCC 16.2.1_p20260926 / GNU ld 2.47",
            files={str(p.relative_to(meta)): pack.file_hash(p) for p in meta.rglob("*") if p.is_file()},
        )
        self.addCleanup(setattr, pack.dataset.HOST, "NEEDLES", pack.dataset.HOST.NEEDLES)
        # Keep synthetic publishability output out of coordinator logs.
        with contextlib.redirect_stdout(io.StringIO()):
            self.assertEqual(fixture.run_pack(), 0)
        self.assertEqual(validate.validate(out), dict(packages=1, cases=1, objects=2, direct=1))
        case, = fixture.rows("invocations")
        self.assertEqual(case["case_id"], fixture.cid)
        fetch(out, root / "restored", case)
        summary = out / "summary.json"
        original = load(summary)
        for change in (dict(publishable=False), dict(excluded=0)):
            summary.write_text(json.dumps(original | change))
            manifest(out)
            with self.assertRaisesRegex(ValueError, "summary"):
                validate.validate(out)

    def test_partial_frame(self):
        compress = zstandard.ZstdCompressor().compress
        with self.assertRaisesRegex(ValueError, "truncated"):
            validate.decode_member(compress(b"a") + compress(b"bc")[:-1], 3)


def public_roundtrip(part, sources, tmp):
    # Repack already published inputs only. Public records cannot establish
    # capture approvals or verified replay measurements for pack.main.
    expected = validate.validate(part, MANIFEST, release_sources=sources)
    out = tmp / "repacked"
    shutil.copytree(part, out, ignore=shutil.ignore_patterns("data"))
    cases = validate.table(part, "invocations")
    cache = {}
    matches = set()
    store = tmp / "store"
    for row in validate.table(part, "objects"):
        sha = row["sha256"]
        blob = store / sha[:2] / f"{sha}.zst"
        blob.parent.mkdir(exist_ok=True, parents=True)
        with (part / row["pack"]).open("rb") as archive:
            archive.seek(row["offset"])
            blob.write_bytes(archive.read(row["stored_size"]))
        cache[sha] = pack.inspect_object(store, sha, row["size"])
        if row["release_match"]:
            matches.add(sha)
    objects, producers = pack.packs(out, cases, cache, matches)
    (out / "producers.json").write_text(json.dumps(producers))
    for name, schema in pack.TABLES.items():
        rows = objects if name == "objects" else validate.table(part, name)
        pq.write_table(pa.Table.from_pylist(rows, schema=schema), out / f"{name}.parquet")
    manifest(out)
    actual = validate.validate(out, release_sources=sources)
    if actual != expected:
        raise AssertionError((actual, expected))
    case = next(c for c in cases if c["case_id"] == "d9168e2830373ff0abe90cf9")
    fetch(out, tmp / "restored", case)
    print("Public repack", actual)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--public", type=Path)
    parser.add_argument("--sources", type=Path)
    args = parser.parse_args()
    if bool(args.public) != bool(args.sources):
        parser.error("supply both --public and --sources")
    tests = unittest.main(argv=[sys.argv[0]], exit=False)
    if not tests.result.wasSuccessful():
        sys.exit(1)
    if args.public:
        with tempfile.TemporaryDirectory() as directory:
            public_roundtrip(args.public, args.sources, Path(directory))
