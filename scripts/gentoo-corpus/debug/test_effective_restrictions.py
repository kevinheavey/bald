"""Offline coverage for effective_restrictions.py. See effective-restrictions.md."""

from contextlib import redirect_stderr, redirect_stdout
import hashlib
from io import BytesIO, StringIO
import json
import os
from pathlib import Path
import tarfile
import tempfile
import unittest
from unittest.mock import patch

import effective_restrictions as terms

FETCHLOG = "app-admin/fetchlog-1.6"
GENROMFS = "app-admin/genromfs-0.5.7"
GCC = "sys-devel/gcc-16.2.1_p20260926"
CONFIG = "sys-devel/gcc-config-2.12.2"
GLIBC = "sys-libs/glibc-2.43-r7"
PORTAGE = "sys-apps/portage-3.0.83-r1"
# These three fields are verbatim from both public pilot effective blocks.
EFFECTIVE = {
    "LICENSE": "GPL-2+",
    "USE": "abi_x86_64 amd64 elibc_glibc kernel_linux",
    "RESTRICT": "",
}


class CLI(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.args = ["--captures", self.root, "--cpv", FETCHLOG]

    def capture(self, target=FETCHLOG, flags=EFFECTIVE, packages=(), owners=None):
        folder = self.root / target.replace("/", "__")
        (folder / "records").mkdir(parents=True, exist_ok=True)
        effective = folder / "effective.json"
        installed = folder / "records/installed.json"
        effective.write_text(json.dumps(flags))
        snapshot = dict(
            target=target,
            packages=packages,
            input_owners=owners or {},
            target_elf=[],
            target_distfiles=[],
        )
        installed.write_text(json.dumps(snapshot))
        return effective, installed

    def cli(self, *args, status=0, error=None):
        out, err = StringIO(), StringIO()
        with redirect_stdout(out), redirect_stderr(err):
            try:
                code = terms.main(list(map(str, args)))
            except SystemExit as exc:
                code = exc.code
        if error:
            self.assertEqual(code, 2, err.getvalue())
            self.assertIn(error, err.getvalue())
            self.assertEqual(out.getvalue(), "")
            return
        self.assertEqual(err.getvalue(), "")
        self.assertEqual(code, status, out.getvalue()[:1200])
        if "--out" in args:
            self.assertEqual(out.getvalue(), "")
            return
        return json.loads(out.getvalue())


class Captures(CLI):
    def test_fields_and_provenance(self):
        flags = dict(EFFECTIVE, USE="", CFLAGS="private data")
        expr = "|| ( GPL-3+ libgcc libstdc++ gcc-runtime-library-exception-3.1 )"
        row = dict(cpv=GCC, USE="ssp zstd", LICENSE=expr, RESTRICT="foo? ( bindist ) test test")
        paths = self.capture(flags=flags, packages=[row], owners={"/private/input": GCC})
        report = self.cli(*self.args)
        self.assertEqual(report["issues"], [])
        self.assertNotIn("private", json.dumps(report))
        self.assertNotIn("approved", json.dumps(report))
        self.assertNotIn("redistributable", json.dumps(report))
        for path in paths:
            name = "captures/" + path.relative_to(self.root).as_posix()
            self.assertEqual(report["sha256"][name], hashlib.sha256(path.read_bytes()).hexdigest())
        (target,) = report["packages"][FETCHLOG]
        self.assertEqual(target["values"], dict(EFFECTIVE, USE=""))
        self.assertEqual(target["empty"], ["USE", "RESTRICT"])
        self.assertEqual(target["missing"], [])
        (owner,) = report["packages"][GCC]
        self.assertEqual(owner["capture"], FETCHLOG)
        self.assertTrue(owner["in_input_owners"])
        self.assertTrue(owner["source"].endswith("records/installed.json#/packages/0"))
        self.assertEqual(owner["values"], {k: row[k] for k in terms.FIELDS})

    def test_absent_and_blank(self):
        for field in terms.FIELDS:
            flags = EFFECTIVE.copy()
            del flags[field]
            self.capture(flags=flags)
            report = self.cli(*self.args, status=1)
            (row,) = report["packages"][FETCHLOG]
            self.assertIsNone(row["values"][field])
            self.assertEqual(row["missing"], [field])
            self.assertNotIn(field, row["empty"])
            self.assertEqual(report["issues"][0]["field"], field)
        for field, value in (("LICENSE", ""), ("RESTRICT", " ")):
            self.capture(flags={**EFFECTIVE, field: value})
            report = self.cli(*self.args, status=1)
            self.assertEqual(report["issues"][0]["kind"], "blank")
            self.assertEqual(report["packages"][FETCHLOG][0]["values"][field], value)

    def test_declared_owners_only(self):
        rows = [dict(cpv=GCC, **EFFECTIVE), dict(cpv=CONFIG, **EFFECTIVE)]
        self.capture(packages=rows, owners={"/usr/lib64/unknown": GLIBC})
        report = self.cli(*self.args, "--owner", CONFIG, status=1)
        self.assertEqual(set(report["packages"]), {FETCHLOG, CONFIG})
        (issue,) = report["issues"]
        self.assertEqual((issue["kind"], issue["cpv"]), ("absent package", GLIBC))
        self.assertEqual(issue["capture"], FETCHLOG)
        report = self.cli(*self.args, "--all-installed", status=1)
        self.assertEqual(set(report["packages"]), {FETCHLOG, GCC, CONFIG})

    def test_conflicts_keep_installed_target_and_each_capture(self):
        # The compile phase need not install the target. A pre-existing VDB
        # row is separate evidence even for the exact same CPV.
        old = dict(cpv=FETCHLOG, LICENSE="GPL-2", USE="amd64", RESTRICT="test")
        owner = dict(cpv=GCC, **EFFECTIVE)
        self.capture(packages=[old, owner], owners={"/lib": GCC})
        self.capture(GENROMFS, packages=[dict(owner, RESTRICT="mirror")], owners={"/lib": GCC})
        report = self.cli(*self.args, "--cpv", GENROMFS, status=1)
        self.assertEqual(report, self.cli("--cpv", GENROMFS, *self.args, status=1))
        self.assertEqual(len(report["packages"][FETCHLOG]), 2)
        self.assertEqual([r["capture"] for r in report["packages"][GCC]], [FETCHLOG, GENROMFS])
        self.assertEqual(
            {(i["cpv"], i["field"]) for i in report["issues"] if i["kind"] == "mismatch"},
            {(FETCHLOG, k) for k in terms.FIELDS} | {(GCC, "RESTRICT")},
        )

    def test_invalid_or_ambiguous(self):
        self.cli("--captures", self.root, "--cpv", "../x-1", error="exact")
        self.cli(*self.args, "--cpv", FETCHLOG, error="duplicate")
        self.cli(*self.args, "--owner", GCC, "--owner", GCC, error="duplicate")
        row = dict(cpv=GCC, **EFFECTIVE)
        self.capture(packages=[row, row])
        self.cli(*self.args, error="duplicate")
        for value in (None, False, 0, [], "x\0y"):
            self.capture(flags=dict(EFFECTIVE, RESTRICT=value))
            self.cli(*self.args, error="invalid RESTRICT")
        effective, installed = self.capture(flags=dict(EFFECTIVE, cpv=GENROMFS))
        self.cli(*self.args, error="target mismatch")
        effective.write_bytes(b'{"RESTRICT":"","RESTRICT":"test"}')
        self.cli(*self.args, error="duplicate")
        installed.write_text(json.dumps(dict(target=GENROMFS, packages=[])))
        self.cli(*self.args, error="target mismatch")

    def test_files(self):
        effective, installed = self.capture()
        out = self.root / "report.json"
        self.cli(*self.args, "--out", out)
        self.assertEqual(out.stat().st_mode & 0o777, 0o600)
        before = out.read_bytes()
        self.assertEqual(json.loads(before), self.cli(*self.args))
        self.cli(*self.args, "--out", out, error="File exists")
        self.assertEqual(out.read_bytes(), before)
        effective.unlink()
        effective.symlink_to(installed)
        self.cli(*self.args, error="symlinks")
        effective.unlink()
        self.cli(*self.args, error="effective.json")

    def test_independently_pinned_recipes(self):
        def pinned(name, data):
            path = self.root / name
            path.write_text(json.dumps(data))
            return hashlib.sha256(path.read_bytes()).hexdigest(), path

        target = pinned("recipes.json", [dict(cpv=FETCHLOG, effective=EFFECTIVE)])
        base = pinned("base-recipes.json", [dict(cpv=GCC, flags=EFFECTIVE)])
        self.capture(packages=[dict(cpv=GCC, **EFFECTIVE)])
        args = [*self.args, "--owner", GCC, "--recipes", *target, "--base-recipes", *base]
        report = self.cli(*args)
        self.assertEqual(report["sha256"]["review/recipes.json"], target[0])
        self.assertFalse(report["packages"][GCC][0]["in_input_owners"])
        self.assertEqual(report["packages"][GCC][1]["source"], "review/base-recipes.json#/0/flags")
        self.capture(packages=[dict(cpv=GCC, LICENSE="GPL-2", USE="")])
        report = self.cli(*args, status=1)
        self.assertEqual(
            {(i["kind"], i["field"]) for i in report["issues"]},
            {("mismatch", "LICENSE"), ("mismatch", "USE"), ("missing", "RESTRICT")},
        )
        self.assertIsNone(report["packages"][GCC][0]["values"]["RESTRICT"])
        self.cli(*self.args, "--recipes", "0" * 64, target[1], error="SHA-256 mismatch")
        base[1].write_text("[]")
        self.cli(*args, error="SHA-256 mismatch")

    def test_other_version_is_not_a_match(self):
        self.capture()
        recipes = self.root / "recipes.json"
        recipes.write_text(json.dumps([dict(cpv=FETCHLOG + "-r1", effective=EFFECTIVE)]))
        digest = hashlib.sha256(recipes.read_bytes()).hexdigest()
        report = self.cli(*self.args, "--recipes", digest, recipes, status=1)
        self.assertEqual(
            report["issues"],
            [dict(kind="absent package", cpv=FETCHLOG, source="review/recipes.json")],
        )

    def test_vdb_pin_and_missing_vs_empty_members(self):
        base = self.root / "base.tar"
        rows = [dict(cpv=GCC, **EFFECTIVE), dict(cpv=GLIBC, **EFFECTIVE)]
        self.capture(packages=rows)
        args = [*self.args, "--all-installed", "--base-tar", base]
        with tarfile.open(base, "w") as archive:
            for cpv in (GCC, GLIBC):
                for key, value in EFFECTIVE.items():
                    if cpv == GLIBC and key == "RESTRICT":
                        continue
                    data = (value + "\n").encode()
                    entry = tarfile.TarInfo(f"./var/db/pkg/{cpv}/{key}")
                    entry.size = len(data)
                    archive.addfile(entry, BytesIO(data))
        self.cli(*args, error="SHA-256 mismatch")
        with patch.dict(terms.DIGESTS, {"base.tar": hashlib.sha256(base.read_bytes()).hexdigest()}):
            report = self.cli(*args, status=1)
            self.assertEqual(report["packages"][GCC][-1]["empty"], ["RESTRICT"])
            self.assertEqual(report["packages"][GLIBC][-1]["missing"], ["RESTRICT"])
            (issue,) = report["issues"]
            self.assertEqual(issue["source"], f"base.tar#var/db/pkg/{GLIBC}/")
            self.assertEqual(issue["kind"], "missing")

    def test_untrusted_manifest(self):
        (self.root / "SHA256SUMS").write_text("0" * 64 + "  recipes.json\n")
        self.cli("--public-part", self.root, error="SHA-256 mismatch")


@unittest.skipUnless(os.getenv("RESTRICTIONS_FIXTURE"), "needs local public indexes")
class Pilot(CLI):
    def setUp(self):
        super().setUp()
        root = Path(os.environ["RESTRICTIONS_FIXTURE"])
        self.pilot = root / "pilot"
        self.sources = root / "sources"
        self.release = root / "release/packages.parquet"
        self.public = ["--public-part", self.pilot, "--sources", self.sources]

    def test_real_part(self):
        report = self.cli(*self.public, status=1)
        self.assertEqual(report["sha256"]["pilot/SHA256SUMS"], terms.MANIFEST)
        self.assertEqual(report["pins"]["sources"], terms.SOURCES)
        self.assertEqual(len(report["sha256"]), 9)
        self.assertEqual(set(report["packages"]), {FETCHLOG, GENROMFS, PORTAGE, GCC, CONFIG, GLIBC})
        for cpv in (FETCHLOG, GENROMFS):
            rows = report["packages"][cpv]
            self.assertEqual([r["values"] for r in rows[:2]], [EFFECTIVE, EFFECTIVE])
            self.assertEqual([r["empty"] for r in rows[:2]], [["RESTRICT"]] * 2)
        self.assertEqual(len(report["issues"]), 4)
        self.assertEqual({i["cpv"] for i in report["issues"]}, {PORTAGE, GCC, CONFIG, GLIBC})
        for issue in report["issues"]:
            self.assertEqual((issue["kind"], issue["field"]), ("missing", "RESTRICT"))
            self.assertTrue(issue["source"].startswith("pilot/base-recipes.json#"))
        for cpv in (GCC, GLIBC):
            self.assertEqual(len(report["configurations"][cpv]), 4)

    def test_release_cannot_fill_installed_gaps(self):
        # Reconstruct the JSON shape from real public rows. These are not
        # the original private files. No RESTRICT is supplied for the VDB.
        base = json.loads((self.pilot / "base-recipes.json").read_bytes())
        rows = [dict(cpv=r["cpv"], **r["flags"]) for r in base]
        self.capture(packages=rows)
        report = self.cli(
            *self.args,
            "--all-installed",
            *self.public,
            "--release-packages",
            self.release,
            status=1,
        )
        for cpv, restriction in ((GCC, "test"), (GLIBC, "test"), (CONFIG, "")):
            rows = report["packages"][cpv]
            observed = [
                (r["source"], r["values"]["RESTRICT"]) for r in rows if "RESTRICT" in r["values"]
            ]
            self.assertEqual([v for _, v in observed], [None, None, restriction])
            self.assertTrue(observed[-1][0].startswith("release/"))
        release = next(r for r in report["packages"][CONFIG] if r["source"].startswith("release/"))
        self.assertEqual(release["possibly_defaulted"], ["RESTRICT"])
        self.assertIn(
            dict(cpv=PORTAGE, kind="absent package", source="release/packages.parquet"),
            report["issues"],
        )

    def test_real_target_and_mismatches(self):
        targets = json.loads((self.pilot / "recipes.json").read_bytes())
        for row in targets:
            self.capture(row["cpv"], flags=row["effective"])
        args = [*self.args, "--cpv", GENROMFS, *self.public, "--release-packages", self.release]
        self.assertEqual(self.cli(*args)["issues"], [])
        self.capture(flags=dict(EFFECTIVE, USE="unseen", RESTRICT="fetch", LICENSE="GPL-2"))
        report = self.cli(*args, status=1)
        self.assertEqual(
            {i["field"] for i in report["issues"] if i["kind"] == "mismatch"}, set(terms.FIELDS)
        )
        self.assertIn("no matching USE configuration", [i["kind"] for i in report["issues"]])
        self.capture(flags={"LICENSE": "GPL-2+"})
        report = self.cli(*args, status=1)
        self.assertEqual(report["packages"][FETCHLOG][0]["missing"], ["USE", "RESTRICT"])

    @unittest.skipUnless(os.getenv("RESTRICTIONS_BASE"), "needs pinned public base.tar")
    def test_pinned_vdb(self):
        report = self.cli(*self.public, "--base-tar", os.environ["RESTRICTIONS_BASE"], status=1)
        self.assertEqual(len(report["issues"]), 5)
        self.assertEqual({issue["kind"] for issue in report["issues"]}, {"missing"})
        for cpv in (PORTAGE, GCC, CONFIG, GLIBC):
            (vdb,) = [r for r in report["packages"][cpv] if r["source"].startswith("base.tar#")]
            expected = None if cpv == CONFIG else "test"
            self.assertEqual(vdb["values"]["RESTRICT"], expected)
            self.assertEqual(vdb["empty"], [])

    @unittest.skipUnless(os.getenv("RESTRICTIONS_BASE"), "needs pinned public base.tar")
    def test_real_use_difference(self):
        # Recorded by collect.py on the pinned base. The release target
        # of this exact version enabled an additional flag.
        iputils = {
            "cpv": "net-misc/iputils-20250605-r4",
            "LICENSE": "BSD GPL-2+",
            "RESTRICT": "test",
            "USE": "abi_x86_64 amd64 arping caps elibc_glibc kernel_linux nls suid",
        }
        self.capture(packages=[iputils])
        report = self.cli(
            *self.args,
            "--all-installed",
            "--base-tar",
            os.environ["RESTRICTIONS_BASE"],
            "--release-packages",
            self.release,
            status=1,
        )
        cpv = iputils["cpv"]
        self.assertEqual(report["issues"], [dict(cpv=cpv, kind="mismatch", field="USE")])
        captured, installed, release = report["packages"][cpv]
        self.assertEqual(captured["values"], installed["values"])
        base_flags = set(installed["values"]["USE"].split())
        self.assertNotIn("filecaps", base_flags)
        self.assertEqual(set(release["values"]["USE"].split()), base_flags | {"filecaps"})

    def test_modified_files(self):
        for name in ("SHA256SUMS", "provenance.json", "recipes.json", "base-recipes.json"):
            (self.root / name).write_bytes((self.pilot / name).read_bytes())
        with (self.root / "recipes.json").open("ab") as output:
            output.write(b" ")
        self.cli("--public-part", self.root, error="SHA-256 mismatch: pilot/recipes.json")
        self.capture()
        self.cli(
            *self.args,
            "--release-packages",
            self.pilot / "packages.parquet",
            error="SHA-256 mismatch",
        )
        self.cli(*self.args, "--sources", self.pilot, error="SHA-256 mismatch")


if __name__ == "__main__":
    unittest.main()
