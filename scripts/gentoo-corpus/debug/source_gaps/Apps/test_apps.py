"""Offline tests for the Apps resolver."""

import hashlib
import tempfile
import unittest
from pathlib import Path

import resolve as apps


def package(cp, version="1", use=""):
    return dict(cp=cp, cpv=f"{cp}-{version}", use=use, restrict="", license="MIT")


class AppsTest(unittest.TestCase):
    def test_exact_difference(self):
        release = ["app-admin/a-1", "app-admin/a-2", "app-text/b-1", "app-misc/c-1",
                   "app-misc/c-1", "app-misc-extra/d-1"]
        debug = [dict(cpv=c, build_ok=True, bfd_exit=0, cases=n)
                 for c, n in [(release[0], 2), (release[1], 0)]]
        self.assertEqual(apps.missing(release, debug, {"app-text/b-1", "app-misc/c-2"}),
                         {"app-admin/a-2", "app-misc/c-1"})

    def test_release_selection(self):
        row = package("app-misc/jpipe", "0.2.0-r1")
        self.assertEqual(apps.select(row, "", {}), ["jpipe-0.2.0.tar.gz", "jpipe-0.2.0-deps.tar.xz"])
        self.assertEqual(apps.select(dict(row, use="python"), "", {}), ["jpipe-0.2.0.tar.gz"])
        recipe = 'CRATES="\n foo-bar@1.2.3\n"\nSRC_URI="${CARGO_CRATE_URIS}"'
        self.assertEqual(apps.select(package("app-misc/jf"), recipe, {}),
                         ["jf-1.gh.tar.gz", "foo-bar-1.2.3.crate"])
        self.assertEqual(apps.select(package("app-misc/siegfried"), "", {}),
                         ["siegfried-1.gh.tar.gz", "siegfried-1-deps.tar.xz", "siegfried-1-data.zip"])

    def test_restricted_before_download(self):
        row = package("app-admin/a")
        for restriction, recipe in [("fetch", ""), ("", 'RESTRICT+="\n mirror"'),
                                    ("", 'RESTRICT="bindist"')]:
            jobs, plans, blocked = apps.plan([dict(row, restrict=restriction)],
                                            {"app-admin/a/a-1.ebuild": recipe.encode()})
            self.assertFalse(jobs or plans)
            self.assertIn(row["cpv"], blocked)

    def test_manifest_and_stage(self):
        row = package("app-misc/a")
        data = b"abc"
        name = "a-1.tar.gz"
        manifest = (f"DIST {name} 3 BLAKE2B {hashlib.blake2b(data).hexdigest()} "
                    f"SHA512 {hashlib.sha512(data).hexdigest()}")
        files = {"app-misc/a/a-1.ebuild": b"EAPI=8", "app-misc/a/Manifest": manifest.encode()}
        jobs, _, _ = apps.plan([row], files)
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            url = next(apps.mirrors.locations(name, {}))
            path = apps.mirrors.cached(root, url, name)
            path.parent.mkdir(parents=True)
            path.write_bytes(data)
            item = apps.mirrors.archive(root, name, {}, jobs[name])
            apps.stage(root, root, row, files, [dict(item, cpv=row["cpv"], license="MIT")])
            dest = root / row["cpv"]
            self.assertEqual((dest / "build/distfiles" / name).read_bytes(), data)
            self.assertEqual(apps.pq.read_schema(dest / "sources.parquet"), apps.sources.SOURCE_SCHEMA)
            path.write_bytes(b"bad")
            with self.assertRaisesRegex(ValueError, "BLAKE2B"):
                apps.mirrors.verify(path, jobs[name], None)

    def test_local_source_requires_file(self):
        row = package("app-text/manpager")
        files = {"app-text/manpager/manpager-1.ebuild": b"EAPI=7"}
        with self.assertRaisesRegex(ValueError, "no sources"):
            apps.plan([row], files)
        files["app-text/manpager/files/manpager.c"] = b"int main(void) {}"
        self.assertEqual(apps.plan([row], files), ({}, {"app-text/manpager-1": []}, {}))


if __name__ == "__main__":
    unittest.main()
