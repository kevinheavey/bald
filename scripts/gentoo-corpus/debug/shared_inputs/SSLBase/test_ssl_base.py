import bz2
import hashlib
import io
import json
import os
import sys
import tarfile
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import ssl_base as ssl


class Ownership(unittest.TestCase):
    def fixture(self, dest="libssl.so.3", content=b"ssl", owner=ssl.CPV):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        path = Path(tmp.name) / "base.tar"
        with tarfile.open(path, "w") as archive:

            def add(name, data):
                entry = tarfile.TarInfo("./" + name)
                entry.size = len(data)
                archive.addfile(entry, io.BytesIO(data))

            rows = []
            for lib in ["ssl", "crypto"]:
                name = "usr/lib64/lib" + lib + ".so"
                link = tarfile.TarInfo("./" + name)
                link.type = tarfile.SYMTYPE
                link.linkname = dest if lib == "ssl" else "libcrypto.so.3"
                archive.addfile(link)
                add(name + ".3", content if lib == "ssl" else lib.encode())
                md5 = hashlib.md5(lib.encode(), usedforsecurity=False).hexdigest()
                rows.extend(
                    [f"sym /{name} -> lib{lib}.so.3 1", f"obj /{name}.3 {md5} 1"]
                )
            add(f"var/db/pkg/{owner}/CONTENTS", "\n".join(rows).encode())
        return path

    def test_aliases(self):
        paths = ssl.libraries(self.fixture())
        self.assertEqual(len(paths), 4)
        self.assertEqual(paths["/usr/lib64/libssl.so"]["sha256"], ssl.sha(b"ssl"))

    def test_changed_bytes_link_or_owner(self):
        for kwargs in [
            {"dest": "../libssl.so.3"},
            {"content": b"other"},
            {"owner": "dev-libs/openssl-3.5.8"},
        ]:
            with self.subTest(kwargs=kwargs), self.assertRaises(ValueError):
                ssl.libraries(self.fixture(**kwargs))

    def test_wrong_pilot(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "SHA256SUMS").write_text("untrusted")
            with self.assertRaisesRegex(ValueError, "SHA-256 mismatch"):
                ssl.provenance(root)

    def test_saved_restriction_and_archive(self):
        prefix = "var/db/pkg/" + ssl.CPV + "/"
        for restrict, name, error in [
            ("bindist", ssl.ARCHIVE, "conflicting RESTRICT"),
            ("test", ssl.ARCHIVE + ".asc", "installed archive mismatch"),
        ]:
            env = f'declare RESTRICT="{restrict}"\ndeclare -x A="{name}"\n'
            vdb = {
                prefix + k: b"value"
                for k in (
                    "BINPKGMD5",
                    "CFLAGS",
                    "CXXFLAGS",
                    "INHERITED",
                    "USE",
                    ssl.PF + ".ebuild",
                )
            }
            vdb[prefix + "environment.bz2"] = bz2.compress(env.encode())
            vdb[prefix + "RESTRICT"] = b"test"
            vdb[prefix + "LICENSE"] = b"Apache-2.0"
            with self.subTest(error=error), self.assertRaisesRegex(ValueError, error):
                ssl.recipe(vdb, {ssl.ARCHIVE: {"file": ssl.ARCHIVE}})

    @unittest.skipUnless(os.getenv("SSLBASE_CACHE"), "requires verified public inputs")
    def test_pinned_stage(self):
        import review_notices

        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp) / "out"
            digest = ssl.stage(Path(os.environ["SSLBASE_CACHE"]), out)
            self.assertEqual(
                digest,
                "0876f7d412a49695b22ed94787a043cf5ef5a6f6cdb8c9f44a4afdf7fe49cd72",
            )
            data = json.loads((out / "base-evidence.json").read_bytes())
            self.assertEqual(list(data["owners"]), [ssl.CPV])
            self.assertTrue(data["review_required"] and data["gaps"])
            owner = data["owners"][ssl.CPV]
            self.assertEqual(
                (owner["license"], owner["restrict"]), ("Apache-2.0", "test")
            )
            paths = data["installed_paths"][ssl.CPV]
            self.assertEqual(
                paths["/usr/lib64/libssl.so"]["sha256"],
                "66b2293f54581715c6751b44af3e11deaf4652fbee7ab7acc1b1799fd219e883",
            )
            self.assertEqual(
                paths["/usr/lib64/libcrypto.so"]["sha256"],
                "28ff11939c2abf901562fd4132fe7cbf91ab3a977f712a5533ea02ebc16f6b8c",
            )
            texts = [
                review_notices.checked(out, i["path"], i["sha256"])
                for i in owner["upstream"] + list(owner["texts"].values())
            ]
            for marker in (
                b"CRYPTOGAMS",
                b"KISA",
                b"Nokia",
                b"Google LLC",
                b"Apache License",
                b"Richard Levitte",
            ):
                self.assertIn(marker, b"".join(texts))
            self.assertEqual(
                ssl.sha(texts[0]),
                "7d5450cb2d142651b8afa315b5f238efc805dad827d91ba367d8516bc9d49e7a",
            )


if __name__ == "__main__":
    unittest.main()
