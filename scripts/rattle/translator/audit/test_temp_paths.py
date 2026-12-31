import tempfile
import unittest
from pathlib import Path
import os

import temp_paths as paths
from verified import tree_hash


class TempPaths(unittest.TestCase):
    def test_no_residue_or_shared_names(self):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            for name, value in paths.SURVIVORS.items():
                path = root / os.fsdecode(name)
                path.write_bytes(value)
                path.chmod(0o600)
            paths.outputs(root)
            for corrupt in ("residue", "survivor", "permission", "shared", "link"):
                with self.subTest(corrupt=corrupt):
                    extra = root / "scratch"
                    old = root / "old"
                    if corrupt == "residue":
                        extra.write_bytes(b"")
                        extra.chmod(0o600)
                    elif corrupt == "survivor":
                        old.write_bytes(b"original")
                    elif corrupt == "permission":
                        old.chmod(0o644)
                    elif corrupt == "shared":
                        extra.hardlink_to(old)
                    else:
                        old.rename(extra)
                        old.symlink_to(extra)
                    with self.assertRaises(ValueError):
                        paths.outputs(root)
                    if old.is_symlink():
                        old.unlink()
                    extra.unlink(missing_ok=True)
                    old.write_bytes(paths.SURVIVORS[b"old"])
                    old.chmod(0o600)

    def test_header_only(self):
        with tempfile.TemporaryDirectory() as folder:
            base = Path(folder)
            ref = base / "rust-reference/src"
            old, new = (prefix / "file/mod.rs" for prefix in (ref, base / "src"))
            for p in (old, new):
                p.parent.mkdir(parents=True)
            old.write_bytes(b"impl Deref for TempPath {\n    type Target = Path;\n\n"
                            b"    fn deref(&self) -> &Path {\n        &self.path\n    }\n}\n")
            new.write_bytes(b"impl<'x> ::core::ops::DerefUnsized<'x> for TempPath {\n    type Ref = &'x Path;\n\n"
                            b"    fn deref(&'x self) -> Self::Ref {\n        &self.path\n    }\n}\n")
            change = dict(rule="standard unsized dereference", owner="TempPath", file="file/mod.rs", target="Path",
                          form="Path", byte=0, mutable=False, lifetime="'x", rust_reference_sha256=tree_hash(ref))
            entry = dict(transformations=[change])
            paths.view(entry, base)
            for field, value in (("mutable", True), ("byte", 1), ("rust_reference_sha256", "stale"), ("form", "OsStr")):
                with self.subTest(field=field), self.assertRaises(ValueError):
                    paths.view(dict(transformations=[{**change, field: value}]), base)
            new.write_bytes(new.read_bytes().replace(b"&self.path", b"todo!()"))
            with self.assertRaises(ValueError):
                paths.view(entry, base)


if __name__ == "__main__":
    unittest.main()
