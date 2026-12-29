import io
from pathlib import Path
import tarfile
import tempfile
import unittest
from unittest.mock import patch

import retry


class MathDeps(unittest.TestCase):
    def test_mapping(self):
        self.assertEqual(set(retry.SOURCES), set(retry.DEPS))
        self.assertEqual(retry.DEPS["sci-libs/btf-1.2.6"], retry.DEPS["sci-libs/ldl-2.2.6-r1"])
        self.assertEqual(retry.DEPS["sci-libs/cgcode-1.0-r2"], retry.BLAS)
        self.assertIsNone(retry.DEPS["sci-mathematics/calc-2.13.0.1"])

    def test_wrong_archive(self):
        with tempfile.TemporaryDirectory() as tmp:
            cache = Path(tmp)
            (cache / (retry.BLAS[2] + ".gpkg")).write_bytes(b"wrong")
            with self.assertRaises(ValueError):
                retry.dependency(retry.BLAS, cache, False)

    def test_only_pinned_files(self):
        cpv = "sci-mathematics/calc-2.13.0.1"
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / cpv).mkdir(parents=True)
            (root / cpv / "unlisted").touch()
            src = root / cpv / "source"
            src.write_bytes(b"abc")
            digest = "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
            with patch.dict(retry.SOURCES, {cpv: {"source": digest}}):
                data = retry.inputs(cpv, root, root)
                with tarfile.open(fileobj=io.BytesIO(data)) as tar:
                    self.assertEqual(tar.getnames(), ["source", "build.sh", "bin/ld"])
                src.write_bytes(b"changed")
                with self.assertRaises(ValueError):
                    retry.inputs(cpv, root, root)


if __name__ == "__main__":
    unittest.main()
