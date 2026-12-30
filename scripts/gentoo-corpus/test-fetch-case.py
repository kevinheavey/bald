#!/usr/bin/env python3
"""Check local packs and pinned release references without using the network."""
import importlib.util
from pathlib import Path
import tempfile
import unittest
from unittest.mock import MagicMock, patch

spec = importlib.util.spec_from_file_location("fetch_case", Path(__file__).with_name("fetch-case.py"))
fetch = importlib.util.module_from_spec(spec)
spec.loader.exec_module(fetch)


class TestDebugPacks(unittest.TestCase):
    def test_local_pack(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp, "data/pack-00001.tar")
            path.parent.mkdir()
            path.write_bytes(b"abcdef")
            self.assertEqual(fetch.get(tmp, "data/pack-00001.tar", 2, 3), b"cde")

    @patch("urllib.request.urlopen")
    def test_release_range(self, open_url):
        response = MagicMock(status=206)
        response.read.return_value = b"xyz"
        open_url.return_value.__enter__.return_value = response
        for base in (".", "https://example.org/debug"):
            self.assertEqual(fetch.get(base, "release/data/pack-00002.tar", 512, 3), b"xyz")
            request = open_url.call_args.args[0]
            self.assertEqual(request.full_url, fetch.RELEASE_PACK_ROOT + "/data/pack-00002.tar")
            self.assertEqual(request.get_header("Range"), "bytes=512-514")

    @patch("urllib.request.urlopen")
    def test_bad_reference(self, open_url):
        for path in ("release/../data/pack-00001.tar", "release/https://example.org/file",
                     "release/data/pack-00001.tar?revision=latest"):
            with self.assertRaises(ValueError):
                fetch.get(".", path, 0, 1)
        open_url.assert_not_called()


if __name__ == "__main__":
    unittest.main()
