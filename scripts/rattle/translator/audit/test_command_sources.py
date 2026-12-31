"""The adapter, its caller and its proof inputs travel together."""
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from verified import ROOT, command_sources


class Sources(unittest.TestCase):
    def test_all_inputs_and_digests_are_required(self):
        with TemporaryDirectory() as temp:
            base = Path(temp)
            record = {}
            files = {}
            for source, field in [("lib.rt", "source_sha256"), ("host.rs", "host_sha256"),
                                  ("proofs/Lib.antt", "proofs_sha256")]:
                file = base / ("src/lib.rt" if source == "lib.rt" else source)
                file.parent.mkdir(parents=True, exist_ok=True)
                body = (ROOT / "src/command" / source).read_bytes()
                file.write_bytes(body)
                files[field] = file
                record[field] = sha256(body).hexdigest()
            command_sources(base, record)
            for field, file in files.items():
                with self.subTest(field=field):
                    partial = record.copy()
                    del partial[field]
                    with self.assertRaisesRegex(ValueError, "changed command"):
                        command_sources(base, partial)
                    body = file.read_bytes()
                    file.write_bytes(b"")
                    with self.assertRaisesRegex(ValueError, "changed command"):
                        command_sources(base, {**record, field: sha256(b"").hexdigest()})
                    file.write_bytes(body)


if __name__ == "__main__":
    unittest.main()
