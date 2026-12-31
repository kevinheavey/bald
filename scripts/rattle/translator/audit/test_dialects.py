"""Negative controls for the native helper comparisons."""
from pathlib import Path
from subprocess import CompletedProcess
import tempfile
import unittest
from unittest.mock import patch

from dialects import check_mir
from error_views import evaluate, expected_rows
from vector_ops import normalize, source_address


class Dialects(unittest.TestCase):
    @patch("dialects.subprocess.run")
    def test_reject_control_must_fail_in_the_expected_file_for_the_right_reason(self, run):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "lib.rs"
            module = root.with_name("table.rt")
            expected = ("table.rt", {"missing method": 1, "implicit bound": 2})

            def observe(status, file, errors):
                body = "".join(f"error: {e}\n --> {file}:1:2\n" for e in errors)
                run.return_value = CompletedProcess([], status, stderr=body)
                check_mir(root, "probe", 2024, reject=expected)

            causes = ["implicit bound", "missing method", "implicit bound, since another issue"]
            observe(1, module, causes)
            for status, file, messages in [
                (0, module, causes), (1, root, causes), (-9, module, causes),
                (1, module, causes[:-1]), (1, module, [*causes, "unrelated"]),
                (1, module, ["implicit bound missing method", "implicit bound", "other"]),
            ]:
                with self.assertRaises(RuntimeError):
                    observe(status, file, messages)
            root.with_suffix(".mir").write_bytes(b"stale")
            with self.assertRaises(ValueError):
                check_mir(root, "lib", 2024)

    @patch("vector_ops.subprocess.check_output")
    def test_only_relocated_identical_source_tag_is_ignored(self, listing):
        with tempfile.TemporaryDirectory() as tmp:
            image = Path(tmp) / "one" / "client" / "bin"
            image.parent.mkdir(parents=True)
            tag = b"one/client/src/main.rs"
            data = bytes([len(tag)]) + tag
            listing.return_value = "  6 .rodata  00000040  00003000 00003000 00000004  2**12\n"
            image.write_bytes(b"prefix" + data + bytes(64 - len(data) - 2))
            addr = source_address(image)
            self.assertEqual(addr, 0x3002)
            first = "lea    -0x13924(%rip),%rsi        # 3002 <_table_built_in-0x110>"
            second = "lea    -0x13794(%rip),%rsi        # 3192 <_table_built_in-0x110>"
            self.assertEqual(normalize(first, addr), normalize(second, 0x3192))
            self.assertEqual(normalize(first, addr + 1), first)
            self.assertNotEqual(normalize(first, addr), normalize(second.replace("rsi", "rdi"), 0x3192))
            self.assertNotEqual(normalize(first, addr), normalize(second.replace("lea", "mov"), 0x3192))
            for invalid in [data + data, data[1:], bytes([len(tag) - 1]) + tag, data.replace(b"one", b"two")]:
                image.write_bytes(b"prefix" + invalid + bytes(62 - len(invalid)))
                with self.assertRaises(ValueError):
                    source_address(image)

    @patch("error_views.subprocess.run")
    def test_chain_output_and_second_repetition_are_required(self, run):
        reference = expected_rows()
        self.assertEqual(len(reference.splitlines()), 257)
        ok = CompletedProcess([], 0, stdout=reference, stderr=b"")
        wrong = reference.replace(b"invalid-input", b"invalid-invocation", 1)
        self.assertNotEqual(reference, wrong)
        for output, errors in [(wrong, b""), (reference, b"diagnostic"), (reference[:-1], b"")]:
            run.side_effect = [ok, CompletedProcess([], 0, stdout=output, stderr=errors)]
            with self.assertRaises(RuntimeError):
                evaluate("client", reference)
