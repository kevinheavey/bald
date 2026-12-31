"""Check that original direct imports cannot be inferred from missing bindings."""
import json
from pathlib import Path
from subprocess import CompletedProcess
import tempfile
import unittest
from unittest.mock import patch

import linux_capture as capture
import linux_imports as audit


class OriginalImports(unittest.TestCase):
    def test_checked_integer_constants(self):
        def check(rows):
            return audit.parse((rows + "complete\tlibc\n").encode())["constants"]
        a = "constant\t\tMIN\ti8\t-128\n"
        b = "constant\tinner\tMIN\tusize\t18446744073709551615\n"
        self.assertEqual(check(a + b), {
            "MIN": {"type": "i8", "value": "-128"},
            "inner::MIN": {"type": "usize", "value": "18446744073709551615"}})
        for invalid in [a + a, a.replace("i8", "u8"), a.replace("-128", "128"), a.replace("-128", "-129"),
                        a.replace("-128", "01"), a.replace("i8", "i128"), b.replace("615", "616"),
                        b.replace("usize", "isize"), a.replace("i8\t", "")]:
            with self.subTest(invalid=invalid), self.assertRaises(ValueError):
                check(invalid)

    def test_calls_and_unknowns(self):
        rows = (b"constant\tunix\tOK\ti32\t1\n"
                b"function\tunix\tread\tu32\ti32\n"
                b"linked\tunix\talias\tu32\ti32\tread\n"
                b"variadic\tunix\tfcntl\ti32,i32\ti32\ti32\n"
                b"unsupported\tapi::other\n"
                b"complete\tlibc\n")
        result = audit.parse(rows)
        self.assertEqual(result["symbols"], ["fcntl", "read"])
        self.assertEqual(result["unsupported"], ["api::other"])
        self.assertFalse(result["unloaded"])
        self.assertTrue(audit.parse(b"unloaded\tlibc\ncomplete\tlibc\n")["unloaded"])
        for data in (b"", rows[:-2], rows.replace(b"\talias", b""), rows.replace(b"linked", b"wrapper-call"),
                     b"unloaded\tlibc\n" + rows, rows.replace(b"read", b"bad symbol")):
            with self.subTest(data=data), self.assertRaises(ValueError):
                audit.parse(data)

    def test_recheck_keeps_original_extern_name_and_output(self):
        with tempfile.TemporaryDirectory() as name:
            folder = Path(name)
            script = folder / "src.rs"
            script.touch()
            metadata = folder / "lib.rmeta"
            metadata.touch()
            capture.setup(folder, audit.TARGET, {"sample": [str(script), "other_name"]}, folder)
            inputs = ["--crate-name", "sample", "--target", audit.TARGET, "--out-dir", str(folder),
                      "--emit=dep-info,metadata", "--extern", f"other_name={metadata}", str(script)]
            original = list(inputs)
            record = b"unloaded\tlibc\ncomplete\tlibc\n"
            with patch("linux_capture.subprocess.run", return_value=CompletedProcess([], 0, record)) as first, \
                 patch("linux_capture.subprocess.check_output", return_value=record) as second:
                capture.collect(folder, inputs)
            self.assertEqual(original, inputs)
            normal = first.call_args.args[0]
            withheld = second.call_args.args[0]
            self.assertIn(f"other_name={metadata}", normal)
            out = folder / "records/sample"
            self.assertIn(f"other_name={out}/missing.rmeta", withheld)
            self.assertEqual(capture.option(normal, "--out-dir"), str(out))
            self.assertEqual((out / "withheld").read_bytes(), record)
            with self.assertRaises(ValueError):
                capture.collect(folder, inputs + ["--test"])
            with self.assertRaises(ValueError):
                capture.collect(folder, inputs + ["--extern", f"other_name={metadata}"])

    def test_report_binds_every_consumer_to_the_exact_provider(self):
        with tempfile.TemporaryDirectory() as name:
            folder = Path(name)
            root = folder / "records/client"
            root.mkdir(parents=True)
            meta = folder / "lib.rmeta"
            alternate = folder / "other.rmeta"
            for p in (meta, alternate):
                p.touch()
            (root / "extern").write_text(str(meta))
            (root / "records").write_bytes(b"function\tunix\tread\tu32\ti32\ncomplete\tlibc\n")
            direct = dict(workspace_dependencies=["client"], workspace_dependencies_without_record=["client"],
                          workspace_consumers={}, workspace_inactive_dependencies=[])
            with patch("linux_imports.check_artifacts", return_value=meta), \
                 patch("linux_imports.linux_std.public_functions", return_value={"read"}), \
                 patch("linux_imports.WORKSPACE", folder):
                linux = folder / "library/std/src/os/linux.rt"
                linux.parent.mkdir(parents=True)
                linux.touch()
                result = audit.inventory(folder, direct, {})
                self.assertEqual(result["symbols"], ["read"])
                self.assertEqual(result["exact_names"], ["read"])
                self.assertEqual(result["without_binding_record"], ["client"])
                for changes in [dict(workspace_dependencies=[]), dict(workspace_consumers={"client": []}),
                                dict(workspace_inactive_dependencies=["client"])]:
                    with self.assertRaises(ValueError):
                        audit.inventory(folder, {**direct, **changes}, {})
                (root / "extern").write_text(str(alternate))
                with self.assertRaises(ValueError):
                    audit.inventory(folder, direct, {})


if __name__ == "__main__":
    unittest.main()
