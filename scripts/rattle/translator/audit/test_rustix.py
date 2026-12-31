"""The two runtimes reject embedded NULs differently."""
from hashlib import sha256
import json
import signal
import subprocess
import tempfile
import unittest
from pathlib import Path

from unittest.mock import patch

from rustix import NUMERIC, PANIC, check_result, process, process_products
import verified


def result(code=0, out=b"", error=b""):
    return subprocess.CompletedProcess(["api"], code, out, error)


class PublicApiTests(unittest.TestCase):
    def test_borrowed_child_must_use_the_same_helper_and_parameter(self):
        with tempfile.TemporaryDirectory() as folder, patch.object(verified, "WORKSPACE", Path(folder)):
            root = Path(folder)

            def publish(stage, name):
                label = f"//bald_translated/{verified.tree_hash(stage)}/{name}"
                dest = root / label.removeprefix("//")
                dest.parent.mkdir(parents=True, exist_ok=True)
                stage.rename(dest)
                return label

            for kind in ["process", "command"]:
                helper = root / "helper"
                name = f"rt_{kind}"
                site = dict(path="pid.rs", calls=1, replacement=f"::{name}::Child")
                edit = dict(rule="borrowed child process ID", fixed_width=True, classification="foreign",
                            sites=[site])
                files = [("src/lib.rt", "source_sha256", "lib.rt")]
                if kind == "command":
                    files += [("host.rs", "host_sha256", "host.rs"), ("proofs/Lib.antt", "proofs_sha256", "proofs/Lib.antt")]
                    edit["parameters"] = [dict(unit="rustix", function="::pid::{impl#0}::from_child",
                                               index=0, handle="child")]
                for path, digest, source in files:
                    target = helper / path
                    target.parent.mkdir(parents=True, exist_ok=True)
                    body = (verified.ROOT / "src/command" / source).read_bytes()
                    target.write_bytes(body)
                    edit[digest] = sha256(body).hexdigest()
                label = edit["library"] = publish(helper, name)
                probes = {f"{kind}-probe.json": dict(label=label, status=dict(stage="passed MIR"))}

                def check():
                    crate = root / "crate"
                    crate.mkdir()
                    (crate / f"{kind}-dependency.json").write_text(json.dumps(edit))
                    entry = dict(label=publish(crate, "rustix"), transformations=[edit])
                    return process(probes.__getitem__, entry)

                self.assertEqual(check(), label)
                if kind == "command":
                    edit["parameters"][0]["index"] = 1
                    with self.assertRaisesRegex(ValueError, "parameter"):
                        check()
                    edit["parameters"][0]["index"] = 0
                site["replacement"] = "::other::Child"
                with self.assertRaisesRegex(ValueError, "handle changed"):
                    check()

    def test_helper_without_tests_still_needs_library_checks(self):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder) / "rt_process"
            for suffix in [".theorem", ".typing"]:
                root.with_suffix(suffix).write_bytes(b"library")
            with self.assertRaises(ValueError):
                process_products(root)
            root.with_suffix(".tests.theorem").touch()
            process_products(root)
            for suffix in [".theorem", ".typing"]:
                root.with_suffix(suffix).write_bytes(b"")
                with self.assertRaises(ValueError):
                    process_products(root)
                root.with_suffix(suffix).write_bytes(b"library")

    def test_exact_numbers_and_pinned_processor(self):
        data = NUMERIC + b"cpu 3\n"
        check_result(result(out=data), 3, invalid=False, translated=True)
        for changed in [result(out=data[:-1]), result(out=data.replace(b"e0", b"E0")),
                        result(out=NUMERIC + b"cpu 4\n"), result(101, data), result(0, data, b"error")]:
            with self.assertRaises(RuntimeError):
                check_result(changed, 3, invalid=False, translated=True)

    def test_expected_signal_and_diagnostic(self):
        message = b"panicked at main.rs:2:3:\n" + PANIC + b"\n"
        for translated, code in [(False, 101), (True, -signal.SIGILL)]:
            check_result(result(code, error=message), 0, invalid=True, translated=translated)
            for changed in [result(0, error=message), result(code, error=b"aborted"), result(code, error=message * 2),
                            result(code, b"continued", message), result(-signal.SIGSEGV, error=message),
                            result(101 if translated else -signal.SIGILL, error=message)]:
                with self.assertRaises(RuntimeError):
                    check_result(changed, 0, invalid=True, translated=translated)


if __name__ == "__main__":
    unittest.main()
