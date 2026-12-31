"""Guard the independent iterator audit against stale or broadened inputs."""
from copy import deepcopy
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import automatic_iterators as subject


def example():
    marker = "__Width" + subject.digest(subject.PARAM.encode())[:10]
    before = (f"original\nstruct {marker}<const N:usize>;\n"
              f"trait {marker}Bound {{ const VALUE:usize; }}\n").encode()
    after = before + b"".join(
        f"impl {marker}Bound for {marker}<{n}> {{ const VALUE:usize = {n} - 1; }}\n".encode()
        for n in [1, 2, 8])
    width = dict(marker=marker, parameter=subject.PARAM, source="slice/windows.rs",
                 rule="checked const predecessor", validated=True, checked=["library", "test"],
                 selected_widths=[], additional_test_widths=[], output_sha256=subject.digest(before),
                 bounds=[{}, {}], tracked_references=69)
    edit = dict(source="slice/windows.rs", parameter=subject.PARAM, used=[1, 2, 8], added=[1, 2, 8],
                before=subject.digest(before), after=subject.digest(after))
    return width, edit, before, after


class Widths(unittest.TestCase):
    def test_literal_and_provenance(self):
        width, edit, before, after = example()
        subject.witness(width, edit, before, after)
        for key, value in (("selected_widths", [8]), ("additional_test_widths", [2]),
                           ("checked", ["library"]), ("validated", False), ("tracked_references", 68)):
            with self.assertRaises(ValueError):
                subject.witness({**width, key: value}, edit, before, after)
        for new in (after.replace(b"1 - 1;", b"1 - 2;"), after.replace(b"8>", b"9>"),
                    after + b"\n", after.replace(b"original", b"modified")):
            changed = dict(edit, after=subject.digest(new))
            with self.assertRaises(ValueError):
                subject.witness(width, changed, before, new)
        wrong = deepcopy(edit)
        wrong["added"].append(0)
        with self.assertRaises(ValueError):
            subject.witness(width, wrong, before, after)

    def test_only_the_witnesses_and_one_edge_change(self):
        width, edit, before, after = example()
        a = {"rayon": "lib_a", "bald-par": "par_a", "other": "same"}
        b = {"rayon": "lib_b", "bald-par": "par_b", "other": "same"}
        with tempfile.TemporaryDirectory() as tmp, patch.object(subject, "package", lambda label, _: Path(tmp) / label):
            for labels, data in [(a, before), (b, after)]:
                par = Path(tmp) / labels["bald-par"]
                par.mkdir()
                (par / "BUILD.bazel").write_text(f'deps = ["{labels["rayon"]}"]\n')
                for path in ["src", "rust-reference/src"]:
                    source = Path(tmp) / labels["rayon"] / path / subject.SOURCE
                    source.parent.mkdir(parents=True)
                    source.write_bytes(data)
            check = lambda: subject.check_packages(width, {"rayon": edit}, a, b)
            check()
            with self.assertRaises(ValueError):
                subject.check_packages(width, {"rayon": edit}, a, dict(b, other="changed"))
            for file in (source, par / "BUILD.bazel"):
                saved = file.read_bytes()
                file.write_bytes(saved + b"another change")
                with self.assertRaises(ValueError):
                    check()
                file.write_bytes(saved)
            check()


if __name__ == "__main__":
    unittest.main()
