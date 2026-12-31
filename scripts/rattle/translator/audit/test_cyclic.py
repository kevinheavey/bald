"""Check the instrumentation and lockfile constraints of the private owner audit."""
from pathlib import Path
import tempfile
import tomllib
import unittest

import cyclic as audit


class Cyclic(unittest.TestCase):
    def test_same_client(self):
        helper = audit.TEMPLATE.read_text()
        for name in audit.EXPECTED:
            source = audit.CLIENTS[name].read_text()
            local = audit.client(source, helper)
            self.assertEqual(local.count(helper), 1)
            self.assertNotIn(audit.IMPORT, local)
            self.assertIn("__BaldCyclicOwner::new_cyclic", local)
            for bad in [source.replace(audit.IMPORT, ""), source + audit.IMPORT, audit.IMPORT + "\nArc::new()"]:
                with self.assertRaises(ValueError):
                    audit.client(bad, helper)

    def test_control_variants(self):
        helper = audit.TEMPLATE.read_text()
        model = audit.model_source(helper)
        self.assertIn("::loom::sync::atomic::", model)
        self.assertNotIn("::core::sync::atomic::", model)
        self.assertEqual(model.count("_allocation:"), 2)
        controls = audit.controls(model)
        self.assertEqual(set(controls), {"publish", "upgrade", "last_owner", "implicit_observer"})
        self.assertEqual(len(set(controls.values()) | {model}), 5)
        for variant in controls.values():
            with self.assertRaises(ValueError):
                audit.controls(variant)
        for bad in [helper.replace("Box::new(Slot {", "Box::new(Other {"), helper + helper]:
            with self.assertRaises(ValueError):
                audit.model_source(bad)

    def test_pinned_registry(self):
        lock = tomllib.loads((audit.ROOT.parents[2] / "Cargo.lock").read_text())["package"]
        loom, = [p for p in lock if p["name"] == "loom" and p["version"] == "0.7.3"]
        with tempfile.TemporaryDirectory() as name:
            root = Path(name)
            path = root / "Cargo.lock"
            valid = (f'[[package]]\nname="loom"\nversion="0.7.3"\nsource="{loom["source"]}"\n'
                     f'checksum="{loom["checksum"]}"\n')
            path.write_text(valid)
            audit.pinned_dependencies(root)
            for bad in [valid.replace("0.7.3", "0.7.2"), valid.replace(loom["checksum"], "0" * 64),
                        valid + '[[package]]\nname="other"\nversion="1.0.0"\n']:
                path.write_text(bad)
                with self.assertRaises(ValueError):
                    audit.pinned_dependencies(root)
