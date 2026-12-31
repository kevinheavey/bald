from pathlib import Path
import unittest
from unittest.mock import patch

import linux_rename as audit
import rename_proof


class OrdinaryRenames(unittest.TestCase):
    def test_negative_controls_require_the_right_proof_failure(self):
        label = "//case/size/rt_rename"
        report = (
            f"Checking the theorem of {label}:rt_rename failed: error executing RattleTheorem command\n"
            "error: unsolved goals\n  --> case/size/rt_rename/src/lib.rt:17:1\n"
            "    goal terminated-requires-clause-bound, line 55 : length path.now < 4096\nfound 1 error\n"
        )
        rename_proof.rejection("size", label, report)
        for bad, good in (("RattleTheorem", "RattleBinary"), ("size/", "extra/"),
                          ("4096", "512"), ("src/lib.rt", "src/nul.rt"),
                          ("error: ", "error: unrelated\nerror: ")):
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                rename_proof.rejection("size", label, report.replace(bad, good))
        with self.assertRaises(ValueError):
            rename_proof.rejection("either", label, report)

    def test_an_isolated_probe_must_match_the_workspace_library(self):
        key = audit.LIBRARY
        crate = key.replace("-", "_")
        source = audit.ROOT.parents[2] / "crates" / key / "src/lib.rs"
        identity = "path+" + source.parents[1].as_uri() + "#1.1.0"
        target = dict(name=crate, kind=["lib"], crate_types=["lib"], src_path=str(source), edition="2024")
        unit = dict(target=target, platform=audit.TARGET, mode="build", pkg_id=identity,
                    profile={"name": "release"}, features=[], dependencies=[])
        entry = dict(package_id=identity, external=False, edition="2024", features=[],
                     dependencies=[], build_script=None, cargo_profile=unit["profile"].copy())
        plan = dict(action="probe", target=audit.TARGET, cargo_flags=["--release"],
                    roots=[key], packages={key: entry})
        cargo = dict(version=1, units=[unit], roots=[0])
        probes = {key: {"stage": "passed MIR"}}
        files = {"plan.json": plan, "cargo-units.json": cargo, "probes.json": probes}
        with patch("linux_rename.release_probe", return_value=({"status": "succeeded"}, files.__getitem__)):
            _, entries, expected = audit.standalone(Path("run"))
            self.assertEqual(entries[key], entry)
            self.assertEqual(expected[crate]["source"], str(source))
            for obj, name, value in (
                (target, "src_path", "lib.rs"), (unit, "features", ["extra"]),
                (entry, "dependencies", ["hidden"]), (entry, "cargo_profile", {"name": "dev"}),
                (probes[key], "stage", "generated"), (plan, "roots", ["other"]), (cargo, "roots", [1]),
            ):
                old = obj[name]
                obj[name] = value
                with self.subTest(name=name), self.assertRaises(ValueError):
                    audit.standalone(Path("run"))
                obj[name] = old


if __name__ == "__main__":
    unittest.main()
