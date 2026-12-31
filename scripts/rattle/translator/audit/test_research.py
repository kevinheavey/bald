"""Only ordinary theorem-action failures permit the separate runtime audit."""
import unittest

from research import failures


def action(target):
    return (f"ERROR: BUILD.bazel:2:5: Checking the theorem of {target} failed: (Exit 1): "
            "rattle failed: error executing RattleTheorem command\n")


class FailureTests(unittest.TestCase):
    def test_a_failed_cache_write_is_not_a_proof_failure(self):
        for error in ["no checked file could be written for module X", "No space left on device (os error 28)",
                      "internal compiler error", "out of memory", "Permission denied (os error 13)"]:
            log = action("//worker:worker") + "error: " + error + "\nfound 1 error\n"
            with self.subTest(error=error), self.assertRaises(RuntimeError):
                failures(log)

    def test_group_test_and_ordinary_targets_separately(self):
        ordinary = "//worker:worker"
        tests = ordinary + ".tests"
        log = (action(ordinary) + "error: no rule proves this statement\nfound 68 errors\n"
               + action(tests) + "error: nothing named `dep` is in scope\n" * 2
               + "found 2 errors\nERROR: Build did NOT complete successfully\n")
        parsed = failures(log)
        self.assertEqual(parsed[ordinary], {"test_configuration": False,
                                            "unresolved_names": [], "errors": 68})
        self.assertEqual(parsed[tests], {"test_configuration": True,
                                         "unresolved_names": ["dep"], "errors": 2})

    def test_refuse_unrelated_or_incomplete_diagnostics(self):
        header = action("//worker:worker")
        count = "found 1 error\n"
        valid = header + count
        for log in ["", header, count, header + header + count, valid + valid,
                    header + "found 0 errors\n", count + header,
                    valid + "ERROR: bad action\n", valid + count,
                    valid.replace("RattleTheorem", "RattleInterface"),
                    valid.replace("Exit 1", "Exit 137")]:
            with self.subTest(log=log), self.assertRaises(RuntimeError):
                failures(log)
