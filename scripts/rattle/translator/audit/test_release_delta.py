"""A net gain must never obscure losing a previous pass."""
from copy import deepcopy
import unittest

from release_delta import build_records, compare, outcomes


def example():
    def item(kind, deps, external=False):
        return dict(classification=kind, dependencies=deps, external=external, eligible=kind != "unsupported",
                    blockers=[], transformations=[])
    packages = {
        "c": item("partial bindings", [], True),
        "api": item("experimental", ["c"]),
        "bad": item("identity", [], True),
        "blocked": item("compatibility", ["bad"]),
        "absent": item("unsupported", ["blocked"]),
    }
    packages["api"]["transformations"].append({"classification": "foreign"})
    plan = dict(eligible_count=4, packages=packages)
    probes = {"c": dict(stage="partial bindings", label="c", mir=True), "api": dict(stage="passed MIR"),
              "bad": dict(stage="interface"), "blocked": dict(stage="blocked")}
    packages["c"]["label"] = "c"
    records = {k: dict(stage=v["stage"], known_blockers=[] if k in ("api", "c") else ["bad"])
               for k, v in probes.items()}
    records["absent"] = dict(stage="blocked before generation", known_blockers=["bad"])
    progress = dict(generated_libraries=3, generated_bindings=1, passed_mir=1, workspace_passed=1,
                    external_passed=0, unchanged=0, automatic_rewrites=1, manual=0, direct_failures=1,
                    dependency_blocked=2)
    counts = {"workspace": {"passed MIR": 1, "blocked": 1, "blocked before generation": 1},
              "external": {"interface": 1, "partial bindings": 1}}
    return plan, probes, dict(packages=records, selected=5, generated=4, totals=counts, progress=progress,
                              native_declarations=0, partial_bindings=1)


class ReleaseDelta(unittest.TestCase):
    def test_build_scripts_follow_the_unit_without_sorting_link_directives(self):
        a = dict(package_id="local", target=True, link_directives=["one", "two"], stdout_sha256="a"*64)
        b = dict(a, target=False, stdout_sha256="b"*64)
        self.assertEqual(build_records([a, b]), build_records([b, a]))
        records, outputs = build_records([a, b])
        self.assertEqual(outputs, ["b"*64, "a"*64])
        self.assertNotEqual(records, build_records([dict(a, link_directives=["two", "one"]), b])[0])
        for entries in ([a, a], [b, b], [dict(b, target=0)], [dict(a, package_id="")]):
            with self.assertRaises(ValueError):
                build_records(entries)

    def test_count_selected(self):
        plan, probes, coverage = example()
        result = outcomes(plan, probes, coverage)
        self.assertEqual(result["selected"], 5)
        self.assertEqual(result["passed"], {"api"})
        self.assertEqual(result["foreign"], {"api"})

    def test_reconstruct_progress_for_earlier_captures(self):
        plan, probes, coverage = example()
        expected = coverage.pop("progress")
        self.assertEqual(outcomes(plan, probes, coverage)["progress"], expected)
        coverage["totals"]["workspace"]["passed MIR"] += 1
        with self.assertRaises(ValueError):
            outcomes(plan, probes, coverage)

    def test_terminal_executable_is_counted_separately_from_libraries(self):
        plan, probes, coverage = example()
        plan["packages"]["api"]["binaries"] = ["src/main.rs"]
        with self.assertRaises(ValueError):
            outcomes(plan, probes, coverage)
        coverage["progress"].update(generated_libraries=2, generated_binaries=1)
        self.assertEqual(outcomes(plan, probes, coverage)["progress"], coverage["progress"])
        coverage["progress"]["generated_binaries"] = True
        with self.assertRaises(ValueError):
            outcomes(plan, probes, coverage)

    def test_stale_or_partial(self):
        plan, probes, coverage = example()
        for item, key, value in [
                (coverage, "selected", 4), (plan, "eligible_count", 3),
                (coverage["progress"], "passed_mir", 2), (coverage["totals"]["workspace"], "blocked", 2),
                (coverage["packages"]["absent"], "known_blockers", ["blocked"]),
                (coverage["packages"]["c"], "stage", "passed MIR"), (probes["bad"], "stage", "passed MIR"),
                (probes["c"], "mir", False), (probes["c"], "mir", 1),
                (coverage, "partial_bindings", True), (coverage["progress"], "passed_mir", True),
                (coverage["totals"]["workspace"], "passed MIR", True),
                (plan["packages"]["api"], "dependencies", ["missing"]),
                (plan["packages"]["api"], "dependencies", ["c", "c"]),
                (plan["packages"]["api"], "external", 0), (plan["packages"]["api"], "eligible", 1), (probes["c"], "label", "swap"),
                (plan["packages"]["bad"], "eligible", False), (plan["packages"]["api"], "dependencies", ["bad"])]:
            with self.subTest(key=key, value=value):
                old, item[key] = item[key], value
                with self.assertRaises(ValueError):
                    outcomes(plan, probes, coverage)
                item[key] = old

    def test_regression_even_with_more_passes(self):
        old = dict(identity=dict(cargo="x", scripts=[dict(package_id="l", target=True)]), outputs=["a"],
                   summary=dict(run="before"), passed={"same", "lost", "export"}, foreign=set(), manual=set())
        new = deepcopy(old)
        lost = dict(stage="generation", known_blockers=["lost"])
        new.update(passed={"same", "one", "two", "export"}, stages={"lost": lost}, outputs=["b"],
                   foreign={"export", "one"}, manual={"same"}, summary=dict(run="after"))
        output = compare(old, new)
        self.assertEqual(output["gained"], ["one", "two"])
        self.assertEqual(output["lost"], {"lost": lost})
        self.assertEqual(output["retained_with_new_foreign_edits"], ["export"])
        self.assertEqual(output["previously_automatic_now_manual"], ["same"])
        self.assertEqual(output["build_script_stdout_changed"], old["identity"]["scripts"])
        new["identity"]["cargo"] = "y"
        with self.assertRaises(ValueError):
            compare(old, new)

