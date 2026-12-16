"""Score only deliberate wrong links with a verified control."""

from collections import Counter

FAMILIES = ("call_target", "rodata_reference", "entry_and_symbols", "load_permissions",
            "import_pair", "relative_pointers", "unwind_index", "startup_target",
            "frame_range", "versioned_imports", "lazy_binding", "startup_arrays")
# Require the full set of fields for each coordinated mutation.
COORDINATED = {"startup_target": 3, "frame_range": 3, "versioned_imports": 4,
               "lazy_binding": 6, "startup_arrays": 6}
OUTCOMES = ("detected", "survived", "unsupported", "not_applicable")


def counts():
    return Counter(dict.fromkeys(OUTCOMES, 0))


def valid_case(family, case):
    if not isinstance(case, dict) or case.get("status") not in OUTCOMES:
        return False
    if case["status"] == "not_applicable":
        return "edits" not in case
    if case["status"] != "survived":
        reason = case.get("reason")
        if not isinstance(reason, str) or not reason or "build id" in reason.lower():
            return False
    edits = case.get("edits")
    return (isinstance(edits, list) and bool(edits)
            and len(edits) == COORDINATED.get(family, len(edits))
            and all(isinstance(e, dict) and isinstance(e.get("offset"), int) and e["offset"] >= 0
                    and isinstance(e.get("before"), str) and isinstance(e.get("after"), str)
                    and e["before"] != e["after"] and len(e["before"]) == len(e["after"]) for e in edits))


class Mutations:
    def __init__(self):
        self.families = {name: counts() for name in FAMILIES}
        self.controls = 0
        self.errors = 0

    def add(self, project, programs):
        for name, result in programs.items():
            where = f"{project}/{name}"
            trial = result.get("mutations", {})
            if not isinstance(trial, dict):
                trial = {}
            cases = trial.get("cases", {})
            if result["status"] != "verified" or trial.get("control") != "verified":
                self.errors += 1
                print(f"{where}: no verified mutation control: {trial.get('reason') or result.get('reason')}")
                continue
            if (not isinstance(cases, dict) or cases.keys() != self.families.keys()
                    or not all(valid_case(k, c) for k, c in cases.items())
                    or all(case["status"] == "not_applicable" for case in cases.values())):
                self.errors += 1
                print(f"{where}: incomplete mutation evidence")
                continue
            self.controls += 1
            for family, case in cases.items():
                status = case["status"]
                self.families[family][status] += 1
                if status in {"survived", "unsupported"}:
                    print(f"{where}: {family} {status}: {case.get('reason') or case['edits']}", flush=True)

    def totals(self):
        total = counts()
        for family in self.families.values():
            total.update(family)
        return {"controls": self.controls, "errors": self.errors, "cases": total, "families": self.families}

    def table(self):
        totals = self.totals()
        rows = ["### ELF mutation results", "",
                f"{self.controls} clean controls passed. {self.errors} missing or invalid results.", "",
                "| Mutation | Tried | Detected | Survived | Unsupported | Not applicable |",
                "| --- | ---: | ---: | ---: | ---: | ---: |"]
        for label, counts_by_status in [*self.families.items(), ("Total", totals["cases"])]:
            tried = counts_by_status.total() - counts_by_status["not_applicable"]
            values = " | ".join(str(counts_by_status[name]) for name in OUTCOMES)
            rows.append(f"| {label} | {tried} | {values} |")
        return rows

    def finish(self):
        total = self.totals()["cases"]
        if self.errors or total["survived"] or total["unsupported"] or not total["detected"]:
            raise SystemExit("Mutation campaign incomplete or wrong links did not produce contradictions")
