"""Report validation of Bald outputs independently from upstream test coverage."""

from collections import Counter
import json
import os
from pathlib import Path

from mutations import Mutations


def environment(validator, directory, targets):
    # Only validate the named corpus executables. Compiler probes and build
    # helpers can have entirely different layouts and may be deleted by make.
    return {"UPSTREAM_VALIDATOR": str(validator),
            "UPSTREAM_TARGETS": json.dumps([str(directory / name) for name in targets])}


def check_records(records, expected):
    programs = {}
    for name in expected:
        digest, result = records[name]
        if not result or result.get("status") not in {"verified", "unsupported", "contradiction", "error"}:
            raise SystemExit(f"Missing validator result for {name}")
        programs[name] = {"sha256": digest, **result}
    return programs


class Report:
    def __init__(self, path, *, require_verified=False):
        self.require_verified = require_verified
        self.path = path
        self.projects = {}
        self.rows = []
        self.mutations = Mutations() if os.environ.get("UPSTREAM_MUTATIONS") == "1" else None
        self.totals = Counter(verified=0, unsupported=0, contradiction=0, error=0)

    def add(self, project, programs):
        counts = Counter(result["status"] for result in programs.values())
        self.totals.update(counts)
        self.projects[project] = {"linked": len(programs), "programs": programs, "upstream_checks": "passed"}
        self.path.parent.mkdir(parents=True, exist_ok=True)
        totals = {"linked": sum(self.totals.values()), **self.totals}
        report = {"projects": self.projects, "totals": totals}
        if self.mutations:
            self.mutations.add(project, programs)
            report["mutations"] = self.mutations.totals()
        self.path.write_text(json.dumps(report, indent=2) + "\n")
        self.rows.append(self.row(project, counts))
        print(f"{project}: {counts['verified']}/{len(programs)} verified by bald-validate, "
              f"{counts['unsupported']} unsupported, {counts['contradiction']} contradictions, "
              f"{counts['error']} errors", flush=True)
        for name, result in programs.items():
            if result["status"] != "verified":
                print(f"{project}/{name}: {result['reason']}", flush=True)

    @staticmethod
    def row(label, counts):
        return (f"| {label} | {sum(counts.values())} | {counts['verified']} | {counts['unsupported']} "
                f"| {counts['contradiction']} | {counts['error']} | passed |")

    def finish(self):
        if not self.projects:
            raise SystemExit("No completed checks")
        table = ["### Bald executable validation", "",
                 "| Project | Linked | Verified | Unsupported | Contradictions | Errors | Upstream checks |",
                 "| --- | ---: | ---: | ---: | ---: | ---: | --- |", *self.rows]
        if len(self.projects) > 1:
            table.append(self.row("Total", self.totals))
        if self.mutations:
            table.extend(["", *self.mutations.table()])
        text = "\n".join(table) + "\n\n"
        print(text, f"Per-program results: {self.path}")
        if summary := os.environ.get("GITHUB_STEP_SUMMARY"):
            with Path(summary).open("a") as stream:
                stream.write(text)
        if self.totals["contradiction"] or self.totals["error"]:
            raise SystemExit("bald-validate found contradictions or could not complete a check")
        if self.require_verified and self.totals["unsupported"]:
            raise SystemExit(f"bald-validate does not support {self.totals['unsupported']} required program(s)")
        if self.mutations:
            self.mutations.finish()
