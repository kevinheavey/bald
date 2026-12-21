#!/usr/bin/env python3
"""Extract WebAssembly unresolved-symbol policy and missing-export diagnostics."""

import argparse
import csv
from pathlib import Path
from textwrap import indent

ROOT = Path(__file__).resolve().parents[1]
CATALOG = ROOT / "scripts/wasm-unresolved-aeneas-mutations.tsv"
CASES = [
    "FlagReplace", "FlagWarn", "FlagHidden", "FlagAllow", "FlagImport", "FlagBad", "FlagDynamic",
    "ExportReport", "ExportHard", "ExportCap", "ExportZero", "ExportQuiet", "ExportFatal", "ExportSink",
]


def catalog():
    with CATALOG.open(newline="") as stream:
        rows = list(csv.DictReader(stream, delimiter="\t", quoting=csv.QUOTE_NONE))
    if [row.get("case") for row in rows] != CASES:
        raise ValueError("missing, duplicate or unexpected unresolved-symbol mutation")
    for row in rows:
        if (set(row) != {"case", "file", "before", "after", "clean", "mutant"}
                or not all(row.values()) or row["file"] not in SOURCES
                or row["before"] == row["after"] or row["clean"] == row["mutant"]):
            raise ValueError(f"invalid unresolved-symbol mutation {row}")
    return rows


SOURCES = {
    "policy": "bald-wasm-unresolved/src/lib.rs",
    "options": "bald-wasm-options/src/lib.rs",
    "diagnostics": "bald-args-diagnostics/src/lib.rs",
    "select": "bald-wasm-select/src/select.rs",
}


def extract(text, start, end):
    if text.count(start) != 1:
        raise ValueError(f"missing or ambiguous Rust definition {start}")
    first = text.index(start)
    return text[first:text.index(end, first) + len(end)]


def methods(group, names):
    return "".join(extract(group, f"    pub fn {name}(", "\n    }\n") for name in names)


def project(edit=None):
    source = {key: (ROOT / "crates" / path).read_text() for key, path in SOURCES.items()}
    source["options"] = methods(source["options"], [
        "reports_unresolved", "warns_unresolved", "errors_unresolved", "ignore_undefined",
        "import_dynamic",
    ])
    source["diagnostics"] = methods(source["diagnostics"], ["warnings_are_errors", "silenced"])
    source["select"] = extract(source["select"], "pub fn missing_export(", "\n}\n")
    if edit is not None:
        key = edit["file"]
        if source[key].count(edit["before"]) != 1:
            raise ValueError(f"missing or ambiguous Rust fragment {edit['case']}")
        source[key] = source[key].replace(edit["before"], edit["after"])

    # Keep the complete policy, the five option readers and the decision
    # body. Only the diagnostic boundary needs different types. Model the
    # two relaxed loads with the observed bits and record the warning call
    # separately from the error queue. Keep the formatted text in two
    # pieces so we can check the exact operands at both formatting sites.
    signature, body = source["select"].split(") {\n", 1)
    for before, after in (
        ("missing_export(", "missing_export<'a>("),
        ("&bald_args_diagnostics::Diagnostics,", "&mut bald_args_diagnostics::Diagnostics<'a>,"),
        ("name: &str,", "name: &'a str,"),
        ("Vec<String>", "Vec<Report<'a>>"),
    ):
        if signature.count(before) != 1:
            raise ValueError(f"unexpected missing_export signature at {before}")
        signature = signature.replace(before, after)
    return source["policy"] + """
pub fn fresh() -> Requests<'static> {
    Requests::default()
}
pub fn event<'a>(q: &mut Requests<'a>, f: Flag<'a>) {
    q.apply(f)
}
pub fn query(q: Requests<'_>) -> Result<Policy, &str> {
    q.resolve()
}

pub struct Settings {
    pub error_limit: usize,
}
pub struct Options {
    pub unresolved: Policy,
    pub diagnostics: Settings,
}
impl Options {
""" + source["options"] + """}

pub fn flags(policy: Policy) -> (bool, bool, bool, bool, bool) {
    let o = Options { unresolved: policy, diagnostics: Settings { error_limit: 0 } };
    (
        o.reports_unresolved(),
        o.warns_unresolved(),
        o.errors_unresolved(),
        o.ignore_undefined(),
        o.import_dynamic(),
    )
}

pub struct Report<'a> {
    pub prefix: &'static str,
    pub name: &'a str,
}

pub mod bald_args_diagnostics {
    use super::Report;
    pub enum Ordering {
        Relaxed,
    }
    pub struct Flag(pub bool);
    impl Flag {
        pub fn load(&self, _: Ordering) -> bool {
            self.0
        }
    }
    pub struct Diagnostics<'a> {
        pub fatal: Flag,
        pub quiet: Flag,
        pub sent: Option<Report<'a>>,
    }
    impl<'a> Diagnostics<'a> {
""" + indent(source["diagnostics"], "    ") + """
        pub fn warn(&mut self, msg: Report<'a>) {
            assert!(self.sent.is_none());
            self.sent = Some(msg);
        }
    }
}
""" + signature + """) {
    macro_rules! format {
        ("symbol exported via --export not found: {name}") => {
            Report { prefix: "symbol exported via --export not found: ", name }
        };
    }
    macro_rules! format_args {
        ($msg:tt) => { format!($msg) };
    }
""" + body + """
pub fn route<'a>(
    policy: Policy,
    limit: usize,
    fatal: bool,
    quiet: bool,
    name: &'a str,
    mut errors: Vec<Report<'a>>,
) -> (Vec<Report<'a>>, Option<Report<'a>>) {
    use bald_args_diagnostics::{Diagnostics, Flag};
    let o = Options { unresolved: policy, diagnostics: Settings { error_limit: limit } };
    let mut d = Diagnostics { fatal: Flag(fatal), quiet: Flag(quiet), sent: None };
    missing_export(&o, &mut d, name, &mut errors);
    (errors, d.sent)
}
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--case", choices=CASES)
    args = parser.parse_args()
    rows = catalog()
    if args.check:
        clean = project()
        for row in rows:
            if project(row) == clean:
                raise ValueError(f"unreachable edit {row['case']}")
        return
    edit = next((r for r in rows if r["case"] == args.case), None)
    Path("unresolved.rs").write_text(project(edit))


if __name__ == "__main__":
    main()
