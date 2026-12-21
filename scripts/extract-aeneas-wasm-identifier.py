#!/usr/bin/env python3
"""Extract WebAssembly build-ID options, literal bytes and section framing."""

import argparse
import csv
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "crates/bald-wasm-binary/src"
CATALOG = ROOT / "scripts/wasm-identifier-aeneas-mutations.tsv"
CASES = [
    "IdBare", "IdAlias", "IdError", "IdDigit", "IdSingle", "IdPair", "IdSlice",
    "IdLength", "IdMarker", "IdName", "IdPayload", "IdTail",
]


def catalog():
    with CATALOG.open(newline="") as stream:
        rows = list(csv.DictReader(stream, delimiter="\t", quoting=csv.QUOTE_NONE))
    if [row.get("case") for row in rows] != CASES:
        raise ValueError("missing, duplicate or unexpected build-ID mutation")
    for row in rows:
        if (set(row) != {"case", "file", "before", "after", "clean", "mutant"}
                or not all(row.values()) or row["file"] not in {"build_id", "binary"}
                or row["before"] == row["after"] or row["clean"] == row["mutant"]):
            raise ValueError(f"invalid build-ID mutation {row}")
    return rows


def project(edit=None):
    def source(module):
        text = (SOURCE / f"{module}.rs").read_text()
        if edit is not None and edit["file"] == module:
            if text.count(edit["before"]) != 1:
                raise ValueError(f"missing or ambiguous Rust fragment {edit['case']}")
            text = text.replace(edit["before"], edit["after"])
        return text

    # Keep field layout, option updates, style selection, literal parsing
    # and the two section writers. Result<T, E> in these declarations is
    # the standard enum with both arguments explicit. Exclude formatting,
    # first-party callers and the later computation of identifier values.
    s = source("build_id")
    text = s[s.index("#[derive(Clone, Debug)]"):s.index("impl fmt::Display")]
    text += s[s.index("fn hex_pair("):s.index("    pub fn append(")] + "}\n"
    b = source("binary")
    text += b[b.index("pub fn uint_len("):b.index("#[cfg(test)]\nmod uint_header_tests")]
    return text + """
pub fn apply<'a>(req: Request<'a>, target: &mut Option<BuildId>) -> Result<(), StyleError<'a>> {
    req.apply_to(target)
}
pub fn choose<'a>(req: &mut Request<'a>, opt: Option<&'a str>) {
    req.select(opt);
}
pub fn empty() -> Request<'static> { Request::default() }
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
    Path("ident.rs").write_text(project(edit))


if __name__ == "__main__":
    main()
