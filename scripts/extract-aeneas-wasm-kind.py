#!/usr/bin/env python3
"""Extract WebAssembly output requests, interface and link policy, and lazy diagnostics."""

import argparse
import csv
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "crates/bald-wasm-output-kind/src"
CATALOG = ROOT / "scripts/wasm-kind-aeneas-mutations.tsv"
CASES = [
    "OutPie", "OutBoth", "OutEntry", "OutFull", "OutSlot",
    "OutTable", "OutMaximum", "OutMemory", "OutComma", "OutCopy",
    "OutThread", "OutOrder", "OutLimit", "OutRead", "OutStop",
    "OutStrip", "OutGc", "OutEmpty", "OutDebug", "OutRule",
    "OutWorker",
]


def catalog():
    with CATALOG.open(newline="") as stream:
        rows = list(csv.DictReader(stream, delimiter="\t", quoting=csv.QUOTE_NONE))
    if [row.get("case") for row in rows] != CASES:
        raise ValueError("missing, duplicate or unexpected output-kind mutation")
    for row in rows:
        if (set(row) != {"case", "file", "before", "after", "clean", "mutant"}
                or not all(row.values()) or row["file"] not in {"lib", "memory", "table", "link"}
                or row["before"] == row["after"] or row["clean"] == row["mutant"]):
            raise ValueError(f"invalid output-kind mutation {row}")
    return rows


def project(edit=None):
    def source(module):
        text = (SOURCE / f"{module}.rs").read_text()
        if edit is not None and edit["file"] == module:
            if text.count(edit["before"]) != 1:
                raise ValueError(f"missing or ambiguous Rust fragment {edit['case']}")
            text = text.replace(edit["before"], edit["after"])
        return text

    # Preserve the module boundaries. The outer namespace keeps the
    # three Requests types distinct after name shortening in the backend.
    text = source("lib")
    for name in ("link", "memory", "table"):
        declaration = f"pub mod {name};"
        if text.count(declaration) != 1:
            raise ValueError(f"missing or ambiguous module {name}")
        text = text.replace(declaration, f"pub mod {name} {{\n{source(name)}\n}}")
    # Concrete roots also make the iterator producer's read count observable.
    return "pub mod policy_input {\n" + text + "}\nuse policy_input::*;\n" + """
pub fn init() -> Requests {
    Requests::default()
}
pub fn event(q: &mut Requests, flag: Flag) {
    q.apply(flag)
}
pub fn output(q: Requests) -> (bool, Result<OutputKind, Conflict>) {
    (q.prefer_shared_libraries(), q.resolve())
}
pub fn details(k: OutputKind) -> (bool, bool, bool, Option<&'static str>) {
    (k.relocatable(), k.shared(), k.pic(), k.default_entry())
}
pub fn extent(base: u64, entries: u64, wide: bool) -> Result<table::Extent, &'static str> {
    table::Extent::new(base, entries, wide)
}
pub fn address(t: table::Extent, offset: u64, k: u8) -> (u64, u64, Option<u64>) {
    (t.base(), t.minimum(), t.relocation(offset, k))
}
pub fn setup(t: table::Requests, q: Requests, cooperative: bool) -> Result<table::Configured, table::Conflicts> {
    t.configure(q, cooperative)
}
pub fn validate(c: table::Configured) -> Result<table::Policy, &'static str> {
    c.for_link()
}
pub fn policy(p: table::Policy, all: bool, minimum: u64) -> (bool, bool, Option<u64>) {
    (p.imported(), p.exported(all), p.maximum(minimum))
}
pub fn connection<'a>(
    q: Requests,
    m: memory::Requests<'a>,
    t: table::Requests,
    f: ThreadRequests,
) -> Result<Interfaces<'a>, InterfaceConflicts> {
    q.interfaces(m, t, f)
}
pub fn offer<'a>(m: &mut memory::Requests<'a>, import: bool, source: Option<&'a str>) {
    if import { m.import(source) } else { m.export(source) }
}
pub fn explain(e: InterfaceConflicts) -> Vec<&'static str> {
    e.messages().collect()
}
pub fn limited(xs: Vec<&'static str>, limit: usize) -> Vec<&'static str> {
    limit_errors(xs.into_iter(), limit).collect()
}

pub fn prepare<'a>(
    o: link::LinkOptions<'a>,
    q: Requests,
    t: table::Configured,
) -> Result<link::Validated, link::Errors<'a>> {
    o.validate(q, t)
}
pub fn combine(e: Option<link::Errors>, w: Vec<&'static str>) -> Vec<&'static str> {
    link::Errors::with_workers(e, w.into_iter()).collect()
}
pub fn imported<'a>(m: &'a memory::Interface<&str>) -> (bool, Option<(&'a str, &'a str)>, Option<&'a str>) {
    (m.imported(), m.import(), m.export())
}
pub fn own(m: memory::Interface<&str>) -> memory::Interface<Box<str>> {
    m.into_owned()
}
pub fn after(m: &memory::Interface<Box<str>>) -> (bool, Option<(&str, &str)>, Option<&str>) {
    (m.imported(), m.import(), m.export())
}

pub enum Line {
    Diagnostic(usize, usize),
    Notice(&'static str),
}
impl From<&'static str> for Line {
    fn from(message: &'static str) -> Self {
        Self::Notice(message)
    }
}
pub fn stream(length: usize, budget: usize) -> impl Iterator<Item = Line> {
    let mut consumed = 0;
    let input = (0..length).map(move |i| {
        consumed += 1;
        Line::Diagnostic(i, consumed)
    });
    limit_errors(input, budget)
}
pub fn hint(length: usize, budget: usize) -> (usize, Option<usize>) {
    stream(length, budget).size_hint()
}
pub fn debug(strip: &mut link::Strip) {
    strip.strip_debug()
}
pub fn policy_flags(sec: link::Sections) -> (bool, bool, bool) {
    (sec.strips_all(), sec.strips_debug(), sec.compressed())
}

pub fn defaults(entry: Option<&str>, compress: bool, gc: Option<bool>) -> (link::LinkOptions<'_>, table::Configured) {
    (
        link::LinkOptions { entry, compress, gc, ..link::LinkOptions::default() },
        table::Configured::Ready(table::Policy::default()),
    )
}
pub fn workers(partitions: bool, jobs: bool) -> impl Iterator<Item = &'static str> {
    partitions.then_some("partitions").into_iter().chain(jobs.then_some("jobs"))
}

pub fn memory_init() -> memory::Requests<'static> {
    memory::Requests::default()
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
    Path("kind.rs").write_text(project(edit))


if __name__ == "__main__":
    main()
