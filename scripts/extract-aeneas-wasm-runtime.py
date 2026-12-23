#!/usr/bin/env python3
"""Extract the successful WebAssembly option assignments and the backend readers."""

import argparse
import csv
import runpy
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
CATALOG = ROOT / "scripts/wasm-runtime-aeneas-mutations.tsv"
SOURCES = {"readers", "symbols", "gc", "shared", "install"}
CASES = [
    "RtShared", "RtGc", "RtMerge", "RtDynamic", "RtMode", "RtReport", "RtLlvm", "RtDebug", "RtKeep",
    "RtEntry", "RtOptional", "RtUndefined", "RtExplicit", "RtBulk", "RtStartup", "RtGlobal", "RtIndex", "RtBit",
    "RtName", "RtPic", "RtThreads",
]


def catalog():
    with CATALOG.open(newline="") as stream:
        rows = list(csv.DictReader(stream, delimiter="\t", quoting=csv.QUOTE_NONE))
    if [row.get("case") for row in rows] != CASES:
        raise ValueError("missing, duplicate or unexpected runtime mutation")
    for row in rows:
        if (set(row) != {"case", "file", "before", "after", "clean", "mutant"}
                or not all(row.values()) or row["file"] not in SOURCES
                or row["before"] == row["after"] or row["clean"] == row["mutant"]):
            raise ValueError(f"invalid runtime mutation {row}")
    return rows


def rust_item(text, marker, end):
    if text.count(marker) != 1:
        raise ValueError(f"missing or ambiguous Rust item {marker}")
    start = text.index(marker)
    return text[start:text.index(end, start) + len(end)]


def structure(text, name, fields):
    item = rust_item(text, f"pub struct {name} {{", "\n}\n")
    lines = [rust_item(item, f"    pub {field}: ", "\n") for field in fields]
    return f"pub struct {name} {{\n" + "".join(lines) + "}\n"


def project(edit=None):
    # Compose the same policy modules and concrete roots as the output checks.
    kind = runpy.run_path(str(ROOT / "scripts/extract-aeneas-wasm-kind.py"))
    policy = kind["project"]()
    source = ROOT / "crates/bald-wasm-options/src"
    lib = (source / "lib.rs").read_text()
    gc = (source / "gc.rs").read_text()
    args = (ROOT / "crates/bald-wasm-args/src/lib.rs").read_text()
    methods = [
        "keep_custom", "keep_metadata", "relocatable", "shared", "pic", "shared_memory",
        "cooperative_threading", "command_dtors", "multithreaded", "stack_pointer",
        "stack_pointer_name", "tls_base", "tls_base_name", "startup_tls_base",
    ]
    module = structure(lib, "ModuleOptions", ["kind", "entry", "gc", "merge_data_segments"])
    options = structure(lib, "Options", [
        "module", "sections", "keep_sections", "threading", "exports", "undefined",
        "export_dynamic", "export_all", "export_if_defined", "table",
    ])
    readers = "".join(rust_item(lib, f"    pub fn {name}(", "\n    }\n") for name in methods)
    first = lib.rindex("#[derive", 0, lib.index("pub enum SyntheticGlobal"))
    symbols = lib[first:lib.index("\n}", lib.index("impl AbiSymbol")) + 2]
    # This is the successful path. Preserve the selected assignments in
    # order, including the input consumed by LinkOptions::validate.
    fields = [
        "module.entry", "sections", "module.kind", "table", "module.gc", "module.merge_data_segments",
        "export_dynamic", "threading",
    ]
    assignments = [rust_item(args, f"    opts.{field} = ", ";\n") for field in fields]
    if assignments != sorted(assignments, key=args.index):
        raise ValueError("the backend installation order changed")
    shared = rust_item(args, "    link.shared_memory = ", ";\n")
    validation = "let validated = match (link.validate(output, interfaces.table), backend)"
    if args.count(validation) != 1 or not args.index(shared) < args.index(validation) < args.index(assignments[0]):
        raise ValueError("the validation path changed")
    fragments = {
        "readers": readers,
        "symbols": symbols,
        "gc": gc,
        "shared": shared,
        "install": "".join(assignments),
    }
    if edit is not None:
        key = edit["file"]
        if fragments[key].count(edit["before"]) != 1:
            raise ValueError(f"missing or ambiguous Rust fragment {edit['case']}")
        fragments[key] = fragments[key].replace(edit["before"], edit["after"])
    return policy + """
pub mod runtime {
use crate::policy_input as bald_wasm_output_kind;
use crate::policy_input::{OutputKind, Threading};
use std::borrow::Cow;
use std::collections::HashSet;

""" + module + options + """
impl Options {
""" + fragments["readers"] + """}
""" + fragments["symbols"] + """
pub mod gc {
""" + fragments["gc"] + """}
}
use policy_input as output;
use runtime as bald_wasm_options;
use runtime::{AbiSymbol, Options, SyntheticGlobal};

pub fn runtime_initial() -> (memory::Requests<'static>, table::Requests) {
    (Default::default(), Default::default())
}

pub fn runtime_link(
    interfaces: &Interfaces<'_>,
    gc: Option<bool>,
    strip: link::Strip,
    compress: bool,
) -> link::LinkOptions<'static> {
    let mut link = link::LinkOptions { gc, strip, compress, ..Default::default() };
""" + fragments["shared"] + """    link
}

pub struct Overrides {
    pub merge: Option<bool>,
    pub dynamic: Option<bool>,
}

pub fn runtime_install(
    mut opts: Options,
    interfaces: Interfaces<'_>,
    validated: link::Validated,
    print_gc: bool,
    toggle: Overrides,
) -> Options {
    let explicit_merge_data_segments = toggle.merge;
    let explicit_export_dynamic = toggle.dynamic;
""" + fragments["install"] + """    opts
}

pub fn runtime_abi(o: &Options, slot: usize) -> (u8, bool, &'static str) {
    let sym = AbiSymbol::ALL[slot];
    (sym.bit(), sym.present(o), sym.name(o))
}

pub fn runtime_start(o: &Options, globals: &[(SyntheticGlobal, bool)]) -> bool {
    o.startup_tls_base(globals)
}

pub fn runtime_cmd(o: &Options, used: bool) -> bool {
    o.command_dtors(used)
}

pub fn runtime_custom(o: &Options, s: &str) -> bool {
    o.keep_custom(s)
}

pub fn runtime_metadata(o: &Options, s: &str) -> bool {
    o.keep_metadata(s)
}

pub fn runtime_gc(o: &Options) -> (bool, bool) {
    (o.module.gc.enabled(), o.module.gc.reports())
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
