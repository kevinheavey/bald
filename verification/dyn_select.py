"""Extract Bald's retained-provider and version selection from dev MIR."""
import argparse
from copy import deepcopy
import hashlib
from pathlib import Path
import re
import subprocess
import tempfile

from relr_encode_mir import ROOT, check, functions

DEST = Path(__file__).with_name("DynSelectMir.lean")
CRATES = {
    "dso-selection-policy": "selected_metadata",
    "layout-dyn-common": "identities",
    "layout-dyn-loader": "retained_direct",
    "layout-dyn-strings": r"build_requirements::\{closure#1\}",
    "dso-definitions": "import_type",
    "dynamic": "definition|default_version",
}
PINS = {'selected_metadata': '58a39234413f7c0dc5320da2',
 'selected_metadata::{closure#0}': 'a71b1c183ae5d9ed61917e17',
 'selected_metadata::{closure#1}': '7b2ea583992ef747abbdcd0f',
 'selected_metadata::{closure#2}': '56de2b6f186604b2d2746448',
 'selected_metadata::{closure#2}::{closure#0}': '2420a0f2342937a1afb4c68f',
 'selected_metadata::{closure#3}': '3e6044f1ff995ea1a5f27d49',
 'selected_metadata::{closure#4}': 'bd63c808eb394431dc08cd7a',
 'selected_metadata::{closure#4}::{closure#0}': '7b0f43f1c665d67587b9e62c',
 'selected_metadata::{closure#4}::{closure#0}::promoted[0]: &DsoRefKind =': 'd24767fbd6b87eed2852c77e',
 'selected_metadata::{closure#4}::{closure#0}::{closure#0}': 'bf4bdf2a34c255aea334f03d',
 'selected_metadata::{closure#5}': '041002e07c5372b5e1b3e0bc',
 'identities': 'c3386a1705d0a9d09c08bd3e',
 'identities::{closure#0}': '61f08f1df290e6ce49685166',
 'retained_direct': 'e147d18b073daa647181a9d6',
 'retained_direct::{closure#0}': 'd66dca5bb4f241e372a4f237',
 'build_requirements::{closure#1}': '6f203d215f96086663307a03',
 'build_requirements::{closure#1}::{closure#0}': 'abd7a0939b78cbee10b42538',
 'build_requirements::{closure#1}::{closure#1}': 'd5cc793902e65255f39d2fc5',
 'import_type': '8572dfc504f3af63ce676af6',
 'definition': '72c03448cc7d1b4df03c9c05',
 'definition::{closure#0}': '5de91d2a9f8aad2102c02a69',
 'default_version': '5e575b79f2b1486ce0050e5c',
 'default_version::{closure#0}': 'e5f14ea5b21ee2a2b970c06c',
 'default_version::{closure#0}::promoted[0]: &&[u8; 2] =': 'd3fd472fc2d3ee82756b7e56'}


def read(root):
    bodies = {}
    for crate, pattern in CRATES.items():
        source = (root / (crate + ".mir")).read_text()
        for h, b in functions(source).items():
            name = re.sub(r"^(fn|const) (<impl at .*?>::)?", "", h.split("(")[0])
            if re.match(f"({pattern})(::|$)", name):
                check(name not in bodies, name)
                bodies[name] = b
    return bodies


def fingerprints(bodies):
    return {k: hashlib.sha256(repr(b).encode()).hexdigest()[:24] for k, b in bodies.items()}


def tree(g, start, leaves, inputs):
    """Follow conditional edges to projected normal returns, rejecting new paths."""
    def walk(pc, seen):
        if pc in leaves:
            return leaves[pc]
        check(pc not in seen, "cycle outside modeled iterator")
        seen = seen | {pc}
        edge = g[pc][-1]
        m = re.fullmatch(r"switchInt\((?:copy|move) (_\d+)\) -> \[(.*)\]", edge)
        if m:
            clauses = dict((k, int(v)) for k, v in re.findall(r"(\w+): bb(\d+)", m[2]))
            test, label = inputs[m[1]]
            yes, no = (label, "otherwise") if label else ("otherwise", "0")
            if label == "1" and "0" in clauses:
                no = "0"
            a, b = walk(clauses[yes], seen), walk(clauses[no], seen)
            return a if a == b else f"(if {test} then {a} else {b})"
        nxt = re.search(r"(?:goto -> |return: |success: )bb(\d+)", edge)
        check(nxt is not None, edge)
        return walk(int(nxt[1]), seen)
    return walk(start, set())


def generate(b):
    m = b["selected_metadata"]
    branch = tree(m, 0, {5: "Route.original", 14: ".drop", 15: ".search"},
                  {"_5": ("dynamic", "6"), "_4": ("lld", None), "_9": ("kept", None),
                   "_12": ("!strong", None), "_15": ("removed", None)})
    result = tree(m, 17, {18: "true", 21: "false"}, {"_23": ("found", "1")})
    retain = tree(b["retained_direct"], 10, {15: "true", 3: "false"},
                  {"_17": ("used", None), "_19": ("prior", None)})
    version = tree(b["build_requirements::{closure#1}"], 10, {13: "false", 14: "true"},
                   {"_18": ("lld", None), "_19": ("indirect", None), "_20": ("copied", None)})
    consts = (ROOT / "crates/bald-elf-types/src/lib.rs").read_text()

    def value(name):
        return int(re.search(rf"pub const {name}: u8 = (\w+);", consts)[1], 0)

    g = b["import_type"]
    op = re.search(r"= (Eq|Ne)\(move _3, const bald_elf_types::(\w+)\)", g[0][1])
    relation = {"Eq": "==", "Ne": "!="}[op[1]]
    replacement = value(re.search(r"bald_elf_types::(\w+)", g[1][0])[1])
    kind = tree(g, 0, {1: str(replacement), 2: "k"},
                {"_2": (f"k {relation} {value(op[2])}", None)})
    typed = b["selected_metadata::{closure#4}::{closure#0}::{closure#0}"][0][1]
    cond = re.search(r"(Eq|Ne)\(move _3, const bald_elf_types::(\w+)\)", typed)
    comparison = {"Eq": "==", "Ne": "!="}[cond[1]]
    name = tree(b["selected_metadata::{closure#4}::{closure#0}"], 1,
                {2: "same", 3: "false"}, {"_5": ("!needed", None)})
    filt = b["selected_metadata::{closure#3}"][0][-2]
    check(filt in ("_0 = Not(move _3)", "_0 = copy _3"), filt)
    return f"""-- Generated by dyn_select.py from the conditional edges of Bald MIR.
import DynLayout

namespace Relr.Dynamic.Select.Mir

inductive Route where
  | original | drop | search
  deriving DecidableEq, Repr

def retain (used prior : Bool) := {retain}
def route (dynamic lld strong kept removed : Bool) : Route :=
  {branch}
def hit (found : Bool) := {result}
def version (lld indirect copied : Bool) := {version}
def importType (k : Nat) := {kind}
def refs (lld : Bool) := {'!lld' if 'Not' in filt else 'lld'}
def accept (needed same : Bool) (ty : Nat) :=
  {name} && ty {comparison} {value(cond[2])}

end Relr.Dynamic.Select.Mir
"""


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--generate", action="store_true")
    args = p.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        for c in CRATES:
            subprocess.run(["cargo", "rustc", "--locked", "--lib", "-p", "bald-"+c, "--",
                            "--emit=mir="+str(root/(c+".mir"))], cwd=ROOT, check=True)
        if not args.generate:
            subprocess.run(["lean", "-DwarningAsError=true", "--run",
                            DEST.with_name("DynRustReplay.lean"), root], cwd=ROOT, check=True)
        bodies = read(root)
    check(fingerprints(bodies) == PINS, "selection MIR changed, review normal paths and operands")
    output = generate(bodies)
    if args.generate:
        DEST.write_text(output)
        return
    check(DEST.read_text() == output, "stale selection projection")
    count = 0
    for f, blocks, var in [("selected_metadata", [1, 4, 6, 9, 12], -1),
                           ("retained_direct", [10, 14], -1),
                           ("build_requirements::{closure#1}", [10, 11, 12], -1),
                           ("import_type", [0], -1),
                           ("selected_metadata::{closure#4}::{closure#0}", [1], -1)]:
        for i in blocks:
            changed = deepcopy(bodies)
            edge = changed[f][i][var]
            repl = re.sub(r"(0: bb)(\d+)(, otherwise: bb)(\d+)", r"\g<1>\4\3\2", edge)
            changed[f][i][var] = repl
            check(generate(changed) != output, f"undetected swapped edge {f} bb{i}")
            count += 1
    print(f"Selected metadata from {len(bodies)} MIR bodies, {count} changed branches distinguished")


if __name__ == "__main__":
    main()
