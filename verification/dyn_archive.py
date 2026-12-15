"""Translate archive symbol flags and the scan-order rules from dev MIR."""
import argparse
from copy import deepcopy
import hashlib
from pathlib import Path
import re
import subprocess
import tempfile

from relr_encode_mir import ROOT, check, functions

DEST = Path(__file__).with_name("DynArchiveMir.lean")
CRATES = {"group-growing": ("note_definition", "note_reference", "allows", "note"),
          "scan-order": ("next_visit", "next_sweep", "key", "upgrades_commons", "blocks"),
          "lazy-table": ("pick_among", "pick_strong"), "extract-drain": ("serial_step",)}
PINS = {'allows': 'e3d9847fe24140e1b454fdb4',
 'blocks': '79188c3d4397c855c37fce1e',
 'constants': 'f56d169355e8bc013e2c8449',
 'key': 'fea7f94509b33410f456724d',
 'next_sweep': 'a2191830d90a8126d8c48774',
 'next_visit': 'c8cd76902eb14a008374095a',
 'note': '130bcffdece21106ec948844',
 'note_definition': '3899c60fe47f78a0558ea5e5',
 'note_reference': 'a6f37ba4b6084708e622fe78',
 'note_reference::promoted[0]: &Reference =': '4cec9200ed3a7e926da61a91',
 'note_reference::promoted[1]: &Reference =': '8727fe6b098d1cbdb52f7e39',
 'note_reference::promoted[2]: &Reference =': '9bdb99572a95c67fb2c8d9e2',
 'note_reference::promoted[3]: &Reference =': '9bdb99572a95c67fb2c8d9e2',
 'pick_among': 'e0c01cdc6b7e8341d999c5ef',
 'pick_strong': 'deb3784722c96f8da0e2b1a1',
 'serial_step': '6ecd6dd96f37f31c618ce911',
 'upgrades_commons': '75fef2d4c21797c58af5c2e1'}


def read(directory):
    graphs = {}
    for crate, names in CRATES.items():
        s = (directory / f"arch-{crate}.mir").read_text()
        if crate == "group-growing":
            graphs["constants"] = dict(re.findall(r"^const (\w+): u8 = const (\d+)_u8;", s, re.M))
        for header, graph in functions(s).items():
            name = re.sub(r"^(?:fn|const) (<impl at .+?>::)?", "", header.split("(")[0])
            if name in names or name.startswith("note_reference::promoted"):
                check(name not in graphs, name)
                graphs[name] = graph
    return graphs


def pins(gs):
    return {k: hashlib.sha256(repr(v).encode()).hexdigest()[:24] for k, v in gs.items()}


def symbolic(gs, func):
    """Translate every normal path, sharing each post-branch local by substitution."""
    g = gs[func]

    def walk(pc, env, seen):
        check(pc not in seen, (func, pc))
        state = env.copy()

        def atom(x):
            if x.startswith("const "):
                x = x[6:]
                if x in ("true", "false"):
                    return x
                if x == "0_u8":
                    return "0"
                if x.startswith("note_reference::promoted"):
                    value = gs[x + ": &Reference ="][0][0]
                    return {"_1 = Reference::Strong": ".strong", "_1 = Reference::Common": ".common",
                            "_1 = Reference::Weak": ".weak"}[value]
                return gs["constants"][x]
            return state[re.sub(r"^(?:copy |move |&)", "", x)]

        def nxt(i):
            return walk(int(i), state, seen | {pc})

        for instr in g[pc]:
            if instr == "return":
                return f"({state['(*_1)']}, {state['_0']})"
            if m := re.fullmatch(r"goto -> bb(\d+)", instr):
                return nxt(m[1])
            if m := re.fullmatch(r"switchInt\((.+)\) -> \[0: bb(\d+), otherwise: bb(\d+)\]", instr):
                return f"(if {atom(m[1])} then {nxt(m[3])} else {nxt(m[2])})"
            lhs, rhs = instr.split(" = ")
            if m := re.fullmatch(r"(Eq|Ne|BitOr|BitAnd)\((.+), (.+)\)", rhs):
                op = {"Eq": "==", "Ne": "!=", "BitOr": "|||", "BitAnd": "&&&"}[m[1]]
                state[lhs] = f"({atom(m[2])} {op} {atom(m[3])})"
            elif m := re.fullmatch(r"Not\((.+)\)", rhs):
                state[lhs] = "(255 ^^^ " + atom(m[1]) + ")"
            elif m := re.fullmatch(r"<Reference as PartialEq>::(eq|ne)\((.+), (.+)\) -> "
                                   r"\[return: bb(\d+), unwind continue\]", rhs):
                op = "==" if m[1] == "eq" else "!="
                state[lhs] = f"({atom(m[2])} {op} {atom(m[3])})"
                return nxt(m[4])
            else:
                state[lhs] = atom(rhs)
        raise ValueError(f"missing terminator at {func} bb{pc}")

    return walk(0, {"(*_1)": "f", "_2": "k", "_0": "false"}, set())


def branch(g, i, predicates, leaves):
    if i in leaves:
        return leaves[i]
    end = g[i][-1]
    if m := re.fullmatch(r"switchInt\((?:move|copy) (_\d+)\) -> \[0: bb(\d+), otherwise: bb(\d+)\]", end):
        yes = branch(g, int(m[3]), predicates, leaves)
        no = branch(g, int(m[2]), predicates, leaves)
        return f"(if {predicates[m[1]]} then {yes} else {no})"
    if m := re.fullmatch(r"switchInt\(move (_\d+)\) -> \[1: bb(\d+), 0: bb(\d+), otherwise: bb66\]", end):
        yes = branch(g, int(m[2]), predicates, leaves)
        no = branch(g, int(m[3]), predicates, leaves)
        return f"(if {predicates[m[1]]} then {yes} else {no})"
    return branch(g, int(re.search(r"(?:return: |goto -> |success: )bb(\d+)", end)[1]), predicates, leaves)


def project(gs):
    g = gs["key"]
    classes = {i: re.fullmatch(r"_14 = const (\d+)_u8", g[i][0])[1] for i in [9, 10, 12, 13]}
    classes[1] = re.search(r"const (\d+)_u8", g[1][0])[1]
    key = branch(g, 0, {"_4": "lld", "_15": "rank == src", "_16": "i ≥ referrer",
                        "_17": "start == archive", "_24": "rank > src"}, classes)
    allows = branch(gs["allows"], 15, {"_32": "pass == 0"}, {16: "true", 17: "changed"})
    v, s = gs["next_visit"], gs["next_sweep"]
    jumps = dict(re.findall(r"(\d+): bb(\d+)", v[3][-1]))
    lt = {"Lt": "<", "Le": "≤", "Gt": ">", "Ge": "≥"}
    cond = lt[re.fullmatch(r"_20 = (\w+)\(copy _5, move _21\)", v[6][2])[1]]
    edge = lt[re.fullmatch(r"_13 = (\w+)\(copy _2, copy _4\)", s[3][0])[1]]
    arms = {"5": "prev", "6": f"⟨rank,prev.pass + (if start {cond} prev.start then 1 else 0),start⟩",
            "7": "⟨rank,0,start⟩"}
    sweep = branch(s, 2, {"_9": "v == prev"}, {3: f"(n + (if i {edge} prior then 1 else 0))", 6: "0"})
    serial = gs["serial_step"]
    check(serial[41][0] == "(*_8)[_55] = const true", "selection store changed")
    commit = branch(serial, 7, {"_29": "upgrade", "_30": "upgrades", "_32": "prior",
                              "_40": "!common", "_51": "settled", "_54": "member",
                              "_57": "live", "_56": "!lld", "_61": "admits"},
                    {12:"false", 18:"false", 22:"false", 29:"false", 32:"false", 39:"false", 41:"true"})
    return f"""-- Generated by dyn_archive.py from the normal Rust MIR paths.
import Std

namespace Relr.Dynamic.Archive.Mir

inductive Ref where
  | strong | common | weak
  deriving DecidableEq, Repr

def note (f : Nat) (k : Ref) : Nat × Bool :=
  {symbolic(gs, 'note_reference')}

def define (f : Nat) (k : Bool) : Nat × Bool :=
  {symbolic(gs, 'note_definition')}

def commit (upgrade upgrades prior common settled member live lld admits : Bool) : Bool :=
  {commit}

def allows (pass : Nat) (changed : Bool) := {allows}

def classOf (lld : Bool) (rank src i referrer start archive : Nat) :=
  {key}

structure Visit where
  rank : Nat
  pass : Nat
  start : Nat
  deriving DecidableEq, Repr

def visit (rank start : Nat) (prev : Visit) : Visit :=
  if rank < prev.rank then {arms[jumps['255']]}
  else if rank == prev.rank then {arms[jumps['0']]}
  else {arms[jumps['1']]}

def sweep (rank start i prior : Nat) (prev : Visit) (n : Nat) :=
  let v := visit rank start prev
  (v, {sweep})

end Relr.Dynamic.Archive.Mir
"""


def check_mir(generate=False):
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        for c in CRATES:
            subprocess.run(["cargo", "rustc", "--locked", "--lib", "-p", "bald-resolve-"+c, "--",
                            "--emit=mir="+str(root/f"arch-{c}.mir")], cwd=ROOT, check=True)
        gs = read(root)
    check(pins(gs) == PINS, "changed archive MIR")
    output = project(gs)
    if generate:
        DEST.write_text(output)
        return
    check(DEST.read_text() == output, "stale archive translation")
    edits = 0
    for fn in ("note_reference", "note_definition", "allows", "key", "next_sweep", "serial_step"):
        for pc, block in gs[fn].items():
            if fn == "allows" and pc != 15:
                continue
            if fn == "serial_step" and pc not in [7, 10, 17, 21, 28, 35, 36, 38]:
                continue
            replaced = re.sub(r"0: bb(\d+), otherwise: bb(\d+)", r"0: bb\2, otherwise: bb\1", block[-1])
            if replaced != block[-1]:
                changed = deepcopy(gs)
                changed[fn][pc][-1] = replaced
                check(project(changed) != output, (fn, pc))
                edits += 1
    print(f"Archive extraction checked {len(gs)-1} MIR graphs and distinguished {edits} branch changes")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    choice = parser.add_mutually_exclusive_group(required=True)
    choice.add_argument("--check", action="store_true")
    choice.add_argument("--generate", action="store_true")
    choice.add_argument("--linker", type=Path)
    args = parser.parse_args()
    if args.linker:
        from dyn_archive_native import run
        run(args.linker.resolve())
    else:
        check_mir(args.generate)


if __name__ == "__main__":
    main()
