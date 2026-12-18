"""Extract normal control from rustc MIR for the ELF64 writer.

Callees at the data boundary (indexed lookups, iterators, Result::branch)
have named specifications below. Traverse every reachable successor, evaluating
known enum discriminants, copied booleans and x86-64 constants on the way.
Changes anywhere in these MIR bodies require re-review, including arithmetic
and the unwind edges excluded by the non-panicking execution hypothesis.
"""
import argparse
import copy
import hashlib
from pathlib import Path
import re
import subprocess
import tempfile

from proof_mir import declarations, graphs
from proof_mir import emit_mir
from proof_mir import ROOT, check

DEST = Path(__file__).with_name("DynFlowMir.lean")
PINS = {
    "add": "d563cf18e96f08cc5083dfce",
    "add::{closure#0}": "6da9b9ae6392572054b599cb",
    "add::{closure#1}": "a961f6b7dee298f929bfaf65",
    "thread_offset_mut": "1cbb8afd5108b0e013cb53ef",
    "got_target_value": "fa8e401a6c755865a9502ed3",
    "write_imports_and_ifuncs::{closure#1}": "72c4a7857c46ab59d74f58ac",
    "unaligned_type": "b5c48b7d277ab278a758c6d4",
    "write_plt": "004ae199c0e5639e7bfcd731",
    "write_plt::{closure#0}": "0cfdf6d3f2075bffed58926a",
    "checked": "932319942a7ce399e9f7d477",
    "checked::{closure#0}": "bbe0544374ba6c3a8b855551",
    "checked::{closure#0}::{closure#0}": "9e4c1a29027af459be194668",
    "own_module_dynamic": "cfc744a9f94f22281e504f3c",
    "got_target_dynsym": "b6facc82b89109f9284383f7",
    "thread_offset_span": "b6da504ac95471b90cc6fd71",
    "thread_offset_span::{closure#0}": "1bb5b2442822f4fbd531484a",
    "only_indexed_addresses": "5a42acd0c106ad2e3248fdd1",
    "tpoff_entry": "e10ed144f4448f37b269b5cd",
    "dtpoff_entry": "c8b20c653a42835be69b504e",
    "entry_target": "647ea700b40f00a23baab49f",
    "write_imports_and_ifuncs::{closure#3}": "558def7a3a749fa3a2e0364f",
    "write_imports_and_ifuncs::{closure#4}": "f6a4705cdd45d480fc855aad",
    "write_ifunc_records::{closure#0}": "456d9490b5b6782ab0aee3f8",
}


WRITER_PINS = {
    "plt::write_x86_64": "78e26c28013b8defa8222934",
    "write_x86_64_ibt": "91fc9cdf43bf53feb462b8df",
    "push": "88a5bdf5ebf46b9d9c1cbe4d",
    "table::write": "b0ff8d1f72c46bf790830678",
    "put": "70aadb583383dc407bf68ea8",
    "write_impl": "ba8e06480c70a860417a02eb",
    "symbolic_tpoff": "3c4bd58d2022d62864710ced",
    "write_iplt": "ce885fb776c5ef0ae3aeee37",
    "write_dynamic_impl": "820799c2c8aea193adc24e78",
    "write_imports_and_ifuncs": "6076616913d402ce2a4d7906",
    "write_imports_and_ifuncs::{closure#2}": "d420b4e483458e22319152b3",
    "write_ifunc_records": "34921b4f905b689e16757be8",
    "jump_slot": "0cc15742f55e259d5a9544ff",
}


def load_writer(tmp):
    result = {}
    for crate in ("dyn-tables", "dyn-records", "dyn-relocs", "plt"):
        path = tmp / (crate + ".mir")
        emit_mir("bald-output-" + crate, path)
        for name, graph in graphs(path.read_text()).items():
            if name.startswith("context::<impl ") and name.endswith("::put"):
                name = "put"
            if name.endswith("::jump_slot"):
                name = "jump_slot"
            if name in WRITER_PINS:
                check(name not in result, name)
                result[name] = graph
    return result


def guard_writer(gs):
    for name, pin in WRITER_PINS.items():
        actual = hashlib.sha256(repr(gs[name]).encode()).hexdigest()[:24]
        check(pin == actual, f"MIR changed in {name}: {actual}")


TYPES = (ROOT / "crates/bald-elf-types/src/lib.rs").read_text()
ARCH = (ROOT / "crates/bald-elf-arch-dynamic/src/lib.rs").read_text()
ABI = (ROOT / "crates/bald-elf-abi/src/lib.rs").read_text()


def constant(name):
    return re.search(rf"pub const {name}: (?:i64|u32) = (\d+);", TYPES)[1]


def code(function):
    check("Arch::X86_64 => &X86_64," in ARCH, "x86-64 dispatch")
    field = re.search(rf"pub fn {function}\(arch: Arch\) -> u32 \{{\s*dynamic\(arch\)\.(\w+)\s*\}}", ARCH)[1]
    table = re.search(r"const X86_64: Dynamic = Dynamic \{([^}]+)", ARCH)[1]
    return constant(re.search(rf"\b{field}: (\w+),", table)[1])


def definition(graph, local, block=None):
    start = f"_{local} = "
    values = [s[len(start):].split(" -> ")[0] for i, bb in graph.items()
              if block in (None, i) for s in bb if s.startswith(start)]
    check(len(values) == 1, (local, values))
    return values[0]


def pod(graph, local, name, values):
    fields = re.fullmatch(rf"{name} \{{ (.*) \}}", definition(graph, local))[1]
    check(re.search(rf"#\[repr\(C(?:, packed)?\)\]\npub struct {name} \{{", ABI), name)
    order = declarations("elf-abi", name)
    check(len(order) == len(fields.split(", ")) and all(t in ("i64", "u64") for _, t in order), name)
    fields = dict(s.split(": ") for s in fields.split(", "))
    return [values(fields[key]) for key, _ in order]


class Slice:
    """Read a single reaching definition per local on a selected path."""
    def __init__(self, graph, inputs, branches=None):
        self.graph = graph
        self.inputs = inputs
        self.branches = branches or {}

    def local(self, i):
        if i in self.inputs:
            return self.inputs[i]
        return self.expr(definition(self.graph, i, self.branches.get(i)))

    def expr(self, text):
        if m := re.fullmatch(r"const (\d+)_[iu]\d+", text):
            return m[1]
        if m := re.fullmatch(r"(?:copy|move) _(\d+)(?: as [iu]64 \(IntToInt\))?", text):
            return self.local(int(m[1]))
        if m := re.fullmatch(r"(?:copy|move) \(_(\d+)\.([01]): [iu]64\)", text):
            i, j = map(int, m.groups())
            rhs = definition(self.graph, i, self.branches.get(i))
            if rhs.startswith("("):
                return self.expr(rhs[1:-1].split(", ")[j])
            check(j == 0 and "WithOverflow" in rhs, text)
            return self.expr(rhs)
        if m := re.fullmatch(r"(?:DynamicSymbolId::get|<u64 as From<u32>>::from)\((.*)\)", text):
            return self.expr(m[1])
        if m := re.fullmatch(r"(r_\w+)\(.*\)", text):
            return code(m[1])
        if text.startswith("Arch::word_size("):
            return re.search(r"if self.is_32bit\(\) \{ 4 \} else \{ (\d+) \}", TYPES)[1]
        if m := re.fullmatch(r"(BitOr|Shl|MulWithOverflow|AddWithOverflow)\((.*), (.*)\)", text):
            op = {"Shl": "<<<", "BitOr": "|||", "MulWithOverflow": "*", "AddWithOverflow": "+"}[m[1]]
            return f"({self.expr(m[2])} {op} {self.expr(m[3])})"
        if m := re.fullmatch(r".*::wrapping_(add|mul|sub)\((.*), (.*)\)", text):
            op = {"add": "+", "mul": "*", "sub": "+ 2^64 -"}[m[1]]
            return f"(({self.expr(m[2])} {op} {self.expr(m[3])}) % 2^64)"
        raise ValueError(text)

    def row(self, i):
        return "[" + ", ".join(pod(self.graph, i, "Rela", self.expr)) + "]"


def load(tmp):
    gs = load_writer(tmp)
    for crate in ("got-types", "reloc", "dyn-relocs", "dyn-records"):
        path = tmp / (crate + ".mir")
        if crate in ("got-types", "reloc"):
            emit_mir("bald-" + crate, path)
        for m in re.finditer(r"^fn ([^\n(]+)\(.*?^}", path.read_text(), re.M | re.S):
            name = re.sub(r"^.*?>::", "", m[1])
            if name.startswith("add") and (crate != "got-types" or
                                           "crates/bald-got-types/src/lib.rs" not in m[1]):
                continue
            if name in PINS and not (name.startswith("checked") and not m[1].startswith("tls::")):
                check(name not in gs, name)
                gs[name] = next(iter(graphs(m[0]).values()))
    return gs


def guard(gs):
    guard_writer(gs)
    for name, pin in PINS.items():
        actual = hashlib.sha256(repr(gs[name]).encode()).hexdigest()[:24]
        check(pin == actual, f"MIR changed in {name}: {actual}")


def walk(g, start, cuts, tests, actions=None):
    """Compose branch decisions to the next cut, including every nested fork."""
    actions = actions or {}

    def visit(pc, env, path):
        if pc in cuts:
            return cuts[pc]
        check(pc not in path, ("uncut cycle", pc))
        bb = g[pc]
        env = env.copy()
        for s in bb[:-1]:
            if m := re.fullmatch(r"(_\d+) = (?:const (true|false)|copy (_\d+))", s):
                if m[2]:
                    env[m[1]] = int(m[2] == "true")
                elif m[3] in env:
                    env[m[1]] = env[m[3]]
        last = bb[-1]

        def follow(n):
            return visit(int(n), env, path + [pc])

        if last.startswith("switchInt("):
            edges = dict(re.findall(r"(\d+|otherwise): bb(\d+)", last))

            def branch(v):
                return follow(edges.get(str(v), edges["otherwise"]))

            key = re.search(r"switchInt\((?:copy |move )?([^)]*)\)", last)[1]
            test = tests.get(pc, env.get(key))
            check(test is not None, ("untranslated test", pc, last))
            if isinstance(test, int):
                result = branch(test)
            else:
                test, positive, negative = test if isinstance(test, tuple) else (test, 1, 0)
                yes, no = branch(positive), branch(negative)
                result = yes if yes == no else f"(if {test} then {yes} else {no})"
        else:
            edge = re.search(r"(?:return: |success: |goto -> )bb(\d+)", last)
            check(edge, ("untranslated terminator", pc, last))
            result = follow(edge[1])
        if pc in actions:
            value = actions[pc]
            if callable(value):
                value = value(path)
            result = value + " (" + result + ")"
        return result

    return visit(start, {}, [])


HEADER = """-- Generated by verification/dyn_flow.py from production dev MIR.
import DynEmitMir

namespace Relr.Dynamic.Flow
open Emit

inductive Kind where
  | addr | addrAt | tp | tpAt | gd | ld | desc | dtp | dtpAt
  deriving DecidableEq

structure Entry where
  kind : Kind
  slot : Nat
  globalTarget : Bool
  flags : Nat
  sym : Nat
  value : Nat
  addend : Nat
  addends : Bool
  found : Bool

structure Cfg where
  got : Nat
  base : Nat
  plt : Bool
  loader : Bool
  shared : Bool
  lld : Bool
  lazyDesc : Bool

inductive Path where
  | skip | ordinary | fast | sizeError | offsetError | boundsError
  deriving DecidableEq

structure Trace where
  rows : List Request
  failed : Bool

def done : Trace := ⟨[], false⟩
def missing : Trace := ⟨[], true⟩
def put (x : Request) (t : Trace) : Trace := ⟨x :: t.rows, t.failed⟩

structure Offer where
  entry : Entry
  addressIndex : Bool
  inBounds : Bool
  occupied : Bool
  vacant : Bool

inductive Insert where
  | dense | sparse | duplicate
  deriving DecidableEq

structure Primary where
  address : Nat
  sym : Nat
  duplicate : Bool

structure Alias (ps : List Primary) where
  index : Fin ps.length
  sym : Nat
  copyRecord : Bool

inductive Call where
  | imports | tls | fail
  deriving DecidableEq

inductive ImportAction where
  | emit | skip | error
  deriving DecidableEq

namespace CfgMir
"""

KINDS = {0: "addr", 1: "addrAt", 2: "tp", 3: "tpAt", 5: "gd", 6: "ld",
         7: "desc", 8: "dtp", 9: "dtpAt"}


def entry_target(g, tag):
    """Follow the requested offset kind and the actual GOT entry together."""
    # The two TLS writers request thread and module offsets, respectively.
    requested = 2 if tag < 5 else 1
    tests = {pc: requested for pc in (0, 1, 6)}
    tests.update({pc: tag for pc in (2, 3, 4, 5, 7, 8, 9)})
    tests[18] = "!e.addends"
    return walk(g, 0, {11: "false", 16: "true", 20: "false", 21: "e.found"}, tests)


def translate(gs):
    parts = [HEADER]

    def emit(head, expr):
        parts.append(f"def {head} :=\n  {expr}\n")

    flag = (ROOT / "crates/bald-reloc-scan/src/lib.rs").read_text()
    check(re.search(r"GF_INTERPOSABLE: u8 = (?:1|1 << 0);", flag), "interposable mask")
    emit("symbol (e : Entry) : Bool", walk(gs["got_target_dynsym"], 0,
         {1: "false", 4: "((e.flags &&& 1) != 0)"}, {0: "!e.globalTarget"}))
    emit("own (c : Cfg) : Bool", walk(gs["own_module_dynamic"], 0,
         {1: "true", 9: "false", 13: "true"},
         {0: "c.shared", 2: "c.lld", 4: 0, 6: 0, 8: 0, 11: 0}))
    emit("bound (e : Entry) : Bool", walk(gs["checked::{closure#0}"], 0,
         {1: "false", 6: "true"}, {0: "!e.globalTarget", 5: "(e.flags &&& 1) != 0"}))
    span = gs["thread_offset_span::{closure#0}"]
    emit("spanSlot (e : Entry) (first i : Nat) : Bool",
         walk(span, 0, {7: "false", 9: "(e.slot == (first + i*8) % 2^64)"},
              {0: ("e.kind == .tp", 2, 0), 3: "bound e"}))
    emit("span (word : Nat) (xs : List Entry) : Bool",
         walk(gs["checked"], 0, {1: "false", 7: "false", 8: "true"},
              {0: "word != 8", 4: "xs.isEmpty || !(xs.enum.all fun p => spanSlot p.2 (xs.headD p.2).slot p.1)"}))
    parts.append("def indexed (fixed present empty : Bool) (mode : Nat) : Bool :=\n  match mode with")
    for mode in range(3):
        expr = walk(gs["only_indexed_addresses"], 0, {7: "empty", 8: "false"},
                    {0: "fixed", 2: "present", 4: mode})
        parts.append(f"  | {mode if mode < 2 else '_'} => {expr}")
    parts.append("")
    emit("value (globalTarget : Bool) (globalValue localValue : Nat) : Nat",
         walk(gs["got_target_value"], 0, {4: "globalValue", 8: "localValue"}, {0: "!globalTarget"}))
    add = gs["add"]
    # The two indexed storage options use separate dense namespaces.
    thread = walk(gs["thread_offset_mut"], 0, {2: "false", 5: "o.inBounds"},
                  {0: ("mode == 2", 2, 0)})
    parts.append("def insert (mode : Nat) (o : Offer) : Insert :=\n  match o.entry.kind with")
    for tag, kind in KINDS.items():
        indexed = walk(add, 0, {3: "false", 6: "o.addressIndex", 7: thread},
                       {0: tag, 2: "!o.entry.globalTarget"})
        route = walk(add, 8, {11: ".duplicate", 12: ".dense", 15: ".sparse", 23: ".duplicate"},
                     {8: indexed, 10: "o.occupied", 14: "o.vacant"})
        # Consume all three return paths of the insertion decision.
        for block, outcome in ((11, "skip"), (12, "append"), (15, "append"), (23, "skip")):
            check(walk(add, block, {25: "append", 35: "skip"}, {16: tag}) == outcome,
                  ("GOT insertion", tag, block))
        parts.append(f"  | .{kind} => {route}")
    parts.append("")
    g = gs["write_impl"]
    threshold = re.fullmatch(r"_9 = Ge\(move _10, const (\d+)_usize\)", g[7][0])[1]
    sym = gs["symbolic_tpoff"]
    width = re.search(r"checked_mul\(.*?const (\d+)_usize", repr(sym))[1]

    def caller(error, success):
        return walk(g, 10, {16: ".ordinary", 14: error, 15: ".fast"},
                    {11: int(bool(error)), 13: int(success)})

    bounds = walk(sym, 0, {3: caller(None, False), 11: caller(".sizeError", False),
                          16: caller(".offsetError", False), 21: caller(".boundsError", False),
                          25: caller(None, True)},
                  {1: "span word xs", 8: f"xs.length*{width} ≥ 2^64",
                   14: f"p + xs.length*{width} ≥ 2^64", 19: f"p + xs.length*{width} > cap"})
    top = walk(g, 0, {2: ".skip", 16: ".ordinary", 10: bounds},
               {1: "onlyAddr", 3: "c.plt", 5: 0, 7: f"xs.length ≥ {threshold}"})
    emit("route (c : Cfg) (onlyAddr : Bool) (word p cap : Nat) (xs : List Entry) : Path", top)

    parts.append("def slot (c : Cfg) (e : Entry) : Trace :=\n  match e.kind with")
    for tag, kind in KINDS.items():
        found = entry_target(gs["entry_target"], tag)
        add = "e.addend" if tag in (3, 9) else "0"
        requests = {58: f".tp c.got e.slot e.sym {add}", 72: f".tpLocal c.got e.slot e.value c.base {add}",
                    97: f".dtp c.got e.slot e.sym {add}", 119: ".moduleId c.got e.slot e.sym",
                    131: ".moduleOff c.got e.slot e.sym", 156: ".own c.got e.slot", 168: ".ld c.got e.slot",
                    198: lambda path: "put (.desc c.got e.slot e.sym)" if 124 in path
                         else "put (.descLocal c.got e.slot e.value c.base)"}
        actions = {}
        for pc, bb in g.items():
            if "::put(" in bb[-1]:
                arg = int(re.search(r", move _(\d+)\) ->", bb[-1])[1])
                actions[pc] = requests[arg] if callable(requests[arg]) else f"put ({requests[arg]})"
        check(len(actions) == len(requests), "TLS put call sites")
        tests = {b: tag for b in (22, 27, 33, 41, 113, 127)}
        tests.update({b: "symbol e" for b in (49, 73, 82, 120)})
        tests.update({20: "c.plt", 112: "c.plt", 30: "c.loader", 98: "c.loader", 56: "c.shared",
                      38: f"!{found}", 70: f"!{found}", 100: "own c", 106: "own c", 118: "c.lazyDesc"})
        # ELF64 put copies one record and returns Ok on every normal return.
        tests.update({b: 0 for b in (54, 66, 79, 87, 96, 103, 110, 136)})
        expr = walk(g, 20, {18: "done", 138: "missing"}, tests, actions)
        parts.append(f"  | .{kind} => {expr}")
    parts.append("")
    check(walk(g, 16, {20: "entry", 21: "end"}, {19: "next"}) ==
          "(if next then entry else end)", "TLS iterator")
    check(walk(sym, 26, {25: "next", 28: "end"}, {26: 1}, {35: "store"}) ==
          "store (next)", "fast TLS writer")
    check(walk(sym, 26, {25: "next", 28: "end"}, {26: 0}) == "end", "fast TLS cursor")

    # The range and cursor use separate arithmetic operations in put.
    put = gs["put"]
    lengths = [re.search(r"const (\d+)_usize", definition(put, i))[1] for i in (13, 16)]
    check(walk(put, 0, {8: "ok"}, {1: 0}, {4: "range", 6: "copy"}) ==
          "range (copy (ok))", "x86-64 destination")
    emit("nextOffset (p cap : Nat) : Option Nat",
         f"if 2^64 ≤ p+{lengths[0]} then none else if p+{lengths[0]} ≤ cap "
         f"then some (p+{lengths[1]}) else none")

    # Section dispatch around imports and TLS, including the separate PLT writer.
    dy = gs["write_dynamic_impl"]
    emit("dispatch (sec nobits inputOnly importError tlsError : Bool) : List Call",
         walk(dy, 0, {1: "[]", 16: "[]", 27: "[.fail]", 30: "[.fail]", 31: "[]"},
              {0: "sec", 15: "nobits", 22: "inputOnly", 25: "importError", 29: "tlsError"},
              {23: ".imports ::", 26: ".tls ::"}))
    emit("pltStart (sec nobits : Bool) (offset count : Nat) : Option Nat",
         walk(gs["write_plt"], 0, {3: "none", 8: "(some (offset + count*24))"},
              {1: "sec && !nobits"}))
    imports = gs["write_imports_and_ifuncs"]
    emit("importAction (present addends auth : Bool) : ImportAction",
         walk(imports, 5, {10: ".emit", 2: ".skip", 19: ".error"},
              {8: "present", 14: "addends", 18: "auth"}))
    emit("importAt (atSlot found globalTarget member : Bool) : Bool",
         walk(imports, 34, {32: "false", 44: "true"},
              {34: "atSlot", 40: "found", 41: "!globalTarget", 43: "member"}))
    closure = gs["write_imports_and_ifuncs::{closure#1}"]
    emit("glob (got slot sym add : Nat) : List Nat",
         Slice(closure, {7: "got", 3: "slot", 13: "sym", 4: "add"}).row(5))
    emit("dynamicIndex (id : Nat) (bias symbol : Option Nat) : Option Nat",
         walk(dy, 69, {75: "bias", 76: "none", 78: "(some 0)", 84: "symbol", 85: "none"},
              {71: "id == 2^32-2", 74: "bias.isNone", 77: "id == 2^32-1", 83: "symbol.isNone"}))
    emit("symbolic (site sym kind add : Nat) : List Nat",
         Slice(dy, {105: "site", 109: "sym", 129: "kind", 108: "add"}).row(132))
    # The successful COPY trace starts after rejecting discarded storage.
    check(imports[55][1] == "_89 = copy ((*_87).4: u64)" and imports[55][2] == "_88 = Eq(move _89, const 0_u64)"
          and "::Err(" in imports[64][0], "COPY address guard")
    check(walk(imports, 55, {64: "error", 65: "emit"}, {55: "zero"}) ==
          "(if zero then error else emit)", "discarded COPY storage")
    for n, pc, end, call, ok in [(3, 65, 53, 68, 70), (4, 77, 75, 83, 85)]:
        pred = gs[f"write_imports_and_ifuncs::{{closure#{n}}}"][0]
        check(walk(imports, pc, {end: "next"}, {ok: 0}, {call: "put"}) == "put (next)",
              "COPY selection")
        check("::put(" in imports[call][-1], "COPY put")
        if n == 3:
            check(".1: bool" in pred[1] and pred[2] == "_0 = Not(move _3)", "primary filter")
            emit("primary (p : Primary) : List Request",
                 "if !p.duplicate then [.copy p.address p.sym] else []")
        else:
            check(".5: bool" in pred[1] and "[_126].4: u64" in imports[80][1], "alias filter")
            emit("aliasRow (ps : List Primary) (a : Alias ps) : List Request",
                 "if a.copyRecord then [.copy (ps.get a.index).address a.sym] else []")
    emit("iplt (sec empty sections inDyn standalone nobits : Bool) : Bool",
         walk(gs["write_iplt"], 0, {1: "false", 4: "false", 6: "false", 10: "false", 14: "false", 15: "true"},
              {0: "sec", 3: "empty", 5: "sections", 7: "inDyn", 9: "standalone", 13: "nobits"}))
    emit("dyn (empty sections inDyn : Bool) : Bool", walk(gs["write_ifunc_records"], 0,
         {4: "true", 22: "false"}, {1: "empty", 3: "sections && inDyn"}))
    emit("plt (ibt marked : Bool) (got i sym base : Nat) : Request",
         "if ibt then " + walk(gs["write_x86_64_ibt"], 68, {69: ".ibtMarked got i sym base", 71: ".ibt got i sym"},
                                {68: "marked"}) + "\n  else " +
         walk(gs["plt::write_x86_64"], 65, {66: ".jumpMarked got i sym base", 67: ".jump got i sym"}, {65: "marked"}))
    tagBlocks = [77, 81, 85, 90, 95, 100]
    exprs = []
    for a, b, field, tags in zip(tagBlocks, tagBlocks[1:], ["init", "fini", "pre", "ctors", "dtors"],
                                  [[12], [13], [32, 33], [25, 27], [26, 28]]):
        exprs.append(walk(gs["table::write"], a, {b: "[]"}, {a: f"h.{field}.isSome"},
                          {pc: f"{tag} ::" for pc, tag in zip(range(a+3 if len(tags)==1 else a+2,b,2), tags)}))
    emit("hooks (h : Hooks) : List Nat", " ++\n  ".join(exprs))
    parts.append("end CfgMir\nend Relr.Dynamic.Flow\n")
    return "\n".join(parts)


def build(tmp):
    from link_probe import build_probe
    binary = tmp / "dyn_flow_probe"
    build_probe(DEST.with_name("dyn_flow_probe.rs"), binary, {
        "bald_output_dyn_records", "bald_output_dyn_relocs", "bald_par", "bald_input_types", "bald_input_name", "bald_resolve_types",
        "bald_got_types", "bald_layout_types", "bald_elf_types", "bald_tlsdesc_types",
        "bald_layout_merge_types", "bald_address_domains", "bald_output_section_bits",
    })
    return subprocess.check_output([binary], text=True)


def mutations(tmp, gs, original):
    # Bypass hash pinning and project the altered graph, then ask Lean for a
    # concrete witness distinguishing each mutation from the original.
    controls = [
        ("put", 7, "24_usize", "16_usize", "nextOffset", "0 24"),
        ("thread_offset_mut", 0, "0: bb2", "0: bb3", "insert", "0 offer"),
        ("got_target_value", 0, "0: bb3", "0: bb2", "value", "true 10 20"),
        ("write_impl", 7, "64_usize", "65_usize", "route", "cfg false 8 0 1535 slots"),
        ("write_impl", 87, "0: bb88", "0: bb18", "slot", "cfg gdEntry).rows.length"),
        ("write_impl", 118, "bb18", "bb119", "slot", "cfg descEntry).rows.length"),
        ("write_impl", 38, "1: bb40", "1: bb39", "slot", "cfg atEntry).failed"),
        ("entry_target", 3, "3: bb12", "3: bb14", "slot", "cfg atEntry).failed"),
        ("entry_target", 3, "2: bb14", "2: bb11", "slot", "cfg tpEntry).failed"),
        ("symbolic_tpoff", 19, "1: bb21", "1: bb20", "route", "cfg false 8 0 1535 slots"),
        ("own_module_dynamic", 2, "0: bb3", "0: bb9", "own", "cfg"),
        ("got_target_dynsym", 0, "0: bb2", "0: bb1", "symbol", "gdEntry"),
        ("write_iplt", 7, "bb10", "bb8", "iplt", "true false true true false false"),
        ("write_ifunc_records", 1, "bb22", "bb2", "dyn", "true true true"),
        ("write_imports_and_ifuncs", 14, "bb2", "bb15", "importAction", "false true false"),
        ("write_dynamic_impl", 22, "bb31", "bb23", "dispatch", "true false true false false"),
        ("write_dynamic_impl", 77, "bb78", "bb79", "dynamicIndex", "4294967295 none none"),
        ("write_plt", 1, "bb2", "bb3", "pltStart", "true false 8 4"),
        ("table::write", 77, "bb78", "bb81", "hooks", "⟨some 1,none,none,none,none⟩"),
    ]
    probe = ["""import DynFlowMir
open Relr.Dynamic.Emit Relr.Dynamic.Flow Relr.Dynamic.Flow.CfgMir
-- Dropping a check intentionally leaves the corresponding argument unused.
set_option linter.unusedVariables false
def cfg : Cfg := ⟨0,0,false,true,false,false,true⟩
def gdEntry : Entry := ⟨.gd,0,true,1,7,0,0,false,false⟩
def offer : Offer := ⟨{ gdEntry with kind := .tp },false,true,false,true⟩
def descEntry : Entry := { gdEntry with kind := .desc }
def atEntry : Entry := { gdEntry with kind := .tpAt }
def tpEntry : Entry := { gdEntry with kind := .tp }
def slots : List Entry :=
  (List.range 64).map fun i => { gdEntry with kind := .tp, slot := 8*i }
"""]
    for i, (fn, pc, before, after, name, args) in enumerate(controls):
        gs2 = copy.deepcopy(gs)
        old = gs2[fn][pc]
        gs2[fn][pc] = [s.replace(before, after) for s in old]
        check(old != gs2[fn][pc], ("unchanged mutation", fn, pc))
        modified = translate(gs2)
        definition = "def " + name + " "
        body = modified.split(definition)[1].split("\n\n")[0]
        check(definition + body not in original, ("unchanged projection", fn, pc))
        probe.append(f"def changed{i} " + body)
        arg = "(" if name == "slot" else ""
        probe.append(f"example : {arg}changed{i} {args} ≠ {arg}{name} {args} := by decide\n")
    source = tmp / "DynFlowMutation.lean"
    source.write_text("\n".join(probe))
    subprocess.run(["lean", "-DwarningAsError=true", source], check=True)
    return len(controls)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    action = parser.add_mutually_exclusive_group(required=True)
    action.add_argument("--check", action="store_true")
    action.add_argument("--generate", action="store_true")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as work:
        tmp = Path(work)
        gs = load(tmp)
        guard(gs)
        lean = translate(gs)
        if args.generate:
            DEST.write_text(lean)
            return
        check(DEST.read_text() == lean, "stale DynFlowMir.lean")
        count = mutations(tmp, gs, lean)
        replay = subprocess.check_output(["lean", "-DwarningAsError=true", "--run",
                                          DEST.with_name("DynFlowReplay.lean")], text=True)
        real = build(tmp)
        check(len(real.splitlines()) == 115, "writer probe coverage")
        for expected, actual in zip(replay.splitlines(), real.splitlines(), strict=True):
            check(expected == actual, ("writer replay mismatch", actual.split()[:2]))
        print(f"dynamic writer control: {len(PINS)+len(WRITER_PINS)} MIR bodies, "
              f"{count} distinguished mutations, 115 matching native executions")


if __name__ == "__main__":
    main()
