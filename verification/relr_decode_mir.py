#!/usr/bin/env python3
"""Translate the Rust ELF64 RELR reader to Lean with the workspace compiler.

This reader of rustc 1.100's textual MIR is deliberately narrow. Translate
the straight-line arithmetic and branches by symbolic evaluation. Recognise
the two loops at their back edges, including all the pushes and error exits.
Reject unsupported instructions rather than guessing their semantics.
"""

import argparse
from dataclasses import dataclass
from pathlib import Path
import re
import subprocess
import tempfile
from textwrap import indent

DEST = Path(__file__).with_name("RelrRustDecodeMir.lean")


def require(test, why):
    if not test:
        raise ValueError(why)


def projection(file, name, fields):
    # Named fields are indexed by *declaration* order in MIR, regardless
    # of rustc's physical layout. Require a plain definition in this subset.
    source = Path(f"crates/bald-elf-replace-{file}/src/lib.rs").read_text()
    structs = re.findall(rf"^(?:pub )?struct {name}(?:<'a>)? \{{\n(.*?)^\}}", source, re.M | re.S)
    require(len(structs) == 1, f"missing type {name}")
    found = []
    for line in structs[0].splitlines():
        if line.strip().startswith("//"):
            continue
        m = re.fullmatch(r"    (?:pub )?(\w+): .+,", line)
        require(m, f"unknown {name} field declaration: {line}")
        found.append(m[1])
        if len(found) == len(fields.split()):
            break
    require(found == fields.split(), f"reordered {name}")


def graph(mir, signature):
    pattern = r"^fn (?:<impl at [^\n]*?>::)?" + re.escape(signature) + r" \{\n(.*?)^\}"
    bodies = re.findall(pattern, mir, re.M | re.S)
    require(len(bodies) == 1, f"missing or ambiguous {signature}")
    body = bodies[0]
    # Locals and debug annotations precede the graph. Do not depend on
    # line numbers, source names, scopes or ordering of the blocks.
    lines = body[body.index("    bb0: {"):].splitlines()
    blocks = {}
    while lines:
        m = re.fullmatch(r"    (bb\d+)(?: \(cleanup\))?: \{", lines.pop(0))
        require(m and m[1] not in blocks, f"bad block in {signature}")
        ops = []
        while lines[0] != "    }":
            op = lines.pop(0).strip()
            require(op.endswith(";"), f"unsupported statement {op}")
            ops.append(op[:-1])
        require(ops, "empty block")
        blocks[m[1]] = ops
        lines.pop(0)
        if lines:
            require(not lines.pop(0), "expected blank line")
    return blocks


def edge(op):
    # Only ordinary returns are followed. Library calls are assumed to
    # complete. Arithmetic asserts are separately translated into checks.
    return re.fullmatch(r"(.+) -> \[(?:return|success): (bb\d+), unwind (?:continue|terminate\(cleanup\))\]"
                        r"|(.+) -> \[(?:return|success): (bb\d+), unwind: bb\d+\]", op)


def branch(condition, yes, no):
    return f"if {condition} then\n{indent(yes, '  ')}\nelse\n{indent(no, '  ')}"


@dataclass(frozen=True)
class Checked:
    value: str
    guard: str


def operand(env, place):
    name = re.sub(r"^(copy|move) ", "", place)
    if name in env:
        return env[name]
    m = re.fullmatch(r"const (\d+)_(?:u64|i32|u32)", name)
    if m:
        return m[1]
    m = re.fullmatch(r"\((_\d+)\.([01]): (u64|bool)\)", name)
    if m:
        pair = env[m[1]]
        require(isinstance(pair, Checked), "not a checked operation")
        return pair.value if m[2] == "0" else pair.guard
    m = re.fullmatch(r"\(\((_\d+) as Continue\)\.0: (?:&mut )?u64\)", name)
    if m:
        return env[m[1]].value
    raise ValueError(f"unsupported operand {place}")


def expression(env, rhs):
    def get(name):
        return operand(env, name)

    if m := re.fullmatch(r"(Add|Sub|Mul)WithOverflow\((.+), (.+)\)", rhs):
        a, b = get(m[2]), get(m[3])
        op = {"Add": "+", "Mul": "*", "Sub": "-"}[m[1]]
        value = f"({a} {op} {b})"
        return Checked(value, f"{b} ≤ {a}" if op == "-" else f"{value} < 2^64")
    if m := re.fullmatch(r"(BitAnd|BitXor|BitOr|Shr|Eq|Ne|Lt)\((.+), (.+)\)", rhs):
        a, b = get(m[2]), get(m[3])
        op = {"BitAnd": "&&&", "BitOr": "|||", "BitXor": "^^^",
              "Shr": ">>>", "Eq": "=", "Ne": "≠", "Lt": "<"}[m[1]]
        if op == ">>>":
            require(b.isdigit() and int(b) < 64, "unsupported shift")
        return f"({a} {op} {b})"
    if m := re.fullmatch(r"core::num::<impl u64>::checked_add\((.+), (.+)\)", rhs):
        value = f"({get(m[1])} + {get(m[2])})"
        return Checked(value, f"{value} < 2^64")
    if m := re.fullmatch(r"core::num::<impl u64>::trailing_zeros\((.+)\)", rhs):
        return f"(ctz 64 {get(m[1])})"
    if m := re.fullmatch(r"const (\d+)_i32 as u32 \(IntToInt\)", rhs):
        return m[1]
    # The slice adapter emits the Nat value of each u64::from_le_bytes.
    if m := re.fullmatch(r"(?:core::num::<impl u64>::from_le_bytes|<u64 as From<u32>>::from|"
                         r"Option::<u64>::as_mut|<Option<(?:&mut )?u64> as Try>::branch)\((.+)\)", rhs):
        return get(m[1])
    if m := re.fullmatch(r"discriminant\((_\d+)\)", rhs):
        # Try::branch uses discriminant zero for Continue.
        return env[m[1]].guard
    if rhs == "&mut ((*_1).0: std::option::Option<u64>)":
        require(rhs[5:] not in env, "cursor reassignment before as_mut")
        return Checked("cursor.getD 0", "cursor.isSome")
    if m := re.fullmatch(r"Bitmap \{ base: (.+), bits: (.+) \}", rhs):
        return f"({get(m[1])}, {get(m[2])})"
    if m := re.fullmatch(r"Option::<(?:Bitmap|u64)>::Some\((.+)\)", rhs):
        return get(m[1])
    if rhs in {"Option::<u64>::None", "<Option<Bitmap> as FromResidual<Option<!>>>::"
               "from_residual(const Option::<!>::None)"}:
        return None
    if m := re.fullmatch(r"Bitmap::take\((.+), (.+)\)", rhs):
        return ("call", f"takeMir ({get(m[1])}) {get(m[2])}")
    return get(rhs)


def lower(blocks, initial, state):
    def walk(label, env, path):
        require(label not in path, f"unexpected cycle to {label}")
        path = path | {label}
        ops = blocks[label]

        def follow(target):
            return walk(target, env.copy(), path)

        for i, op in enumerate(ops):
            terminal = i + 1 == len(ops)
            call = edge(op)
            if call:
                require(terminal, "early call")
                op, target = (call[1], call[2]) if call[1] else (call[3], call[4])
            if m := re.fullmatch(r"assert\((!?)move (.+?), \".*", op):
                require(call, "missing assertion edge")
                condition = operand(env, m[2])
                # Overflow pair projections carry the *absence* of overflow.
                require(bool(m[1]) == m[2].endswith(".1: bool)"), "unexpected assertion polarity")
                return branch(condition, follow(target), "none")
            if m := re.fullmatch(r"(.+) = (.+)", op):
                require(re.fullmatch(r"_\d+", m[1]) or m[1] in state, f"unknown store {m[1]}")
                # A delegated mutable call is only supported as the last
                # action. Its continuation may not use stale cursor state.
                if m[2].startswith("Bitmap::take("):
                    require(m[1] == "_0" and call and blocks[target] == ["return"], "non-tail take")
                env[m[1]] = expression(env, m[2])
                if call:
                    return follow(target)
                continue
            require(terminal and not call, f"bad instruction {op}")
            if m := re.fullmatch(r"goto -> (bb\d+)", op):
                return follow(m[1])
            if m := re.fullmatch(r"switchInt\(move (_\d+)\) -> \[0: (bb\d+), otherwise: (bb\d+)\]", op):
                return branch(env[m[1]], follow(m[3]), follow(m[2]))
            if m := re.fullmatch(r"switchInt\(move (_\d+)\) -> \[0: (bb\d+), 1: (bb\d+), otherwise: (bb\d+)\]", op):
                require(blocks[m[4]] == ["unreachable"], "unexpected Try edge")
                return branch(env[m[1]], follow(m[2]), follow(m[3]))
            require(op == "return", f"bad terminator {op}")
            value = env["_0"]
            if value is None:
                return "some none"
            if isinstance(value, tuple):
                require(value[0] == "call", "bad tail call")
                return value[1]
            if len(state) == 1:
                return f"some (some ({env[state[0]]}, {value}))"
            return f"some (some ({value}, {env[state[0]]}, {env[state[1]]}))"
        raise ValueError("missing terminator")

    return indent(walk("bb0", initial, set()), "  ")


class Flow:
    """Recognise structured regions by following their normal successors.

    Bind register names on first occurrence, verify aliases and ensure that
    distinct metavariables denote distinct MIR locals. A split ends a region
    and returns successors in *discriminant* order regardless of block order.
    """

    def __init__(self, blocks):
        self.blocks = blocks
        self.names = {"_out": "_0", "_table": "_1"}
        self.values = {}

    def pattern(self, template, line):
        fields = re.split(r"(?<!\w)(_[a-z]+)\b|(\$[a-z]+)", template)
        regex = ""
        for field in fields:
            if not field:
                continue
            if field.startswith("$"):
                regex += r"(\d+)"
            elif re.fullmatch("_[a-z]+", field):
                regex += r"(_\d+)"
            else:
                regex += re.escape(field)
        m = re.fullmatch(regex, line)
        require(m, f"expected {template}, got {line}")
        keys = [x for x in fields if x and re.fullmatch("(_|\\$)[a-z]+", x)]
        for key, value in zip(keys, m.groups(), strict=True):
            dest = self.names if key.startswith("_") else self.values
            if dest is self.names and key not in dest:
                require(value not in dest.values(), f"aliased local {key}")
            require(dest.setdefault(key, value) == value, f"conflicting {key} at {line}")

    def region(self, label, *pattern):
        """Return either successors of a switch, a return, or a back edge."""
        ops = iter(pattern)
        visited = set()
        while label not in visited:
            visited.add(label)
            block = self.blocks[label]
            for i, op in enumerate(block):
                call = edge(op)
                if call:
                    require(i + 1 == len(block), "early call")
                    op, label = (call[1], call[2]) if call[1] else (call[3], call[4])
                if m := re.fullmatch(r"(switchInt\(move _\d+\)) -> \[0: (bb\d+), otherwise: (bb\d+)\]", op):
                    self.pattern(next(ops), "bool " + m[1])
                    require(next(ops, None) is None and i + 1 == len(block), "bad bool split")
                    return m[2], m[3]
                if op.startswith("switchInt"):
                    m = re.fullmatch(r"(switchInt\(move _\d+\)) -> \[([01]): (bb\d+), ([01]): (bb\d+), "
                                     r"otherwise: (bb\d+)\]", op)
                    require(m and m[2] != m[4] and self.blocks[m[6]] == ["unreachable"], "bad switch")
                    self.pattern(next(ops), m[1])
                    require(next(ops, None) is None and i + 1 == len(block), "bad split")
                    return (m[3], m[5]) if m[2] == "0" else (m[5], m[3])
                if op.startswith("goto"):
                    require(i + 1 == len(block), "early goto")
                    label = re.fullmatch(r"goto -> (bb\d+)", op)[1]
                    if pattern[-1] == "back":
                        require(next(ops, None) == "back", "wrong loop body")
                        return label
                    break
                self.pattern(next(ops), op)
                if op == "return":
                    require(next(ops, None) is None and i + 1 == len(block), "bad return")
                    return None
            else:
                require(call, "missing successor")
        raise ValueError(f"unexpected cycle at {label}")


def loops(mir):
    # Cursor::default has no arguments. In this function _1 denotes a local.
    default = Flow(graph(mir, "default() -> Cursor"))
    default.names.pop("_table")
    default.region("bb0", "_init = <Option<u64> as Default>::default()", "_out = Cursor(move _init)", "return")
    flow = Flow(graph(mir, "decode(_1: &[u8]) -> Option<Vec<u64>>"))
    residual = "_out = <Option<Vec<u64>> as FromResidual<Option<!>>>::from_residual(const Option::<!>::None)"
    aligned, refuse = flow.region(
        "bb0", "_chunks = core::slice::<impl [u8]>::as_chunks::<8>(copy _table)",
        "_words = copy (_chunks.0: &[[u8; 8]])", "_rest = copy (_chunks.1: &[u8])",
        "_empty = core::slice::<impl [u8]>::is_empty(copy _rest)",
        "_check = core::bool::<impl bool>::then_some::<()>(move _empty, const ())",
        "_aligned = <Option<()> as Try>::branch(move _check)",
        "_tag = discriminant(_aligned)", "switchInt(move _tag)")
    flow.region(refuse, residual, "return")
    empty, first = flow.region(
        aligned, "_pair = core::slice::<impl [[u8; 8]]>::split_first(copy _words)",
        "_split = discriminant(_pair)", "switchInt(move _split)")
    flow.region(empty, "_vec = Vec::<u64>::new()", "_out = Option::<Vec<u64>>::Some(move _vec)", "return")
    start, refuse = flow.region(
        first, "_ptr = no_retag copy (((_pair as Some).0: (&[u8; 8], &[[u8; 8]])).0: &[u8; 8])",
        "_head = copy (*_ptr)", "_tail = copy (((_pair as Some).0: (&[u8; 8], &[[u8; 8]])).1: &[[u8; 8]])",
        "_cursor = <Cursor as Default>::default()", "_cp = &mut _cursor",
        "_first = Cursor::read(move _cp, copy _head)",
        "_one = <Option<Bitmap> as Try>::branch(move _first)", "_status = discriminant(_one)",
        "switchInt(move _status)")
    flow.region(refuse, residual, "return")
    outer = flow.region(
        start, "_bitmap = move ((_one as Continue).0: Bitmap)", "_base = copy (_bitmap.$firstfield: u64)",
        "_len = PtrMetadata(copy _words)", "_mul = MulWithOverflow(copy _len, const $reserve_usize)",
        'assert(!move (_mul.1: bool), "attempt to compute `{} * {}`, which would overflow", move _len, const $reserve_usize)',
        "_size = move (_mul.0: usize)", "_places = Vec::<u64>::with_capacity(move _size)",
        "_dest = &mut _places", "_done = Vec::<u64>::push(move _dest, copy _base)",
        "_iter = <&[[u8; 8]] as IntoIterator>::into_iter(copy _tail)", "_wordsiter = move _iter", "back")
    end, body = flow.region(
        outer, "_it = &mut _wordsiter",
        "_more = <std::slice::Iter<'_, [u8; 8]> as Iterator>::next(copy _it)",
        "_wordtag = discriminant(_more)", "switchInt(move _wordtag)")
    flow.region(end, "_result = move _places", "_out = Option::<Vec<u64>>::Some(move _result)", "return")
    bitmap, refuse = flow.region(
        body, "_slot = no_retag copy ((_more as Some).0: &[u8; 8])", "_word = copy (*_slot)",
        "_reader = &mut _cursor", "_step = Cursor::read(move _reader, copy _word)",
        "_walk = <Option<Bitmap> as Try>::branch(move _step)",
        "_ok = discriminant(_walk)", "switchInt(move _ok)")
    flow.region(refuse, residual, "drop(_places)", "return")
    inner = flow.region(
        bitmap, "_mask = move ((_walk as Continue).0: Bitmap)",
        "_bits = <Bitmap as IntoIterator>::into_iter(copy _mask)", "_bitsiter = move _bits", "back")
    resume, push = flow.region(
        inner, "_ref = &mut _bitsiter", "_item = <Bitmap as Iterator>::next(copy _ref)",
        "_itemtag = discriminant(_item)", "switchInt(move _itemtag)")
    again = flow.region(
        push, "_place = copy ((_item as Some).0: u64)", "_buf = &mut _places",
        "_add = Vec::<u64>::push(move _buf, copy _place)", "back")
    require((resume, again) == (outer, inner), "wrong loop back edges")
    return flow.values["$reserve"], {"0": "1", "1": "2"}[flow.values["$firstfield"]]


def translate(mir):
    projection("relr", "Bitmap", "base bits")
    take = lower(graph(mir, "take(_1: &mut u64, _2: u64) -> Option<Bitmap>"),
                 {"(*_1)": "cursor", "_2": "entry"}, ["(*_1)"])
    fields = ["((*_1).0: u64)", "((*_1).1: u64)"]
    advance = lower(graph(mir, "next(_1: &mut Bitmap) -> Option<u64>"),
                    dict(zip(fields, ["base", "bits"])), fields)
    read = lower(graph(mir, "read(_1: &mut Cursor, _2: [u8; 8]) -> Option<Bitmap>"),
                 {"_2": "word"}, ["((*_1).0: std::option::Option<u64>)"])
    reserve, first = loops(mir)
    return f"""-- Generated by verification/relr_decode_mir.py using cargo rustc.
import RelrCodec

namespace Relr.RustDecode

abbrev Bitmap := Nat × Nat

-- Library contract for u64::trailing_zeros, including its result on zero.
def ctz : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, x => if x % 2 = 1 then 0 else 1 + ctz n (x / 2)

-- Outer none means an assertion failed or a loop ran out of fuel.
-- Inner none is the Rust None. Discard local state at early returns.
def takeMir (cursor entry : Nat) : Option (Option (Nat × Bitmap)) :=
{take}

def nextMir (base bits : Nat) : Option (Option (Nat × Bitmap)) :=
{advance}

def readMir (cursor : Option Nat) (word : Nat) : Option (Option (Nat × Bitmap)) :=
{read}

-- The inner loop exits with the accumulated vector when next returns
-- None. Each push appends one value. One final call tests for exhaustion.
def pushLoop : Nat → Bitmap → List Nat → Option (List Nat)
  | 0, _, _ => none
  | n+1, (base, bits), acc =>
    match nextMir base bits with
    | none => none
    | some none => some acc
    | some (some (value, rest)) => pushLoop n rest (acc ++ [value])

def wordsLoop : List Nat → Option Nat → List Nat → Option (Option (List Nat))
  | [], _, acc => some (some acc)
  | word :: ws, cursor, acc =>
    match readMir cursor word with
    | none => none
    | some none => some none
    | some (some (endPos, mask)) =>
      match pushLoop 64 mask acc with
      | none => none
      | some next => wordsLoop ws (some endPos) next

def decodeMir (bs : List Nat) : Option (Option (List Nat)) :=
  let n := bs.length / 8
  if bs.length % 8 = 0 then
    match readWords 8 false n bs with
    | [] => some (some [])
    | first :: tail =>
      match readMir none first with
      | none => none
      | some none => some none
      | some (some (endPos, bitmap)) =>
        if n * {reserve} < 2^64 then wordsLoop tail (some endPos) [bitmap.{first}]
        else none
  else some none

end Relr.RustDecode
"""


def compile_mir():
    with tempfile.TemporaryDirectory(prefix="decode-") as work:
        out = Path(work, "relr.mir")
        subprocess.run(["cargo", "rustc", "--locked", "--lib", "-p", "bald-elf-replace-relr",
                        "--", f"--emit=mir={out}"], check=True)
        return out.read_text()



def altered(mir, old, new):
    require(old in mir, f"mutation anchor was not found: {old}")
    return mir.replace(old, new, 1)


def controls(mir, lean):
    # Each supported change must be visible in the generated program.
    # This exercises the translation itself, not just text comparisons.
    checks = [
        ("MulWithOverflow(const 63_u64", "MulWithOverflow(const 62_u64", "(62 * 8)"),
        ("Shr(copy _2, const 1_i32)", "Shr(copy _2, const 2_i32)", "(entry >>> 2)"),
        ("MulWithOverflow(const 8_u64", "MulWithOverflow(const 4_u64", "(4 * (ctz 64 bits))"),
        ("BitAnd(copy ((*_1).1: u64)", "BitOr(copy ((*_1).1: u64)", "bits ||| (bits - 1)"),
        ("BitAnd(copy _3, const 1_u64)", "BitAnd(copy _3, const 2_u64)", "word &&& 2"),
        ("checked_add(copy _3, const 8_u64)", "checked_add(copy _3, const 7_u64)", "word + 7"),
        ("bits: const 1_u64", "bits: const 0_u64", "(word, 0)"),
        ("copy (_20.0: u64)", "copy (_20.1: u64)", "[bitmap.2]"),
    ]
    for old, new, term in checks:
        code = translate(altered(mir, old, new))
        require(term in code and term not in lean, f"mutation did not change the translation: {new}")
    changed = translate(mir.replace("const 8_usize", "const 9_usize"))
    require("n * 9 <" in changed, "lost reservation arithmetic")
    invalid = [
        ("as_chunks::<8>", "as_chunks::<4>"),
        ("switchInt(move _8) -> [0: bb6, 1: bb7", "switchInt(move _8) -> [0: bb7, 1: bb6"),
        ("push(move _45, copy _43)", "push(move _45, copy _15)"),
        ("goto -> bb31;\n    }\n}", "goto -> bb21;\n    }\n}"),
        ("Vec::<u64>::with_capacity", "Vec::<u64>::new"),
        ("::from_le_bytes(copy _2)", "::from_be_bytes(copy _2)"),
        ("::trailing_zeros", "::leading_zeros"),
    ]
    for old, new in invalid:
        mutant = altered(mir, old, new)
        try:
            translate(mutant)
        except (ValueError, StopIteration):
            continue
        raise ValueError(f"unexpected acceptance of {new}")
    print(f"Checked {len(checks) + 1} changed programs and rejected {len(invalid)} unsupported MIR changes")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mir", type=Path, help="use previously generated dev MIR for bald-elf-replace-relr")
    parser.add_argument("--mutations", action="store_true", help="run translation controls")
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--check", action="store_true", help="compare against the definition compiled by Lean")
    mode.add_argument("--write", action="store_true", help="regenerate the Lean functions")
    args = parser.parse_args()
    mir = args.mir.read_text() if args.mir else compile_mir()
    lean = translate(mir)
    if args.write:
        DEST.write_text(lean)
    else:
        require(lean == DEST.read_text(), "decoder MIR differs from RelrRustDecodeMir.lean")
    if args.mutations:
        controls(mir, lean)
    print("Translated five RELR decoder functions from Rust MIR")


if __name__ == "__main__":
    main()
