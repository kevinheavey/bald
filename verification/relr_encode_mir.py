"""Extract the sorted encoder's normal paths from rustc text MIR.

This is deliberately a small, version-specific translator. A loop head is
a function boundary. Traverse each path to the next cut or return, carrying
the locals as Lean expressions, including the updated values of borrows.
Unrecognized instructions and changes to the live state at cuts are errors.
No Rust files under the checkout are edited.
"""

import argparse
import re
import shutil
import subprocess
import tempfile
from pathlib import Path
from textwrap import indent

ROOT = Path(__file__).resolve().parents[1]
SRC = ROOT / "crates/bald-elf-relr/src"
DEST = Path(__file__).with_name("RelrRustEncodeMir.lean")


def check(condition, why):
    if not condition:
        raise ValueError(why)


def compile_mir(src, out, *, mutant=False):
    lib = out.with_name("libbald_elf_relr.rlib")
    subprocess.run(
        [
            "rustc",
            "--edition=2024",
            "--crate-name",
            "bald_elf_relr",
            "--crate-type=rlib",
            "--out-dir",
            out.parent,
            f"--emit=mir={out},link={lib}",
            "-C",
            "overflow-checks=no",
            *(["-A", "unused"] if mutant else []),
            src / "lib.rs",
        ],
        check=True,
    )
    # Check the discriminants used by dispatch and the usize width. These
    # facts are not available in the textual MIR of the match itself.
    probe = """
        use bald_elf_relr::WordSize;
        const _: () = assert!(usize::BITS == 64);
        const _: () = assert!(WordSize::Four as usize == 0 && WordSize::Eight as usize == 1);
    """
    subprocess.run(
        [
            "rustc",
            "--edition=2024",
            "--extern",
            f"bald_elf_relr={lib}",
            "--crate-type=rlib",
            "--emit=metadata",
            "-o",
            out.with_suffix(".rmeta"),
            "-",
        ],
        check=True,
        input=probe,
        text=True,
    )
    return functions(out.read_text())


def functions(text):
    text = re.sub(r"\{closure@[^}]+\}", "Closure", text)
    funcs = {}
    for header, body in re.findall(r"^((?:fn|const) [^\n]+?) \{\n(.*?)^\}", text, re.MULTILINE | re.DOTALL):
        blocks = {}
        for i, lines in re.findall(r"^    bb(\d+): \{\n(.*?)^    \}", body, re.MULTILINE | re.DOTALL):
            check(int(i) not in blocks, f"duplicate bb{i}")
            check(all(line.endswith(";") for line in lines.splitlines()), f"bad instruction in bb{i}")
            instructions = [line.strip().removesuffix(";") for line in lines.splitlines()]
            blocks[int(i)] = instructions
        if blocks:
            check(header not in funcs or funcs[header] == blocks, f"ambiguous MIR definition: {header}")
            funcs[header] = blocks
    return funcs


def only(funcs, suffix):
    found = [b for h, b in funcs.items() if h.endswith(suffix)]
    check(len(found) == 1, f"expected one function ending in {suffix}")
    return found[0]


def const_slots(blocks, width):
    """Evaluate rustc's checked constant arithmetic at the two monomorphizations."""
    values = {"const WORD": width}
    pc = 0
    for _ in range(len(blocks)):
        for line in blocks[pc]:
            if re.fullmatch(r"Storage(Live|Dead)\(_\d+\)", line):
                continue
            if line == "return":
                return values["_0"]
            if m := re.fullmatch(r"(_\d+) = (\w+)WithOverflow\((.*), const (\d+)_u64\)", line):
                dest, op, lhs, rhs = m.groups()
                a, b = values[lhs.removeprefix("copy ")], int(rhs)
                n = {"Mul": a * b, "Sub": a - b, "Add": a + b}[op]
                check(0 <= n < 2**64, line)
                values[dest + ".0"] = n
            elif m := re.fullmatch(
                r"assert\(!move \((_\d+)\.1: bool\), .* -> \[success: bb(\d+), unwind continue\]", line
            ):
                check(m[1] + ".0" in values, line)
                pc = int(m[2])
                break
            elif m := re.fullmatch(r"(_\d+) = move \((_\d+\.0): u64\)", line):
                values[m[1]] = values[m[2]]
            else:
                raise ValueError(line)
    raise ValueError("no return from SLOTS")


# Intrinsics and operations of the release-profile monomorphizations.
# Byte addresses and bitmaps are unsigned. Mutable argument places are
# carried explicitly (the index, bitmap and window of a particular call).
OPS = {
    "Ge": "({} ≥ {})",
    "Gt": "({} > {})",
    "Lt": "({} < {})",
    "Le": "({} ≤ {})",
    "Eq": "({} = {})",
    "Ne": "({} ≠ {})",
    "Add": "(({} + {}) % 2^64)",
    "Mul": "(({} * {}) % 2^64)",
    "BitAnd": "({} &&& {})",
    "BitOr": "({} ||| {})",
    "BitXor": "({} ^^^ {})",
    "Shl": "(({} <<< ({} % 64)) % 2^64)",
    "core::num::<impl u64>::wrapping_add": "(({} + {}) % 2^64)",
    "core::num::<impl u64>::wrapping_sub": "(BitVec.ofNat 64 {} - BitVec.ofNat 64 {})",
    "core::num::<impl u64>::rotate_right": "(BitVec.rotateRight {} {}).toNat",
    "core::num::<impl u64>::trailing_zeros": "(ctz {})",
    "EvenAddress::get": "(get {})",
    "EvenAddress": "{}",
    "Bitmap::<WORD>": "{}",
    "EvenAddress::advance::<WORD>": "(advance w {} {})",
    "NonZero::<u64>::get": "{}",
    "NonZero::<u64>::new": "(if {0} = 0 then none else some {0})",
    "Option::<NonZero<u64>>::map::<window::Pending<WORD>, fn(NonZero<u64>) -> window::Pending<WORD> {window::Pending::<WORD>}>": "{0}",
    "Bitmap::<WORD>::pending": "(pending {})",
    "<Option<window::Pending<WORD>> as Try>::branch": "{}",
    "<Option<u64> as FromResidual<Option<!>>>::from_residual": "{}",
    "window::Pending::<WORD>::word": "(word {})",
    "Window::<WORD>::new": "(fresh {})",
    "Option::<u64>::Some": "(some {})",
    "Option::<&u64>::Some": "(some {})",
    "Option::<&u64>::copied": "{}",
    "Option::<u64>::as_ref": "{}",
    "Option::<(EvenAddress, Window<WORD>)>::Some": "(some {})",
    "SortedSites::<'_>::addresses": "(addresses {})",
    "core::slice::<impl [u64]>::get::<usize>": "{}[{}]?",
    "<impl Scan as window::Scan>::read": "(read {} {})",
    "<Option<&u64> as PartialEq>::eq": "({} = {})",
    "core::bool::<impl bool>::then::<usize, Closure>": "(if {} then some (increment {}) else none)",
    "after_duplicate": "(duplicate {} {} {})",
    "PtrMetadata": "{}.length",
    "<S as Input>::len": "(size {})",
    "Vec::<u64>::new": "([] : List Nat)",
    "window::Cursor::<SortedSites<'_>>::new": "(initCursor {})",
    "SortedSites::<'_>": "{}",
    "encode_words::<4>": "(run 4 {})",
    "encode_words::<8>": "(run 8 {})",
}
CONSTS = {
    "const WORD": "w",
    "const window::Bitmap::<WORD>::SLOTS": "(bound w)",
    "const window::EvenAddress::literal::promoted[0]": "assertValue",
    "const false": "false",
    "const true": "true",
    "const Option::<!>::None": "none",
    "Option::<(EvenAddress, Window<WORD>)>::None": "none",
}


def operand(raw, env):
    name = re.sub(r"^(no_retag )?(move |copy |&mut |&)", "", raw)
    if name in env:
        return env[name]
    if m := re.fullmatch(r"const (\d+)_(u64|usize|i32)", name):
        return m[1]
    if m := re.fullmatch(r"\(\*(_\d+)\)", name):
        return env[m[1]]
    return CONSTS[name]


def expr(rhs, env):
    if (
        rhs in CONSTS or rhs.startswith(("copy ", "move ", "no_retag copy ", "&", "const "))
    ) and rhs != "&(*_3)[_2]":
        return operand(rhs, env)
    if m := re.fullmatch(
        r"(?:window::Cursor::<S>|Window::<WORD>) \{ (?:sites|cursor): (.+), (?:index|bitmap): (.+) \}", rhs
    ):
        return f"({operand(m[1], env)}, {operand(m[2], env)})"
    if m := re.fullmatch(r"Closure \{ at: (move _\d+) \}", rhs):
        return operand(m[1], env)
    if rhs == "&(*_3)[_2]":
        return f"{env['_3']}[{env['_2']}]?"
    if rhs.startswith("discriminant("):
        return rhs
    if rhs.startswith("("):
        return "(" + ", ".join(operand(a, env) for a in rhs[1:-1].split(", ")) + ")"
    if rhs.endswith(", window::Pending::<WORD>)"):
        rhs = rhs.removesuffix(", window::Pending::<WORD>)") + ")"
    op = next((key for key in OPS if rhs.startswith(key + "(")), rhs)
    args = rhs[len(op) + 1 : -1]
    operands = [operand(a, env) for a in args.split(", ") if a]
    check(len(operands) == (OPS[op].count("{}") or int("{0}" in OPS[op])), "wrong arity: " + rhs)
    return OPS[op].format(*operands)


def block(head, body):
    return head + "\n" + indent(body, "  ")


def paths(blocks, initial, finish, *, start=0, stop=None, call=None, payload=None, panic=None, writes=()):
    """Symbolically execute the normal successors. Back edges call stop."""

    def walk(pc, env, visited):
        if stop and (result := stop(pc, env, visited)) is not None:
            return result
        check(pc not in visited, f"unrecognized loop at bb{pc}")
        visited = visited | {pc}
        code = ""
        for line in blocks[pc]:
            if line == "return":
                return code + finish(env)
            if m := re.fullmatch(
                r"(?:goto -> bb(\d+)|drop\(_[34569]\) -> \[return: bb(\d+), unwind(?: continue|: bb\d+)\])",
                line,
            ):
                return code + walk(int(m[1] or m[2]), env, visited)
            if m := re.fullmatch(
                r"switchInt\((?:copy|move) (_\d+)\) -> \[0: bb(\d+), otherwise: bb(\d+)\]", line
            ):
                test = env[m[1]]
                if test in ("false", "true"):
                    return code + walk(int(m[3] if test == "true" else m[2]), env, visited)
                yes, no = walk(int(m[3]), env.copy(), visited), walk(int(m[2]), env.copy(), visited)
                return code + block(f"if {test} then", yes) + "\n" + block("else", no)
            if m := re.fullmatch(
                r"switchInt\(move (_\d+)\) -> \[([01]): bb(\d+), ([01]): bb(\d+), otherwise: bb(\d+)\]", line
            ):
                check(m[2] != m[4] and blocks[int(m[6])] == ["unreachable"], line)
                if m[3] == m[5]:
                    return code + walk(int(m[3]), env, visited)
                key = re.fullmatch(r"discriminant\((_\d+)\)", env[m[1]])[1]
                value, fields, tag = payload[key]
                targets = {m[2]: int(m[3]), m[4]: int(m[5])}
                yes = walk(targets[tag], env | fields, visited)
                no = walk(targets["0" if tag == "1" else "1"], env.copy(), visited)
                return (
                    code
                    + f"match {env[key]} with\n"
                    + block(f"| some {value} =>", yes)
                    + "\n"
                    + block("| none =>", no)
                )
            if m := re.fullmatch(
                r'assert\(move (_\d+), "index out of bounds: .* -> \[success: bb(\d+), unwind continue\]',
                line,
            ):
                return code + block(f"if {env[m[1]]} then", walk(int(m[2]), env, visited)) + "\nelse none"
            if m := re.fullmatch(
                r'assert\(!move (_\d+), "attempt to divide .* -> \[success: bb(\d+), unwind continue\]', line
            ):
                return code + f"if {env[m[1]]} then none\n" + block("else", walk(int(m[2]), env, visited))
            if panic and line == "_11 = core::panicking::AssertKind::Eq":
                check(panic == pc, line)
                return code + "none"
            stmt, _, target = line.rpartition(" -> ") if " -> [" in line else (line, "", "")
            dest, rhs = stmt.split(" = ", 1)
            check(
                dest in writes or (re.fullmatch(r"_\d+", dest) and dest not in initial),
                "unsupported assignment: " + line,
            )
            if call and (emitted := call(dest, rhs, env)) is not None:
                code += emitted
            else:
                env[dest] = expr(rhs, env)
            if target:
                pc = int(re.fullmatch(r"\[return: bb(\d+), unwind(?:: bb\d+| continue)\]", target)[1])
                return code + walk(pc, env, visited)
        raise ValueError(f"no terminator in bb{pc}")

    return walk(start, initial.copy(), set())


PRELUDE = """-- Generated from rustc MIR by verification/relr_encode_mir.py.
namespace Relr.RustEncode.Mir

def ctz (x : Nat) := ((List.range 64).find? (fun i => x.testBit i)).getD 64

abbrev Window := Nat × Nat
abbrev Cursor := List Nat × Nat

inductive Step where
  | done : List Nat → Step
  | emit : Nat → Window → List Nat → Step
"""


def emit(funcs):
    out = [PRELUDE]

    def define(sig, body):
        out.append(block(f"def {sig} :=", body))

    def get(suffix):
        return only(funcs, suffix)

    def simple(sig, suffix, initial, fmt="{_0}"):
        define(sig, paths(get(suffix), initial, lambda e: fmt.format(**e)))

    slots = get("::SLOTS: u64 =")
    define("bound (w : Nat)", f"if w = 4 then {const_slots(slots, 4)} else {const_slots(slots, 8)}")
    simple("get (x : Nat)", "::get(_1: EvenAddress) -> u64", {"(_1.0: u64)": "x"})
    simple(
        "advance (w c n : Nat)",
        "::advance(_1: EvenAddress, _2: u64) -> EvenAddress",
        {"(_1.0: u64)": "c", "_2": "n"},
    )
    place = "((*_1).0: u64)"
    bitmap = get("::insert(_1: &mut Bitmap<WORD>, _2: EvenAddress, _3: u64) -> bool")
    define(
        "bitmap (w c x m : Nat) : Bool × Nat",
        paths(
            bitmap, {place: "m", "_2": "c", "_3": "x"}, lambda e: f"({e['_0']}, {e[place]})", writes=(place,)
        ),
    )
    simple(
        "pending (m : Nat) : Option Nat",
        "::pending(_1: Bitmap<WORD>) -> Option<window::Pending<WORD>>",
        {"(_1.0: u64)": "m"},
    )
    simple(
        "word (m : Nat)", "::word(_1: window::Pending<WORD>) -> u64", {"(_1.0: std::num::NonZero<u64>)": "m"}
    )
    simple("fresh (c : Nat) : Window", "::new(_1: EvenAddress) -> Window<WORD>", {"_1": "c"})

    cursor = "((*_1).0: window::EvenAddress)"
    mask = "((*_1).1: window::Bitmap<WORD>)"

    def borrow(dest, rhs, env):
        if rhs == "&mut " + mask:
            env[dest] = "borrowMask"
            return ""
        if m := re.fullmatch(r"Bitmap::<WORD>::insert\(move (_\d+), (.*), (.*)\)", rhs):
            check(env[m[1]] == "borrowMask", rhs)
            env[dest] = "accepted"
            code = (
                f"let (accepted, updated) := bitmap w {operand(m[2], env)} {operand(m[3], env)} {env[mask]}\n"
            )
            env[mask] = "updated"
            return code

    def inserted(e):
        check(e[cursor] == "c", "cursor changed")
        return f"({e['_0']}, {e[mask]}, {e['(*_3)']})"

    define(
        "insert (w c x m i : Nat) : Bool × Nat × Nat",
        paths(
            get("::insert(_1: &mut Window<WORD>, _2: u64, _3: &mut usize) -> bool"),
            {mask: "m", cursor: "c", "_2": "x", "(*_3)": "i"},
            inserted,
            call=borrow,
            writes=("(*_3)",),
        ),
    )

    define(
        "flush (w c m : Nat) : Option Nat × Window",
        paths(
            get("::flush(_1: &mut Window<WORD>) -> Option<u64>"),
            {cursor: "c", mask: "m", "(*_1)": "(c, m)"},
            lambda e: f"({e['_0']}, {e['(*_1)']})",
            writes=("(*_1)",),
            payload={"_3": ("v", {"((_3 as Continue).0: window::Pending<WORD>)": "v"}, "0")},
        ),
    )

    simple(
        "addresses (xs : List Nat)", "::addresses(_1: SortedSites<'_>) -> &[u64]", {"(_1.0: &[u64])": "xs"}
    )
    simple(
        "read (xs : List Nat) (i : Nat)",
        "::read(_1: &mut SortedSites<'_>, _2: usize) -> Option<u64>",
        {"_1": "xs", "_2": "i"},
    )
    simple("size (xs : List Nat)", "::len(_1: SortedSites<'_>) -> usize", {"_1": "xs"})
    simple(
        "index (xs : List Nat) (i : Nat) : Option Nat",
        "::index(_1: &SortedSites<'_>, _2: usize) -> &u64",
        {"_1": "xs", "_2": "i"},
    )
    simple(
        "increment (i : Nat)", "after_duplicate::{closure#0}(_1: Closure) -> usize", {"(_1.0: &usize)": "i"}
    )
    simple(
        "duplicate (x : Nat) (v : Option Nat) (i : Nat) : Option Nat",
        "after_duplicate(_1: u64, _2: Option<&u64>, _3: usize) -> Option<usize>",
        {"_1": "x", "_2": "v", "_3": "i"},
    )
    skip = get("::after_literal(_1: EvenAddress, _2: usize, _3: impl Scan) -> usize")

    def skip_exit(e):
        return f"(false, {e['_0']})"

    def skip_back(pc, e, visited):
        if pc == 1 and visited:
            return f"(true, {e['_4']})"

    define(
        "dupStep (xs : List Nat) (x i : Nat) : Bool × Nat",
        paths(
            skip,
            {"_1": "x", "_3": "xs", "_4": "i"},
            skip_exit,
            start=1,
            stop=skip_back,
            writes=("_4",),
            payload={"_5": ("j", {"((_5 as Some).0: usize)": "j"}, "1")},
        ),
    )
    out.append("""def skipLoop (xs : List Nat) (x : Nat) : Nat → Nat → Option Nat
  | 0, _ => none
  | fuel + 1, i =>
    let (again, j) := dupStep xs x i
    if again then skipLoop xs x fuel j else some j""")
    define(
        "afterLiteral (xs : List Nat) (x i : Nat)",
        paths(
            skip,
            {"_1": "x", "_2": "i", "_3": "xs"},
            skip_exit,
            stop=lambda pc, e, _: f"skipLoop xs x (xs.length + 1) {e['_4']}" if pc == 1 else None,
        ),
    )

    fill = get("::fill_from(_1: &mut Window<WORD>, _2: &mut usize, _3: impl Scan) -> ()")
    check(fill[0] == ["goto -> bb1"], "fill entry")

    def attempt(dest, rhs, e):
        if m := re.fullmatch(r"Window::<WORD>::insert\(copy _1, (.*), copy _2\)", rhs):
            name = "r" + dest
            args = f"w c {operand(m[1], e)} {e['mask']} {e['(*_2)']}"
            e[dest], e["mask"], e["(*_2)"] = name, name + "m", name + "i"
            return f"let ({name}, {name}m, {name}i) := insert {args}\n"

    def completion(e, again="false"):
        return f"({again}, {e['mask']}, {e['(*_2)']})"

    define(
        "pair (w : Nat) (xs : List Nat) (c m i : Nat) : Bool × Nat × Nat",
        paths(
            fill,
            {"_3": "xs", "(*_2)": "i", "mask": "m"},
            completion,
            start=1,
            call=attempt,
            stop=lambda pc, e, v: completion(e, "true") if pc == 1 and v else None,
            payload={k: ("v" + k, {f"(({k} as Some).0: u64)": "v" + k}, "1") for k in ["_4", "_11"]},
        ),
    )
    out.append("""def fillLoop (w : Nat) (xs : List Nat) (c : Nat) : Nat → Nat → Nat → Option (Nat × Nat)
  | 0, _, _ => none
  | fuel + 1, m, i =>
    let (again, mask, j) := pair w xs c m i
    if again then fillLoop w xs c fuel mask j else some (mask, j)""")
    simple("assertValue : Nat", "::literal::promoted[0]: &u64 =", {})
    parity = get("::literal(_1: u64) -> EvenAddress")
    check(
        parity[2][-1].endswith(" -> [return: bb3, unwind continue]")
        and parity[3][-1].endswith(" -> [return: bb4, unwind continue]"),
        "literal panic path",
    )
    check(parity[4][-1].startswith("_12 = core::panicking::assert_failed::<u64, u64>"), "literal failure")
    define(
        "even (x : Nat) : Option Nat",
        paths(parity, {"_1": "x"}, lambda e: f"some {e['_0']}", panic=2, call=project_tuple),
    )

    def literal(dest, rhs, env):
        op, _, args = rhs.partition("(")
        if op in [
            "<impl Input as Index<usize>>::index",
            "EvenAddress::literal",
            "Window::<WORD>::after_literal::<impl Input>",
        ]:
            args = [operand(a, env) for a in args[:-1].split(", ")]
            if op == "EvenAddress::literal":
                fun = f"even {args[0]}"
            elif op.startswith("Window"):
                fun = f"afterLiteral {args[2]} {args[0]} {args[1]}"
            else:
                fun = f"index {args[0]} {args[1]}"
            env[dest] = "l" + dest
            return f"let l{dest} ← {fun}\n"

    define(
        "literal (w : Nat) (xs : List Nat) (i : Nat) : Option (Nat × Nat × Window)",
        block(
            "do",
            paths(
                get("::literal(_1: impl Input, _2: usize) -> (EvenAddress, usize, Window<WORD>)"),
                {"_1": "xs", "_2": "i"},
                lambda e: f"return {e['_0']}",
                call=literal,
            ),
        ),
    )
    simple("initCursor (xs : List Nat) : Cursor", "::new(_1: S) -> window::Cursor<S>", {"_1": "xs"})

    sites, pos = "((*_1).0: S)", "((*_1).1: usize)"

    def cur_literal(dest, rhs, e):
        if m := re.fullmatch(r"Window::<WORD>::literal::<S>\((.*), (.*)\)", rhs):
            e[f"({dest}.0: window::EvenAddress)"] = "val"
            e[f"({dest}.1: usize)"] = "next"
            e[f"({dest}.2: window::Window<WORD>)"] = "win"
            return f"let (val, next, win) ← literal w {operand(m[1], e)} {operand(m[2], e)}\n"

    def cur_finish(e):
        check(e[sites] == "xs", "immutable input changed")
        return f"return ({e['_0']}, {e[pos]})"

    define(
        "takeLiteral (w : Nat) (xs : List Nat) (i : Nat) : Option (Option (Nat × Window) × Nat)",
        block(
            "do",
            paths(
                get("::literal(_1: &mut window::Cursor<S>) -> Option<(EvenAddress, Window<WORD>)>"),
                {pos: "i", sites: "xs"},
                cur_finish,
                call=cur_literal,
                writes=(pos,),
            ),
        ),
    )

    def cur_fill(dest, rhs, e):
        if rhs == "&mut " + pos:
            e[dest] = "borrowPos"
            return ""
        if m := re.fullmatch(r"Window::<WORD>::fill_from::<S>\(copy _2, copy (_\d+), (.*)\)", rhs):
            check(e[m[1]] == "borrowPos", rhs)
            data = operand(m[2], e)
            check(data == "xs", rhs)
            statement = f"let (updated, next) ← fillLoop w {data} c (xs.length + 1) m {e[pos]}\n"
            e["mask"], e[pos] = "updated", "next"
            return statement

    define(
        "fill (w : Nat) (xs : List Nat) (c m i : Nat) : Option (Nat × Nat)",
        block(
            "do",
            paths(
                get("::fill(_1: &mut window::Cursor<S>, _2: &mut Window<WORD>) -> ()"),
                {pos: "i", sites: "xs", "mask": "m"},
                lambda e: f"return ({e['mask']}, {e[pos]})",
                call=cur_fill,
            ),
        ),
    )
    encode = get("fn encode_words(_1: SortedSites<'_>) -> Vec<u64>")

    def driver(dest, rhs, e):
        if m := re.fullmatch(r"&mut (_[235])", rhs):
            e[dest] = m[1]
            return ""
        if m := re.fullmatch(r"window::Cursor::<SortedSites<'_>>::literal::<WORD>\(move (_\d+)\)", rhs):
            check(e[m[1]] == "_2", rhs)
            statement = f"let (taken, j) ← takeLiteral w xs {e['i']}\n"
            e[dest], e["i"] = "taken", "j"
            return statement
        if m := re.fullmatch(
            r"window::Cursor::<SortedSites<'_>>::fill::<WORD>\(move (_\d+), copy (_\d+)\)", rhs
        ):
            check((e[m[1]], e[m[2]]) == ("_2", "_5"), rhs)
            statement = f"let (mask, next) ← fill w xs c m {e['i']}\n"
            e["i"], e["_5"] = "next", "(c, mask)"
            return statement
        if m := re.fullmatch(r"Window::<WORD>::flush\(move (_\d+)\)", rhs):
            check(e[m[1]] == "_5" and e["_5"] == "(c, mask)", rhs)
            e[dest], e["_5"] = "pendingWord", "win"
            return "let (pendingWord, win) := flush w c mask\n"
        if m := re.fullmatch(r"Vec::<u64>::push\(move (_\d+), (.*)\)", rhs):
            check(e[m[1]] == "_3", rhs)
            e["_3"] = f"({operand(m[2], e)} :: {e['_3']})"
            return ""

    def end(e):
        return f"return .done {e['_0']}.reverse"

    def emit_cut(pc, e, visited):
        if pc == 7 and visited:
            return f"return .emit {e['i']} {e['_5']} {e['_3']}"

    def outer_cut(pc, e, visited):
        if pc == 2:
            return f"outer w xs {e['i']} {e['_3']}"
        return emit_cut(pc, e, visited)

    pair_ty = "((_6 as Some).0: (window::EvenAddress, window::Window<WORD>))"
    binders = {
        "_6": (
            "(x, win)",
            {f"({pair_ty}.0: window::EvenAddress)": "x", f"({pair_ty}.1: window::Window<WORD>)": "win"},
            "1",
        ),
        "_16": ("v", {"((_16 as Some).0: u64)": "v"}, "1"),
    }
    state = {"i": "i", "_3": "acc"}
    define(
        "outer (w : Nat) (xs : List Nat) (i : Nat) (acc : List Nat) : Option Step",
        block("do", paths(encode, state, end, start=2, stop=emit_cut, call=driver, payload=binders)),
    )
    define(
        "inner (w : Nat) (xs : List Nat) (c m i : Nat) (acc : List Nat) : Option Step",
        block(
            "do",
            paths(
                encode, state | {"_5": "(c, m)"}, end, start=7, stop=outer_cut, call=driver, payload=binders
            ),
        ),
    )
    out.append("""def execute (w : Nat) (xs : List Nat) : Nat → Option Window → Nat → List Nat → Option (List Nat)
  | 0, _, _, _ => none
  | fuel + 1, cur, i, acc =>
    let result := match cur with
      | none => outer w xs i acc
      | some (c, m) => inner w xs c m i acc
    match result with
    | none => none
    | some (.done out) => some out
    | some (.emit j win out) => execute w xs fuel (some win) j out""")

    def entry(pc, e, _):
        if pc == 2:
            return f"let initial := {e['_2']}\nexecute w initial.1 (initial.1.length + 1) none initial.2 {e['_3']}"

    define("run (w : Nat) (xs : List Nat) : Option (List Nat)", paths(encode, {"_1": "xs"}, end, stop=entry))

    def sort_items(dest, rhs, e):
        if rhs == "core::slice::<impl [u64]>::sort_unstable(copy _1)":
            e["_1"] = f"(sort {e['_1']})"
            return ""

    define(
        "sortedSites (sort : List Nat → List Nat) (xs : List Nat) : List Nat",
        paths(
            get("::sort(_1: &mut [u64]) -> SortedSites<'_>"), {"_1": "xs"}, lambda e: e["_0"], call=sort_items
        ),
    )

    def sort_call(dest, rhs, e):
        if rhs == "SortedSites::<'_>::sort(copy _1)":
            e[dest] = e["_1"] = f"(sortedSites sort {e['_1']})"
            return ""

    # Lower the already-checked WordSize discriminants to 4 and 8. Expose
    # both the mutated slice and the fallible value returned by encode_words.
    dispatch = get("fn encode(_1: &mut [u64], _2: WordSize) -> Vec<u64>")
    check(dispatch[0][0] == "_3 = discriminant(_2)", "WordSize")
    m = re.fullmatch(
        r"switchInt\(move _3\) -> \[0: bb(\d+), 1: bb(\d+), otherwise: bb(\d+)\]", dispatch[0][1]
    )
    check(m and len(dispatch[0]) == 2 and dispatch[int(m[3])] == ["unreachable"], "WordSize branch")

    def arm(i):
        return paths(
            dispatch, {"_1": "xs"}, lambda e: f"({e['_1']}, {e['_0']})", call=sort_call, start=int(m[i])
        )

    define(
        "encode (sort : List Nat → List Nat) (w : Nat) (xs : List Nat) : List Nat × Option (List Nat)",
        block("if w = 4 then", arm(1)) + "\n" + block("else", arm(2)),
    )
    return "\n\n".join(out) + "\n\nend Relr.RustEncode.Mir\n"


def project_tuple(dest, rhs, e):
    if m := re.fullmatch(r"\((move _\d+), (move _\d+)\)", rhs):
        e[f"({dest}.0: &u64)"], e[f"({dest}.1: &u64)"] = operand(m[1], e), operand(m[2], e)
        return ""


# Every mutant must translate, change a concrete result and agree with
# a separately compiled Rust executable on that very same witness.
CASES = [
    ("lib", "Four => encode_words::<4>", "Four => encode_words::<8>", 4, [4, 0]),
    ("window", "base & 1", "base & 2", 8, [1]),
    ("window", "WORD * 8 - 1", "WORD * 8 - 2", 4, [0, 124]),
    ("window", "bit >= Self::SLOTS", "bit > Self::SLOTS", 8, [0, 512]),
    ("window", "1u64 << bit", "2u64 << bit", 8, [0, 8]),
    ("window", "self.0 |=", "self.0 ^=", 4, [0, 4, 4]),
    ("window", "get() << 1", "get() << 2", 4, [0, 4]),
    ("window", "1) | 1", "1) | 0", 8, [0, 8]),
    ("window", "words * WORD", "words * 4", 8, [0, 8]),
    ("window", "then(|| at + 1)", "then(|| at + 2)", 8, [0, 0, 8]),
    ("window", "next = i + 1", "next = i + 2", 4, [2, 6]),
    ("window", "*index += 1", "*index += 2", 8, [16, 0, 8]),
    ("window", "self.insert(next, index)", "self.insert(address, index)", 8, [0, 8, 16]),
    ("window", "advance::<WORD>(Bitmap::<WORD>::SLOTS)", "advance::<WORD>(1)", 8, [0, 504, 512]),
    ("window", "address.wrapping_sub(cursor.get())", "cursor.get().wrapping_sub(address)", 4, [0, 8]),
]


def observe(directory, width, sites):
    variant = {4: "Four", 8: "Eight"}[width]
    program = f"""
        use bald_elf_relr::{{encode, WordSize}};
        fn main() {{
            let mut xs: Vec<u64> = vec!{sites};
            std::panic::set_hook(Box::new(|_| {{}}));
            let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {{
                encode(&mut xs, WordSize::{variant})
            }}));
            match result {{
                Ok(words) => println!("({{:?}}, some {{:?}})", xs, words),
                Err(_) => println!("({{:?}}, none)", xs),
            }}
        }}
    """
    lib = directory / "libbald_elf_relr.rlib"
    exe = directory / "witness"
    subprocess.run(
        ["rustc", "--edition=2024", "--extern", f"bald_elf_relr={lib}", "-o", exe, "-"],
        input=program,
        text=True,
        check=True,
    )
    return subprocess.check_output([exe], text=True, timeout=5).strip()


def controls(directory, mir, original):
    scratch = directory / "src"
    shutil.copytree(SRC, scratch)
    lean = [original, "set_option linter.unusedVariables false"]
    tests = []
    # The unmodified binary and translation also have to agree on
    # executable normal, overflow, duplicate and assertion cases.
    for width, sites in [
        (4, []),
        (4, [8, 2, 6, 2]),
        (8, [0, 8, 16, 521]),
        (8, [2**64 - 2, 2**64 - 10, 2**64 - 10]),
        (8, [0, 504, 512]),
    ]:
        actual = observe(directory, width, sites)
        args = f"(List.mergeSort (fun a b => decide (a ≤ b))) {width} {sites}"
        tests.append(
            f"  unless Relr.RustEncode.Mir.encode {args} == {actual} do\n"
            f'    throw (IO.userError "encoder baseline disagrees with rustc at {sites}")'
        )
    for i, (file, before, after, width, sites) in enumerate(CASES):
        path = scratch / (file + ".rs")
        source = path.read_text()
        check(source.count(before) == 1, before)
        path.write_text(source.replace(before, after))
        mutant = emit(compile_mir(scratch, mir, mutant=True))
        path.write_text(source)
        check(mutant != original, before)
        actual = observe(directory, width, sites)
        lean.append(mutant.replace("Relr.RustEncode.Mir", f"Mutation{i}"))
        args = f"(List.mergeSort (fun a b => decide (a ≤ b))) {width} {sites}"
        tests.append(
            f"  unless Mutation{i}.encode {args} == {actual} do\n"
            f'    throw (IO.userError "encoder mutant {i} disagrees with rustc")\n'
            f"  unless Relr.RustEncode.Mir.encode {args} != {actual} do\n"
            f'    throw (IO.userError "encoder mutant {i} survived")'
        )
    lean.append("def main : IO Unit := do\n" + "\n".join(tests))
    driver = directory / "Controls.lean"
    driver.write_text("\n".join(lean))
    subprocess.run(["lean", "--run", driver], check=True)
    print(f"RELR encoder matched {len(CASES)} changed Rust executables with distinct observations")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    action = parser.add_mutually_exclusive_group(required=True)
    action.add_argument(
        "--check", action="store_true", help="compare with checked-in Lean and exercise controls"
    )
    action.add_argument("--write", action="store_true", help="regenerate the extracted module for review")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="relr-encode-") as temp:
        directory = Path(temp)
        mir = directory / "encoder.mir"
        result = emit(compile_mir(SRC, mir))
        if args.write:
            DEST.write_text(result)
        else:
            check(result == DEST.read_text(), "encoder MIR changed, regenerate with --write and re-prove")
            controls(directory, mir, result)


if __name__ == "__main__":
    main()
