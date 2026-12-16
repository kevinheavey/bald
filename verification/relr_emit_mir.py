"""Translate RELR reservation checks, indexed output and padding from Cargo MIR."""

import argparse
import re
import subprocess
import tempfile
from pathlib import Path

from relr_encode_mir import ROOT, block, check, functions, only, operand, paths

DEST = Path(__file__).with_name("RelrRustEmitMir.lean")
SRC = ROOT / "crates/bald-output-dyn-relocs/src/lib.rs"


def extract(mir):
    # Exclude unrelated linker operations and constants, retaining the
    # two concrete write_relr callbacks used by the generic writer.
    body = mir.read_text()
    selected = re.findall(
        r"^fn (?:write_relr[^\n]*|<impl at [^\n]*>::(?:checked|write|range|emit)"
        r"\([^\n]*RelrSlots[^\n]*) \{\n.*?^\}",
        body,
        flags=re.DOTALL | re.MULTILINE,
    )
    return functions("\n".join(selected))


def checked(dest, rhs, e):
    if rhs == "Option::<RelrSlots>::None":
        value = "none"
    elif m := re.fullmatch(r"Div\((.*), (.*)\)", rhs):
        value = f"({operand(m[1], e)} / {operand(m[2], e)})"
    elif m := re.fullmatch(r"core::num::<impl usize>::(is_multiple_of|checked_add)\((.*), (.*)\)", rhs):
        a, b = operand(m[2], e), operand(m[3], e)
        value = f"({a} % {b} = 0)" if m[1] == "is_multiple_of" else f"(add? {a} {b})"
    elif m := re.fullmatch(r"RelrSlots \{ offset: (.*), size: (.*), count: (.*), slots: (.*) \}", rhs):
        value = "⟨" + ", ".join(operand(x, e) for x in m.groups()) + "⟩"
    elif m := re.fullmatch(r"(.*)\(((?:move|copy|const) .*)\)", rhs):
        op = {
            "<usize as TryFrom<u64>>::try_from": "(some {})",  # checked 64-bit host
            "<usize as TryFrom<FileOffset>>::try_from": "(some {})",
            "Result::<usize, TryFromIntError>::ok": "{}",
            "<Option<usize> as Try>::branch": "{}",
            "<Option<RelrSlots> as FromResidual<Option<!>>>::from_residual": "{}",
            "Option::<RelrSlots>::Some": "(some {})",
        }.get(m[1])
        if op is None:
            return None
        value = op.format(operand(m[2], e))
    else:
        return None
    e[dest] = value
    return ""


def read(dest, rhs, e):
    if m := re.fullmatch(r"&raw const \(fake\) (.*)", rhs):
        e[dest] = operand(m[1], e)
        return ""
    if m := re.fullmatch(r"copy (\(\*_\d+\))\[(_\d+)\]", rhs):
        e[dest] = f"{operand(m[1], e)}[{operand(m[2], e)}]?"
        return ""
    if m := re.fullmatch(r"<\[u8\] as IndexMut<std::ops::Range<usize>>>::index_mut\((.*), (.*)\)", rhs):
        e[dest] = f"slice {operand(m[1], e)} {operand(m[2], e)}"
        return ""
    if m := re.fullmatch(r"std::ops::Range::<usize> \{ start: (.*), end: (.*) \}", rhs):
        e[dest] = f"({operand(m[1], e)}, {operand(m[2], e)})"
        return ""


def emit_word(dest, rhs, e):
    if m := re.fullmatch(r"\((copy _\d+),\)", rhs):
        e[dest] = operand(m[1], e)
    elif m := re.fullmatch(
        r"<impl FnOnce\(usize\) -> u64 as FnOnce<\(usize,\)>>::call_once\((.*), (.*)\)", rhs
    ):
        e[dest] = "value"
        return f"let value ← wordAt {operand(m[1], e)} {operand(m[2], e)}\n"
    elif m := re.fullmatch(r"core::num::<impl u64>::to_le_bytes\((.*)\)", rhs):
        e[dest] = f"(octets 8 {operand(m[1], e)})"
    elif m := re.fullmatch(r"RangeTo::<usize> \{ end: (.*) \}", rhs):
        e[dest] = operand(m[1], e)
    elif m := re.fullmatch(r"<\[u8; 8\] as Index<RangeTo<usize>>>::index\((.*), (.*)\)", rhs):
        e[dest] = "part"
        return f"let part ← takeBytes {operand(m[1], e)} {operand(m[2], e)}\n"
    elif m := re.fullmatch(r"core::slice::<impl \[u8\]>::copy_from_slice\(copy _2, (.*)\)", rhs):
        check("effect" not in e, rhs)
        e["effect"] = f"copyBytes target {operand(m[1], e)}"
    else:
        return None
    return ""


def transfer(dest, rhs, e):
    if m := re.fullmatch(r"RelrSlots::range\(copy _1, (.*)\)", rhs):
        e[dest] = f"(range t {operand(m[1], e)})"
    elif rhs == "&mut _11":
        e[dest] = "borrow"
    elif m := re.fullmatch(r"\((copy _\d+), (move _\d+)\)", rhs):
        check(operand(m[1], e) == "borrow", rhs)
        e[dest] = operand(m[2], e)
    elif m := re.fullmatch(
        r"<impl Fn\(&mut T, std::ops::Range<usize>\) -> &mut \[u8\] as "
        r"Fn<\(&mut T, std::ops::Range<usize>\)>>::call\((.*), (.*)\)",
        rhs,
    ):
        check(operand(m[1], e) == "slot", rhs)
        e[dest] = "target"
        return f"let target ← slot limit {operand(m[2], e)}\n"
    elif m := re.fullmatch(
        r"RelrSlots::emit::<&impl Fn\(usize\) -> u64>\(copy _1, (.*?), (.*?), (.*?)\)", rhs
    ):
        target, i, data = (operand(a, e) for a in m.groups())
        check(target == "target", rhs)
        e["_11"] = f"(command :: {e['_11']})"
        return f"let command ← issue t target {i} {data}\n"
    else:
        return None
    return ""


PRELUDE = """-- Generated from rustc MIR by verification/relr_emit_mir.py.
import RelrStore
namespace Relr.RustEmit.Mir
open Store

structure Table where
  offset : Nat
  width : Nat
  count : Nat
  slots : Nat
  deriving DecidableEq, Repr

def add? (x y : Nat) := if x+y < 2^64 then some (x+y) else none

abbrev Span := Nat × Nat

def slice (limit : Nat) (r : Span) : Option Span :=
  if r.1 ≤ r.2 ∧ r.2 ≤ limit then some r else none

def takeBytes (xs : List Nat) (n : Nat) : Option (List Nat) :=
  if n ≤ xs.length then some (xs.take n) else none

def copyBytes (r : Span) (bs : List Nat) : Option Write :=
  if bs.length = r.2 - r.1 then some ⟨r.1, bs⟩ else none

inductive Transition where
  | stop : List Write → Transition
  | again : Nat → List Write → Transition"""


def emit(funcs, *, wrapper=True):
    out = [PRELUDE]

    def define(sig, suffix, env, finish=lambda e: e["_0"], **kwargs):
        body = paths(only(funcs, suffix), env, finish, **kwargs)
        out.append(block(f"def {sig} :=", body))

    define(
        "checked (offset room width count limit : Nat) : Option Table",
        "::checked(_1: FileOffset, _2: u64, _3: usize, _4: usize, _5: usize) -> Option<RelrSlots>",
        {"_1": "offset", "_2": "room", "_3": "width", "_4": "count", "_5": "limit"},
        call=checked,
        payload={
            k: (v, {f"(({k} as Continue).0: usize)": v}, "0")
            for k, v in [("_6", "off"), ("_11", "bytes"), ("_21", "last")]
        },
    )
    define(
        "slot (limit : Nat) (r : Span) : Option Span",
        "fn write_relr::{closure#0}(_1: &Closure, _2: &mut &mut [u8], _3: std::ops::Range<usize>) -> &mut [u8]",
        {"_2": "limit", "_3": "r"},
        call=read,
    )
    define(
        "wordAt (data : List Nat) (i : Nat) : Option Nat",
        "fn write_relr::{closure#1}(_1: &Closure, _2: usize) -> u64",
        {"((*_1).0: &[u64])": "data", "_2": "i"},
        call=read,
    )
    table = {
        f"((*_1).{i}: usize)": f"t.{name}" for i, name in enumerate(("offset", "width", "count", "slots"))
    }
    define(
        "range (t : Table) (i : Nat) : Span",
        "::range(_1: &RelrSlots, _2: usize) -> std::ops::Range<usize>",
        table | {"_2": "i"},
        call=read,
    )
    issue = only(
        funcs, "::emit(_1: &RelrSlots, _2: &mut [u8], _3: usize, _4: impl FnOnce(usize) -> u64) -> ()"
    )
    body = paths(issue, table | {"_3": "i", "_4": "data"}, lambda e: e["effect"], call=emit_word)
    out.append(
        block("def issue (t : Table) (target : Span) (i : Nat) (data : List Nat) : Option Write := do", body)
    )
    writer = only(
        funcs,
        "::write(_1: &RelrSlots, _2: T, _3: impl Fn(&mut T, std::ops::Range<usize>) -> &mut [u8], "
        "_4: impl Fn(usize) -> u64) -> T",
    )

    def cut(pc, e, visited):
        if pc == 1 and visited:
            return f"return .again {e['_7']} {e['_6']}"

    def entry(pc, e, _):
        if pc == 1:
            return f"loop t limit data (t.slots + 1) {e['_5']} {e['_7']} {e['_6']}"

    state = {"_3": "slot", "_4": "data", "_5": "n", "_6": "acc", "_7": "i"}
    step = paths(
        writer,
        state,
        lambda e: f"return .stop {e['_0']}.reverse",
        start=1,
        call=transfer,
        stop=cut,
        writes=("_6", "_7"),
    )
    out.append(
        block(
            "def step (t : Table) (limit : Nat) (data : List Nat) (n i : Nat)\n"
            "    (acc : List Write) : Option Transition := do",
            step,
        )
    )
    out.append("""def loop (t : Table) (limit : Nat) (data : List Nat) :
    Nat → Nat → Nat → List Write → Option (List Write)
  | 0, _, _, _ => none
  | k+1, n, i, acc =>
    match step t limit data n i acc with
    | none => none
    | some (.stop log) => some log
    | some (.again j next) => loop t limit data k n j next""")
    initial = paths(writer, table | {"_2": "([] : List Write)"}, lambda e: e["_0"], stop=entry)
    out.append(
        block("def write (t : Table) (limit : Nat) (data : List Nat) : Option (List Write) :=", initial)
    )
    if wrapper:
        out.append(section_driver(funcs))
    return "\n\n".join(out) + "\n\nend Relr.RustEmit.Mir\n"


def section_driver(funcs):
    # Parameterize by the layout facts the wrapper reads. The selected
    # section must exist when an ID was supplied. Layout construction is
    # external, as are Arch::word_size and OutputSection::is_nobits.
    driver = only(
        funcs,
        "fn write_relr(_1: &mut [u8], _2: bald_output_dyn_records::context::RelocationLayout<'_, '_>, "
        "_3: RelocationInfo<'_>, _4: Option<SettledTable<&[u64]>>) -> Result<(), anyhow::Error>",
    )
    relr_id = "(_3.4: std::option::Option<bald_layout_merge_types::OutputSectionId>)"

    def operation(dest, rhs, e):
        if rhs == f"discriminant({relr_id})":
            value = "discriminant(_3)"
        elif m := re.fullmatch(
            r"<\[bald_layout_merge_types::OutputSection\] as "
            r"Index<bald_layout_merge_types::OutputSectionId>>::index\((.*), (.*)\)",
            rhs,
        ):
            check((operand(m[1], e), operand(m[2], e)) == ("sections", "selected"), rhs)
            value = "section"
            e[f"((*{dest}).9: bald_address_domains::FileOffset)"] = "offset"
            e[f"((*{dest}).5: u64)"] = "bytes"
        elif m := re.fullmatch(r"bald_layout_merge_types::OutputSection::is_nobits\((.*)\)", rhs):
            check(operand(m[1], e) == "section", rhs)
            value = "nobits"
        elif (
            m := re.fullmatch(
                r"(?:SettledTable::<&\[u64\]>::words|Arch::word_size)\((.*)\)",
                rhs,
            )
        ) or (m := re.fullmatch(r"(move _\d+) as usize \(IntToInt\)", rhs)):
            value = operand(m[1], e)
        elif rhs == "PtrMetadata(move _37)" and e["_37"] == "limit":
            value = "limit"
        elif m := re.fullmatch(r"RelrSlots::checked\((.*)\)", rhs):
            args = [operand(a, e) for a in m[1].split(", ")]
            check(len(args) == 5, rhs)
            value = "checked " + " ".join(args)
        elif m := re.fullmatch(r"Closure \{ words: (.*) \}", rhs):
            value = operand(m[1], e)
        elif m := re.fullmatch(
            r"RelrSlots::write::<&mut \[u8\], Closure, Closure>"
            r"\((.*), copy _1, const ZeroSized: Closure, (.*)\)",
            rhs,
        ):
            check("effect" not in e, rhs)
            e["effect"] = f"write {operand(m[1], e)} limit {operand(m[2], e)}"
            return ""
        elif rhs == "Result::<(), anyhow::Error>::Ok(const ())":
            value = e.get("effect", "some []")
        else:
            return None
        e[dest] = value
        return ""

    # Only erase formatting paths that provably return Err without a
    # call to the writer. Reject a changed control or effect on such paths.
    def error(pc, e, visited):
        if pc not in (9, 22):
            return None
        check("effect" not in e, "error after a store")
        for _ in range(len(driver)):
            code = driver[pc]
            if code[0].startswith("_0 = Result::<(), anyhow::Error>::Err("):
                check(code[1:] == ["goto -> bb24"] and driver[24] == ["return"], "changed error return")
                return "none"
            check(
                all(re.match(r"_\d+ = ", op) and "RelrSlots" not in op and "_1," not in op for op in code),
                "unexpected error handling",
            )
            pc = int(re.fullmatch(r".* -> \[return: bb(\d+), unwind continue\]", code[-1])[1])
        raise ValueError("cyclic error handler")

    payload = {
        "_3": (
            "(nobits, offset, bytes)",
            {f"(({relr_id} as Some).0: bald_layout_merge_types::OutputSectionId)": "selected"},
            "1",
        ),
        "_4": ("data", {"((_4 as Some).0: bald_layout_records::relr::SettledTable<&[u64]>)": "data"}, "1"),
        "_32": ("table", {"((_32 as Some).0: RelrSlots)": "table"}, "1"),
    }
    initial = {
        "_1": "limit",
        "_3": "selected",
        "_4": "payload",
        "(_2.2: bald_elf_types::Arch)": "width",
        "(_2.4: &[bald_layout_merge_types::OutputSection])": "sections",
    }
    body = paths(driver, initial, lambda e: e["_0"], call=operation, stop=error, payload=payload)
    return block(
        "def writeRelr (width limit : Nat) (selected : Option (Bool × Nat × Nat))\n"
        "    (payload : Option (List Nat)) : Option (List Write) :=",
        body,
    )


# Compile the same generic functions with the actual two slice adapters.
# Control runs compare resulting bytes, including those outside the table.
PROBE = """
fn write_relr(out: &mut [u8], table: RelrSlots, words: &[u64]) {
    table.write(out, |out, range| &mut out[range], |i| words[i]);
}

fn main() {
    let mut out = [189u8; 33];
    let words = [0x0102030405060708u64, 17];
    if let Some(table) = RelrSlots::checked(FileOffset::new(1), 32, 8, words.len(), out.len()) {
        write_relr(&mut out, table, &words);
        println!("some {:?}", out);
    } else {
        println!("none");
    }
}
"""

CASES = [
    ("offset.checked_add(bytes)? > limit", "offset.checked_add(bytes)? >= limit"),
    ("word(index) } else { 1 }", "word(index) } else { 0 }"),
    ("next += 1", "next += 2"),
    ("let mut next = 0;", "let mut next = 1;"),
    ("count > slots", "count < slots"),
    ("let start = self.offset + index", "let start = 0 + index"),
]


def controls(directory, funcs):
    first = SRC.read_text()
    core = first[first.index("struct RelrSlots {") : first.index("#[cfg(kani)]\nmod relr_proofs {")]
    mir = directory / "probe.mir"
    exe = directory / "probe"
    src = directory / "probe.rs"

    domains = directory / "libbald_address_domains.rlib"
    subprocess.run(
        [
            "rustc",
            "--edition=2024",
            "--crate-name=bald_address_domains",
            "--crate-type=rlib",
            ROOT / "crates/bald-address-domains/src/lib.rs",
            "-o",
            domains,
        ],
        check=True,
    )

    def run(source):
        src.write_text("use bald_address_domains::FileOffset;\n" + source + PROBE)
        subprocess.run(
            [
                "rustc",
                "--edition=2024",
                "--extern",
                f"bald_address_domains={domains}",
                "-C",
                "overflow-checks=no",
                "-A",
                "unused",
                f"--emit=mir={mir},link={exe}",
                src,
            ],
            check=True,
        )
        code = emit(extract(mir), wrapper=False)
        actual = subprocess.check_output([exe], text=True, timeout=5).strip()
        return code, actual

    original, expected = run(core)
    check(original == emit(funcs, wrapper=False), "isolated slot writer differs from cargo")
    lean = [original, "open Relr", "set_option linter.unusedVariables false"]
    tests = []
    for i, (before, after) in enumerate(CASES):
        check(core.count(before) == 1, before)
        mutant, actual = run(core.replace(before, after))
        check(mutant != original and actual != expected, before)
        lean.append(mutant.replace("Relr.RustEmit.Mir", f"Mutation{i}").replace("import RelrStore", ""))
        tests.append(
            f"  unless observations Mutation{i}.checked Mutation{i}.write == {actual} do\n"
            f'    throw (IO.userError "writer mutant {i} disagrees with rustc")'
        )
    lean.append("""open Relr.Store
def observations {α : Type} (admit : Nat → Nat → Nat → Nat → Nat → Option α)
    (put : α → Nat → List Nat → Option (List Write)) : Option (List Nat) := do
  let table ← admit 1 32 8 2 33
  let log ← put table 33 [0x0102030405060708,17]
  return read (queue (fun _ => 189) log) 0 33
def main : IO Unit := do""")
    lean.append(
        f"  unless observations Relr.RustEmit.Mir.checked Relr.RustEmit.Mir.write == {expected} do\n"
        '    throw (IO.userError "writer baseline disagrees with rustc")'
    )
    driver = directory / "Controls.lean"
    driver.write_text("\n".join(lean + tests))
    subprocess.run(["lean", "--run", driver], check=True)
    print(f"RELR writer matched {len(CASES)} changed Rust executables with distinct observations")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    action = parser.add_mutually_exclusive_group(required=True)
    action.add_argument("--check", action="store_true")
    action.add_argument("--write", action="store_true")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="relr-emit-") as temp:
        directory = Path(temp)
        mir = directory / "cargo.mir"
        subprocess.run(
            [
                "cargo",
                "rustc",
                "--locked",
                "--lib",
                "-p",
                "bald-output-dyn-relocs",
                "--",
                "-C",
                "overflow-checks=no",
                f"--emit=mir={mir}",
            ],
            cwd=ROOT,
            check=True,
        )
        funcs = extract(mir)
        result = emit(funcs)
        if args.write:
            DEST.write_text(result)
        else:
            check(result == DEST.read_text(), "writer MIR changed, regenerate with --write and re-prove")
            controls(directory, funcs)


if __name__ == "__main__":
    main()
