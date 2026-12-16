"""Extract the x86-64 TLS envelope, static offset and PT_TLS writer from dev MIR."""
import argparse
import copy
import hashlib
from pathlib import Path
import re
import subprocess
import tempfile

from dyn_flow import walk
from dyn_writer import declarations, graphs
from relr_encode_mir import ROOT, check

DEST = Path(__file__).with_name("DynTlsLayoutMir.lean")
LAYOUT = "tls_layout_in"
HEADER = "write_elf_headers::{closure#13}"
PINS = {
    LAYOUT: "07953dbf7b5e3fb4bc80e53d",
    LAYOUT + "::{closure#0}": "9b0b3d9a7bc3c6f696686e99",
    "has_tls_sections_in": "4a4edb5639d0cbbcff25836b",
    "has_tls_sections_in::{closure#0}": "f74a89b92ad2ae04d095b793",
    "has_tls_sections_in::{closure#1}": "e30c98600ad4d35778eff0d3",
    "tls_file_size": "c9777c392b42a62fe8032d68",
    "tls_file_size::{closure#0}": "e2bda0ff53899024c551f652",
    "tls_file_size::{closure#1}": "814b70e78d47bb1a7c5fb12c",
    "tls_file_size::{closure#2}": "470b0b3fd0d00238b3ea908c",
    "tls_file_size::{closure#3}": "1afff958832866227ecfcdbe",
    "align_up_pow2": "47dab04e96bc59017926ef65",
    HEADER: "55cc364c128bd8459c4ff8e7",
    "apply_offset": "a119375c123f4b80af2e5f43",
    "local_offset": "9325036fca2ac9751719f0e7",
    "tls_bias": "e1ea29eae46993b2181e57d8",
}


def load(work):
    result = {}
    for crate in ("layout-segments", "output-patch", "arithmetic", "output-apply-x86-64"):
        path = work / (crate + ".mir")
        subprocess.run(["cargo", "rustc", "--locked", "--lib", "-p", "bald-"+crate,
                        "--", "--emit=mir="+str(path)], cwd=ROOT, check=True)
        for m in re.finditer(r"^fn ([^\n(]+)\(.*?^}", path.read_text(), re.M | re.S):
            if m[1] in PINS:
                g = next(iter(graphs(m[0]).values()))
                # Skip the second (CTFE) body for const functions.
                if m[1] == "align_up_pow2" and "StorageLive" in g[0][0]:
                    continue
                check(m[1] not in result, m[1])
                result[m[1]] = g
    return result


def guard(gs):
    for name, pin in PINS.items():
        actual = hashlib.sha256(repr(gs[name]).encode()).hexdigest()[:24]
        check(actual == pin, f"review changed MIR {name}: {actual}")
    types = (ROOT / "crates/bald-elf-types/src/lib.rs").read_text()
    check("pub enum Arch {\n    X86_64," in types, "Arch::X86_64 discriminant")
    merge = (ROOT / "crates/bald-layout-merge-types/src/lib.rs").read_text()
    check("pub const SHT_NOBITS: u32 = 8;" in types, "section type")
    offset = (ROOT / "crates/bald-output-apply-x86-64/src/tls.rs").read_text()
    check(re.search(r"enum OffsetKind \{\s+Tp32,\s+Tp64,\s+Dtp32,\s+Dtp64,", offset),
          "OffsetKind discriminants")
    for crate, item, fields in [
            ("output-apply-x86-64", "ApplyInput", {3:"layout", 11:"symbol", 12:"addend",
                                                 14:"thread_pointer", 15:"dynamic_thread_pointer"}),
            ("output-apply-types", "RelocationLayout", {20:"shared", 33:"lld"})]:
        src = (ROOT / f"crates/bald-{crate}/src/lib.rs").read_text()
        decl = re.search(rf"pub struct {item}<[^>]+> \{{(.*?)\n\}}", src, re.S)[1]
        names = re.findall(r"^    (?:pub )?(\w+):", decl, re.M)
        check(all(names[i] == key for i, key in fields.items()), item)
    check("pub fn is_nobits(&self) -> bool {\n        self.sh_type == SHT_NOBITS\n    }" in merge,
          "OutputSection::is_nobits")


SEC = [k for k, _ in declarations("layout-merge-types", "OutputSection")]
TLS = [k for k, _ in declarations("layout-types", "TlsInfo")]
FIELDS = ["vaddr", "paddr", "offset", "align", "fileEnd", "memEnd"]
TYPES = (ROOT / "crates/bald-elf-types/src/lib.rs").read_text()


def operand(expr, env):
    expr = re.sub(r"^(?:copy|move) ", "", expr)
    if expr in env:
        return env[expr]
    if m := re.fullmatch(r"const (\d+)_[iu]64", expr):
        return m[1]
    if m := re.fullmatch(r"const bald_elf_types::(\w+)", expr):
        c = re.search(rf"pub const {m[1]}: u\d+ = (\d+)(?: << (\d+))?;", TYPES)
        return str(int(c[1]) << int(c[2] or 0))
    if m := re.fullmatch(r"\(\(\*_\d+\)\.(\d+): .+\)", expr):
        return "s."+SEC[int(m[1])]
    if m := re.fullmatch(r"\((_\d+)\.0: u64\)", expr):
        return env[m[1]]
    if m := re.fullmatch(r"((?:\w+::)*\w+|<u64 as Ord>::\w+|core::num::<impl [iu]64>::\w+)\((.*)\)", expr):
        op = m[1].split("::")[-1]
        args = [operand(a, env) for a in m[2].split(", ")]
        if op == "get":
            return args[0]
        if op == "Not":
            return f"((limit - 1) ^^^ {args[0]})"
        a, b = args
        if op == "wrapping_sub":
            return f"(({a} + limit - {b}) % limit)"
        if op == "wrapping_add":
            return f"(({a} + {b}) % limit)"
        if op in ("max", "min", "align_up_pow2"):
            name = "roundUp" if op == "align_up_pow2" else op
            return f"({name} {a} {b})"
        sym = {"Lt": "<", "Ge": "≥", "BitAnd": "&&&", "AddWithOverflow": "+",
               "SubWithOverflow": "-", "saturating_sub": "-", "Ne": "!="}[op]
        return f"({a} {sym} {b})"
    if expr in ("const true", "const false"):
        return expr[6:]
    raise ValueError((expr, env))


def execute(g, blocks, env):
    """Evaluate the scalar definitions on a normal path between iterator cuts."""
    env = env.copy()
    for pc in blocks:
        for line in g[pc]:
            if " = " not in line:
                continue
            lhs, rhs = line.split(" = ", 1)
            rhs = rhs.split(" -> ")[0]
            if rhs.startswith(("copy (*", "copy ((", "move (", "copy (_", "const ", "move _", "copy _",
                               "FileOffset::get", "Lma::get", "Lt(", "Ge(", "AddWith", "SubWith",
                               "BitAnd(", "Not(", "<u64 as Ord>", "core::num::<impl", "align_up_pow2")):
                if "as Some" not in rhs:
                    env[lhs] = operand(rhs, env)
    return env


def select(g, facts, start=0):
    """Translate every branch in a closure, including short-circuit paths."""
    def visit(pc, env):
        env = env.copy()
        for s in g[pc]:
            if " = " in s:
                lhs, rhs = s.split(" = ", 1)
                if lhs in facts and not rhs.startswith("const "):
                    env[lhs] = facts[lhs]
                elif not rhs.startswith(("no_retag", "(copy ")):
                    env[lhs] = operand(rhs.split(" -> ")[0], env)
        last = g[pc][-1]
        if last == "return":
            return env["_0"]
        if m := re.fullmatch(r"switchInt\(move (_\d+)\) -> \[0: bb(\d+), otherwise: bb(\d+)\]", last):
            return f"(if {env[m[1]]} then {visit(int(m[3]),env)} else {visit(int(m[2]),env)})"
        return visit(int(re.search(r"(?:return: |goto -> )bb(\d+)", last)[1]), env)
    return visit(start, {"_inputs": "s.inputs"})


def aggregate(g, name, env):
    [body] = [s for bb in g.values() for s in bb if f" = {name} {{" in s]
    return {key: operand(v, env) for key, v in
            (e.split(": ") for e in body.split(" { ")[1][:-2].split(", "))}


def generate(gs):
    g = gs[LAYOUT]
    # Each HostedInputs::any result is a projection of the section's input bit.
    def closure(name, facts):
        body = copy.deepcopy(gs[name])
        for bb in body.values():
            for n, s in enumerate(bb):
                if "HostedInputs::any" in s:
                    bb[n] = re.sub(r"= .* ->", "= copy _inputs ->", s)
        return select(body, facts)
    choose = closure(LAYOUT+"::{closure#0}", {"_8":"lld", "_9":"s.inputs"})
    present = closure("has_tls_sections_in::{closure#0}", {"_5":"s.inputs", "_7":"s.nobits",
                                                           "_8":"lld", "_9":"lld"})
    reserve = select(gs["has_tls_sections_in::{closure#1}"], {"_0":"(present lld s)"})
    init = execute(g, [4,6,7], {})
    fields = aggregate(g, "TlsInfo", init)
    fields.update(fileEnd=init["_20"], memEnd=init["_21"])
    init = ", ".join(fields[k] for k in FIELDS)
    keys = {k:f"(_14.{i}: u64)" for i,k in enumerate(TLS)}
    keys.update(fileEnd="_20",memEnd="_21")
    env = {keys[k]:"a."+k for k in FIELDS}
    lo = execute(g, [14,16,17,18], env)
    hi = execute(g, [19,20,21,22,24,25,26], env)
    row = [f"if {lo['_31']} then {lo[keys[k]]} else {env[keys[k]]}" for k in FIELDS[:3]]
    row += [hi[keys["align"]],f"if s.nobits then a.fileEnd else {hi['_20']}",hi["_21"]]
    step = ",\n    ".join(row)
    finish = execute(g,[15,27,28],env)
    result = ", ".join(finish[keys[k]] for k in TLS)
    x86 = int(re.search(r"\[0: bb(\d+)",g[32][-1])[1])
    tp = execute(g,[x86,40],{keys[k]:"h."+k for k in TLS})["_71"]
    aligned = execute(gs["align_up_pow2"],[3,4,5,6],{"_1":"x","_2":"n"})["_0"]
    phdr = gs[HEADER]
    values = aggregate(phdr,"Phdr",execute(phdr,[0],{f"(_2.{i}: u64)":"h."+k for i,k in enumerate(TLS)}))
    bytes_ = " ++\n    ".join("octets "+str(int(t[1:])//8)+" "+values[k]
                                 for k,t in declarations("elf-abi","Phdr",True))
    script = select(gs["tls_file_size::{closure#2}"], {"_3":"s.nobits","_11":"lo","_13":"hi"})
    clip = execute(gs["tls_file_size::{closure#3}"],[0,1,2,3,4],{"(*_12)":"hi"})["_0"]
    apply = gs["apply_offset"]
    check("0: bb3, 1: bb3, 2: bb2, 3: bb2" in apply[0][-1], "TP/DTP offset dispatch")
    base = walk(apply, 2, {11:"tp", 12:"weakBase"}, {2:"lld", 6:"shared", 10:"executable"})
    sizes = [walk(apply, 16, {17:"8", 18:"4", 19:"4"}, {16:i}) for i in range(4)]
    delta = execute(apply,[4,5],{"_12":"tlsSymbol","_6":"addend","_7":"tp"})["_9"]
    dtp = execute(apply,[14,15],{"_5":"symbol","_6":"addend","_13":"base"})["_9"]
    bias = execute(gs["tls_bias"],[1],{"(_1.12: i64)":"addend"})["_0"]
    local = execute(gs["local_offset"],[1,3],{"(_1.14: i64)":"tp","_3":"tlsSymbol","_5":bias})["_0"]
    return f"""-- Generated by verification/dyn_tls_layout.py from Bald dev MIR.
import RelrCodec

namespace Relr.Dynamic.TlsLayout.Mir

def limit := 2^64

structure Section where
  flags : Nat
  addr : Nat
  lma : Nat
  offset : Nat
  size : Nat
  align : Nat
  nobits : Bool
  inputs : Bool
  deriving Repr, DecidableEq

structure Acc where
  vaddr : Nat
  paddr : Nat
  offset : Nat
  align : Nat
  fileEnd : Nat
  memEnd : Nat

structure Header where
  vaddr : Nat
  paddr : Nat
  offset : Nat
  filesz : Nat
  memsz : Nat
  align : Nat
  deriving Repr, DecidableEq

def chosen (lld : Bool) (s : Section) : Bool :=
  {choose}

def present (lld : Bool) (s : Section) : Bool :=
  {present}

def reserves (lld : Bool) (s : Section) : Bool :=
  {reserve}

def initial (s : Section) : Acc := ⟨{init}⟩

def advance (a : Acc) (s : Section) : Acc :=
  ⟨{step}⟩

def finish (a : Acc) : Header := ⟨{result}⟩

def layout (lld : Bool) (xs : List Section) : Option Header :=
  match xs.filter (chosen lld) with
  | [] => none
  | s::ss => some (finish ((s::ss).foldl advance (initial s)))

def roundUp (x n : Nat) := {aligned}
def threadPointer (h : Header) := {tp}

def programHeader (h : Header) : List Nat :=
  {bytes_}

def includeFile (lo hi : Nat) (s : Section) : Bool :=
  {script}

def clippedEnd (hi : Nat) (s : Section) := {clip}

def scriptSize (lo hi start : Nat) (throughLast : List Section) :=
  ((throughLast.filter (includeFile lo hi)).map (clippedEnd hi)).foldl max start - start

def dtpBase (lld shared executable : Bool) (tp weakBase : Nat) :=
  {base}

def widths : List Nat := [{", ".join(sizes)}]

def tpOff (tlsSymbol addend tp : Nat) := {delta}
def dtpOff (symbol addend base : Nat) := {dtp}
def relaxedLld (tlsSymbol addend tp : Nat) := {local}

end Relr.Dynamic.TlsLayout.Mir
"""


def native(linker, work):
    code = """
.text
.globl _start
_start:
.long x@DTPOFF+1
.quad x@DTPOFF+2
.data
.quad x@TPOFF-1
.long x@TPOFF+3
.quad x@DTPOFF+4
.long x@DTPOFF-2
"""
    tdata = """
.section .tdata,"awT",@progbits
.balign {align}
.quad 19
.globl x
x: .quad 0x9988
"""
    tbss = """
.section .tbss,"awT",@nobits
.balign {align}
{label}
.zero 23
"""
    files = []
    for i, (init, zero) in enumerate([(0,0), (0,64), (8,0), (1,1), (16,64), (256,8),
                                      (16,4096), (16,128)]):
        source = code if init or zero else ".text\n.globl _start\n_start: nop\n"
        if init:
            source += tdata.format(align=init)
        if zero:
            source += tbss.format(align=zero, label="" if init else ".zero 8\n.globl x\nx:")
        obj = work / "fixture.o"
        subprocess.run(["as", "--64", "-o", obj], text=True, input=source, check=True)
        options = []
        if i == 7:
            script = work / "tls.ld"
            script.write_text("""SECTIONS {
              . = 0x401000;
              .text : { *(.text) }
              . = 0x405010;
              .tdata : { *(.tdata) }
              .tbss : { *(.tbss) }
              .data : { *(.data) }
            }
""")
            options = ["-T", script]
        for mode in ("ld.lld", "ld.bfd"):
            out = work / f"{mode}-{i}"
            subprocess.run([linker, "--flavor", mode, "-static", "-o", out, obj, *options],
                           check=True)
            files.append(out)
    subprocess.run(["lean", "-DwarningAsError=true", "--run", "verification/DynTlsLayoutReplay.lean",
                    *files], cwd=ROOT, check=True)


def verify(gs, write):
    guard(gs)
    output = generate(gs)
    if write:
        DEST.write_text(output)
    else:
        check(DEST.read_text() == output, f"stale {DEST.name}")
    controls = [
        (LAYOUT, 14, "Lt(", "Ge("),
        (LAYOUT, 19, ">::max(", ">::min("),
        (LAYOUT, 40, "_14.5:", "_14.4:"),
        (HEADER, 0, "p_filesz: move _6", "p_filesz: move _7"),
        ("apply_offset", 10, "0: bb12, otherwise: bb11", "0: bb11, otherwise: bb12"),
        ("tls_file_size::{closure#2}", 2, "const 0_u64", "const 1_u64"),
        ("tls_bias", 1, "const 4_i64", "const 8_i64"),
        ("tls_file_size::{closure#3}", 2, ">::min(", ">::max("),
        ("align_up_pow2", 3, "const 1_u64", "const 2_u64"),
    ]
    for name, pc, old, new in controls:
        bad = copy.deepcopy(gs)
        bad[name][pc] = [line.replace(old, new) for line in bad[name][pc]]
        check(generate(bad) != output, f"translation ignored {name} bb{pc}")
        try:
            guard(bad)
        except ValueError:
            continue
        raise AssertionError((name, pc))
    print(f"Checked {len(PINS)} TLS MIR graphs and {len(controls)} drift controls")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--linker", type=Path)
    mode.add_argument("--check", action="store_true")
    mode.add_argument("--write", action="store_true")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        if args.linker:
            native(args.linker.resolve(), Path(tmp))
        else:
            verify(load(Path(tmp)), args.write)
