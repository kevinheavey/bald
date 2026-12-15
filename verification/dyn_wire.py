"""Project the ELF relocation writer from rustc dev MIR and the production ABI table."""
import argparse
import hashlib
from pathlib import Path
import re
import subprocess
import tempfile

from link_probe import build_probe
from relr_encode_mir import ROOT, check, functions

HERE = Path(__file__).resolve().parent
DEST = HERE / "DynWireMir.lean"
# The normal MIR (first copy, before the duplicate CTFE graph for const fns).
PINS = {
    "elf-types": {
        "::is_32bit(": "3d1f94900a9ec2098f2d5d31",
        "::uses_rela(": "62984f7f4d209c65eaed9625",
        "::big_endian(": "5095be3afde7e14ef4556214",
        "::word_size(": "d58a7dbd203d3720b95f12ac"},
    "elf-abi": {
        "::sym(_1: &Rela)": "e36505487296ecdb47e1f610",
        "::rtype(_1: &Rela)": "625ac13a65f6c1c5d7dedda2",
        "fn elf32_u32(": "f8937fbf13dc7ede1aa8906c",
        "-> Result<Rel32,": "26558b467e36e11b596ec4ef",
        "-> Result<Rela32,": "2b76eaaf5e2b720f3ea540f4",
        "fn put_reloc32(": "710e8e6d59e8b05fe58baf51"},
    "output-plt": {
        "::jump_slot(": "0cc15742f55e259d5a9544ff",
        "::apply(_1: RelAddends": "2a1caf5a00b26b792f9e5cc4",
        "fn put_reloc(": "113f3493303656e8c54caf46",
        "fn put_reloc::{closure#0}": "0e0bc4646def485cc91fbc1e"},
    "output-dyn-records": {"::put(": "70aadb583383dc407bf68ea8"},
    "output-dyn": {"fn swap_tables(": "ee696f2215ba921a64f6a155",
                   "fn swap_tables::{closure#8}": "d56cc2473889f792666908e3",
                   "fn swap_tables::{closure#9}": "d56cc2473889f792666908e3"},
    "elf-byteorder": {"fn swap_records(": "0bac721bf4c525d005d35978",
                      "fn swap_words(": "ee8b23e11afb02cdad8c0b5a",
                      "fn words(": "ed1dc717678900c3405890be",
                      "fn flip(": "c6cdb29d3d83dbb48c045805"},
}


def load(tmp):
    out = {}
    for crate, pins in PINS.items():
        path = tmp / (crate + ".mir")
        subprocess.run(["cargo", "rustc", "--locked", "--lib", "-p", "bald-" + crate,
                        "--", "--emit=mir=" + str(path)], cwd=ROOT, check=True)
        text = path.read_text()
        for key, pin in pins.items():
            raw = next(s for s in re.findall(r"^fn [^\n]+? \{\n.*?^\}", text, re.M | re.S)
                       if key in s.splitlines()[0])
            g, = functions(raw).values()
            actual = hashlib.sha256(repr(g).encode()).hexdigest()[:24]
            check(pin == actual, f"changed {crate} {key} {actual}")
            out[key] = g
        if crate == "output-plt":
            for i in range(2):
                promotion = text.split(f"const put_reloc::promoted[{i}]: &Arch = {{")[1].split("\n}")[0]
                check("= X86;" in promotion, "REL addend architecture")
    return out


def dispatch(graph, discr):
    loc, pc = {}, 0
    for _ in range(len(graph)):
        for instr in graph[pc]:
            if instr == "return":
                return loc["_0"]
            if m := re.fullmatch(r"(_\d+) = (discriminant\(_1\)|const (?:true|false)|Not\(move _\d+\))", instr):
                lhs, expr = m.groups()
                loc[lhs] = (discr if expr.startswith("discriminant") else
                            1-loc[expr[9:-1]] if expr.startswith("Not") else int(expr == "const true"))
            elif m := re.fullmatch(r"switchInt\(move (_\d+)\) -> \[(.*)\]", instr):
                edges = dict(re.findall(r"(otherwise|\d+): bb(\d+)", m[2]))
                pc = int(edges.get(str(loc[m[1]]), edges["otherwise"]))
            elif m := re.fullmatch(r"goto -> bb(\d+)", instr):
                pc = int(m[1])
            else:
                raise ValueError(instr)
    raise ValueError("unexpected cycle")


def probe(tmp):
    src = (HERE / "dyn_parity_probe.rs").read_text()
    src = src.replace("        let flags =", '        print!("{} {} ", arch as usize, arch.reloc_entry_size());\n        let flags =')
    path = tmp / "config.rs"
    path.write_text(src)
    build_probe(path, tmp / "config", {"bald_elf_arch_dynamic", "bald_elf_types"})
    return subprocess.check_output([tmp / "config"], text=True).splitlines()


def generate(gs, lines):
    types = (ROOT / "crates/bald-elf-types/src/lib.rs").read_text()
    abi = (ROOT / "crates/bald-elf-abi/src/lib.rs").read_text()
    order = (ROOT / "crates/bald-elf-byteorder/src/lib.rs").read_text()
    def match(key, bb, pattern):
        m = re.search(pattern, "; ".join(gs[key][bb]))
        check(m, (key, bb, pattern))
        return int(m[1])
    def fields(name, w, addend):
        expected = [("r_offset", f"u{w}"), ("r_info", f"u{w}")]
        if addend:
            expected.append(("r_addend", f"i{w}"))
        body = abi.split("#[repr(C, packed)]\npub struct " + name + " {")[1].split("}")[0]
        check(re.findall(r"(r_\w+): ([iu]\d+)", body) == expected, name)
        part = order.split(f"pub const ELF{w}: Class = Class {{")[1].split("}")[0]
        check(("rela" if addend else "rel") + ": &[" +
              ", ".join([str(w//8)]*len(expected)) + "]" in part, "swap widths")
    fields("Rel32", 32, False)
    fields("Rela32", 32, True)
    fields("Rela", 64, True)
    rel, put = "-> Result<Rel32,", "fn put_reloc("
    s = match(rel, 1, r"Gt\(copy _2, const (\d+)_u32")
    k = match(rel, 5, r"Gt\(copy _5, const (\d+)_u32")
    small = match(rel, 14, r"Shl\(copy _2, const (\d+)_i32")
    high = match("::sym(_1: &Rela)", 1, r"Shr\(move _4, const (\d+)_i32")
    jump = match("::jump_slot(", 3, r"Shl\(move _8, const (\d+)_i32")
    low = match("-> Result<Rela32,", 4, r"impl i(\d+)>::MIN")
    top = match("-> Result<Rela32,", 6, r"impl u(\d+)>::MAX")
    mask = match("::rtype(_1: &Rela)", 0, r"impl u(\d+)>::MAX")
    sizes = [match(put, i, r"AddWithOverflow\(.*?const (\d+)_usize") for i in (7,26)]
    check(sizes[0] == match("::put(", 7, r"const (\d+)_usize"), "wide fast path")
    rela = match("fn put_reloc32(", 9, r"Ok\(const (\d+)_usize")
    extra = match(put, 41, r"MulWithOverflow\(const (\d+)_usize")
    pc, desc = [int(re.search(rf"pub const R_386_{n}: u32 = (\d+);", types)[1])
                for n in ("PC32", "TLS_DESC")]
    names, entries = [], []
    for line in lines:
        i, stride, name, *numbers = line.split()
        machine, width, be, flags, rel, *codes = map(int, numbers)
        little = dispatch(gs["::is_32bit("], int(i))
        big = dispatch(gs["::big_endian("], int(i))
        explicit = dispatch(gs["::uses_rela("], int(i))
        size = match("::word_size(", 2 if little else 3, r"const (\d+)_u64")
        check((size,big,1-explicit) == (width,be,rel), name)
        step = sizes[0] if not little else rela if explicit else sizes[1]
        check(int(stride) == step, f'relocation stride mismatch for {name}')
        target = [str(size), str(bool(big)).lower(), str(not explicit).lower(),
                  *map(str,codes[:4]), str(name not in ("Ppc64V1", "Sparc64")).lower()]
        names.append(name)
        entries.append(f"  | .{name} => ⟨{machine},{flags},⟨{','.join(target)}⟩,"
                       f"⟨{','.join(map(str,codes[4:]))}⟩,{step}⟩")
    check(len(set(names)) == len(lines) == 21, "architecture count")
    variants = types.split("pub enum Arch {")[1].split("}")[0]
    declared = re.findall(r"^    (\w+),", variants, re.M)
    check(set(names) == set(declared), "uncovered Arch variant")
    for line in lines:
        discr, _, name, *_ = line.split()
        check(declared[int(discr)] == name, f"discriminant mismatch for {name}")
    rows = "\n".join(entries)
    return f"""-- Generated by verification/dyn_wire.py from the production Rust MIR.
import DynParityProof
import DynWriter

namespace Relr.Dynamic.Wire

inductive Arch where
  | {' | '.join(names)}
  deriving DecidableEq, Repr

def all : List Arch := [{','.join('.'+n for n in names)}]

structure Layout where
  machine : Nat
  flags : Nat
  t : Abi.Target
  codes : Parity.Codes
  step : Nat

def layout : Arch → Layout
{rows}

structure Record where
  site : Nat
  info : Nat
  addend : Int
  deriving Repr

inductive Issue where
  | symbol | kind | offset | addend | capacity | cursor
  deriving DecidableEq, Repr

namespace Mir

def sym (r : Record) := r.info / 2^{high}
def kind (r : Record) := r.info % 2^{mask}

def jumpSlot (a : Arch) (site symbol : Nat) (addend : Int) : Record :=
  ⟨site,symbol <<< {jump} ||| (layout a).t.jump,addend⟩

def issue (t : Abi.Target) (r : Record) : Option Issue :=
  if t.width != 4 then none
  else if sym r > {s} then some .symbol
  else if kind r > {k} then some .kind
  else if r.site ≥ 2^32 then some .offset
  else if !t.rel && !(decide (-(2^({low}-1)) ≤ r.addend ∧ r.addend ≤ 2^{top}-1)) then some .addend
  else none

def words (t : Abi.Target) (r : Record) :=
  if t.width != 4 then [r.site,r.info,(r.addend % 2^64).toNat]
  else
    let i := sym r <<< {small} ||| kind r
    if t.rel then [r.site,i] else [r.site,i,(r.addend % 2^32).toNat]

def delayed (a : Arch) (r : Record) (mapped : Option Nat) : Option (Nat × Nat) :=
  if (layout a).t.rel && (r.addend != 0 || a == .X86 && kind r == {pc}) then
    mapped.map fun p => (p + {extra} * (if a == .X86 && kind r == {desc} then 1 else 0),
      (r.addend % 2^32).toNat)
  else none

end Mir
end Relr.Dynamic.Wire
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--replay", action="store_true")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as folder:
        tmp = Path(folder)
        result = generate(load(tmp), probe(tmp))
        if args.write:
            DEST.write_text(result)
        check(DEST.read_text() == result, "stale DynWireMir.lean")
        print("Checked Rust dynamic ELF record writers and 21 target layouts")
        if args.replay:
            build_probe(HERE / "dyn_wire_probe.rs", tmp / "wire",
                        {"bald_elf_abi", "bald_elf_types", "bald_output_plt",
                         "bald_elf_byteorder", "bald_par"})
            trace = subprocess.check_output([tmp / "wire"], text=True)
            (tmp / "trace").write_text(trace)
            subprocess.run(["lean", "-DwarningAsError=true", "--run", HERE / "DynWireReplay.lean",
                            tmp / "trace"], check=True)


if __name__ == "__main__":
    main()
