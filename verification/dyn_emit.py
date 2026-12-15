"""Extract the successful ELF64 x86 relocation constructors and hook tags.

The numbered locals below are cut points in rustc's dev MIR. Values entering
each cut are layout and resolution inputs. Pinned graphs cover the complete
normal blocks (including branches outside the translated expressions).
"""
import argparse
import hashlib
import json
from pathlib import Path
import re
import struct
import subprocess
import tempfile

from dyn_writer import graphs, declarations
from relr_encode_mir import ROOT, check

DEST = Path(__file__).with_name("DynEmitMir.lean")
PINS = {
    "plt::write_x86_64": "78e26c28013b8defa8222934",
    "write_x86_64_ibt": "91fc9cdf43bf53feb462b8df",
    "push": "88a5bdf5ebf46b9d9c1cbe4d",
    "table::write": "b0ff8d1f72c46bf790830678",
    "put": "70aadb583383dc407bf68ea8",
    "write_impl": "ba8e06480c70a860417a02eb",
    "symbolic_tpoff": "3c4bd58d2022d62864710ced",
    "write_iplt": "30c15c8f451441784c7b35e1",
    "write_dynamic_impl": "36d6ce781ab17dba7728f789",
    "write_imports_and_ifuncs": "5fae9b3ba115e17c3c6e3be3",
    "write_imports_and_ifuncs::{closure#1}": "d420b4e483458e22319152b3",
    "write_ifunc_records": "34921b4f905b689e16757be8",
    "jump_slot": "0cc15742f55e259d5a9544ff",
}


def load(tmp):
    result = {}
    for crate in ("dyn-tables", "dyn-records", "dyn-relocs", "plt"):
        path = tmp / (crate + ".mir")
        subprocess.run(["cargo", "rustc", "--locked", "--lib", "-p",
                        "bald-output-" + crate, "--", "--emit=mir=" + str(path)],
                       cwd=ROOT, check=True)
        for name, graph in graphs(path.read_text()).items():
            if name.startswith("context::<impl ") and name.endswith("::put"):
                name = "put"
            if name.endswith("::jump_slot"):
                name = "jump_slot"
            if name in PINS:
                check(name not in result, name)
                result[name] = graph
    return result


def guard(gs):
    for name, pin in PINS.items():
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


def generate(gs):
    rows = []

    def arm(pattern, body, index):
        rows.append(f"  | .{pattern} => {body.row(index)}")

    copy = gs["write_imports_and_ifuncs::{closure#1}"]
    arm("copy site sym", Slice(copy, {2: "site", 3: "sym"}), 0)
    for name, i, inputs, branches in [
        ("write_iplt", 44, {46: "got", 42: "i", 43: "resolver"}, {14: 18}),
        ("write_ifunc_records", 28, {30: "got", 23: "i", 24: "resolver"}, {13: 6}),
    ]:
        branch = "iplt" if i == 44 else "ifunc"
        arm(branch + " got i resolver", Slice(gs[name], inputs, branches), i)
    arm("indirect got slot resolver", Slice(gs["write_ifunc_records"],
        {90: "got", 62: "slot", 99: "resolver"}, {92: 57}), 88)
    arm("relative site resolver", Slice(gs["write_dynamic_impl"],
        {177: "site", 178: "resolver"}, {180: 117}), 179)
    arm("tpWord site a", Slice(gs["write_dynamic_impl"], {152: "site", 153: "a"}), 154)

    def stride(name, local):
        return re.search(r"const (\d+)_\w+\)", definition(gs[name], local))[1]

    step = stride("put", 16)
    width = stride("put", 13)
    for name, call, idx, got, plt, add, blocks, mul, end in [
        ("plt::write_x86_64", 158, 75, 86, 78, 157, (67, 66), 168, 173),
        ("write_x86_64_ibt", 161, 82, 93, 86, 158, (71, 70), 171, 176),
    ]:
        check(stride(name, mul) == step and stride(name, end) == width, name)
        args = definition(gs[name], call).split("::jump_slot(")[1][:-1].split(", ")
        for marked, block in enumerate(blocks):
            body = Slice(gs[name], {idx: "i", got: "got", plt: "plt"}, {add: block})
            jump = Slice(gs["jump_slot"], {10: "sym", 4: body.expr(args[3]), 5: body.expr(args[4])})
            variant = "ibt" if "ibt" in name else "jump"
            arm(variant + ("Marked got i sym plt" if marked else " got i sym"), jump, 0)

    def slot(name, local, idx, offset, plt):
        graph = gs[name]
        body = Slice(graph, {idx: "i", offset: "got", plt: "plt"})
        call = definition(graph, local)
        at, value = re.search(r"put_at::<u64>\(copy _1, move _(\d+), (move _\d+)\)", call).groups()
        def previous(i, expr):
            return int(re.fullmatch(expr, definition(graph, i))[1])
        getter = previous(int(at), r"move _(\d+) as usize \(IntToInt\)")
        addition = previous(getter, r"FileOffset::get\(move _(\d+)\)")
        base, delta = re.search(r"::add\(move _(\d+), move _(\d+)\)", definition(graph, addition)).groups()
        return f"({body.local(int(base))} + {body.local(int(delta))}, {body.expr(value)})"

    tls = gs["write_impl"]
    def got(inputs=None, desc=124):
        return Slice(tls, {33: "got", 29: "slot", 21: "base", **(inputs or {})},
                     {48: 47, 79: 62, 181: desc, 200: 133})

    arm("tp got slot sym a", got({54: "sym", 36: "a"}), 58)
    arm("tpLocal got slot v base a", got({78: "v", 36: "a"}), 72)
    arm("dtp got slot sym a", got({93: "sym", 84: "a"}), 97)
    arm("moduleId got slot sym", got({115: "sym"}), 119)
    arm("moduleOff got slot sym", got({115: "sym"}), 131)
    arm("own got slot", got(), 156)
    arm("ld got slot", got(), 168)
    arm("desc got slot sym", got({185: "sym"}), 198)
    arm("descLocal got slot v base", got({193: "v"}, 126), 198)
    check(stride("symbolic_tpoff", 15) == step, "fast TLS length")
    check(f"as_chunks_mut::<{width}>" in definition(gs["symbolic_tpoff"], 39), "fast TLS stride")
    arm("fast got slot sym", Slice(gs["symbolic_tpoff"],
        {7: "got", 45: "slot", 58: "sym", 8: got().local(16)}), 51)

    def tag(local):
        t = definition(gs["table::write"], local)
        k, v = re.search(r"bald_elf_types::(DT_\w+), move _(\d+)\)", t).groups()
        arg = definition(gs["table::write"], int(v))
        if arg.startswith("SymbolValue::resolved_value"):
            value = "x"
        else:
            idx = int(re.fullmatch(r"copy \(\(\*_\d+\)\.(\d+): u64\)", arg)[1])
            field = declarations("layout-merge-types", "OutputSection")[idx][0]
            value = {"addr": "x.1", "size": "x.2"}[field]
        return f"({constant(k)}, {value})"

    dyn = pod(gs["push"], 5, "Dyn", {"copy _2": "d.1", "copy _3": "d.2"}.__getitem__)
    return f"""-- Generated from production dev MIR by verification/dyn_emit.py.
import DynWriterMir

namespace Relr.Dynamic.Emit

inductive Request where
  | copy (site sym : Nat)
  | iplt (got i resolver : Nat)
  | ifunc (got i resolver : Nat)
  | indirect (got slot resolver : Nat)
  | relative (site resolver : Nat)
  | tpWord (site a : Nat)
  | jump (got i sym : Nat)
  | jumpMarked (got i sym plt : Nat)
  | ibt (got i sym : Nat)
  | ibtMarked (got i sym plt : Nat)
  | tp (got slot sym a : Nat)
  | tpLocal (got slot v base a : Nat)
  | dtp (got slot sym a : Nat)
  | moduleId (got slot sym : Nat)
  | moduleOff (got slot sym : Nat)
  | own (got slot : Nat)
  | ld (got slot : Nat)
  | desc (got slot sym : Nat)
  | descLocal (got slot v base : Nat)
  | fast (got slot sym : Nat)

structure Hooks where
  init : Option Nat
  fini : Option Nat
  pre : Option (Nat × Nat)
  ctors : Option (Nat × Nat)
  dtors : Option (Nat × Nat)

namespace Mir

def fields : Request → List Nat
{chr(10).join(rows)}

def stores (p : Nat) : List Request → List Writer.Copy
  | [] => []
  | x :: xs =>
    ⟨p, p+{width}, serialize 8 false (fields x)⟩ :: stores (p+{step}) xs

def gotWord (got plt i : Nat) : Bool → Nat × Nat
  | false => {slot("plt::write_x86_64",145,75,149,78)}
  | true => {slot("write_x86_64_ibt",147,82,151,157)}

def hooks (h : Hooks) : List (Nat × Nat) :=
  (h.init.toList.map fun x => {tag(149)}) ++
  (h.fini.toList.map fun x => {tag(156)}) ++
  (h.pre.toList.bind fun x => [{tag(163)}, {tag(169)}]) ++
  (h.ctors.toList.bind fun x => [{tag(177)}, {tag(183)}]) ++
  (h.dtors.toList.bind fun x => [{tag(191)}, {tag(197)}])

def dynamic (ds : List (Nat × Nat)) :=
  serialize 8 false (ds.bind fun d => [{', '.join(dyn)}])

end Mir
end Relr.Dynamic.Emit
"""


def mutations(gs, source):
    changes = [
        ("write_imports_and_ifuncs::{closure#1}", "r_copy(", "r_glob_dat("),
        ("write_iplt", "r_addend: move _55", "r_addend: const 0_i64"),
        ("write_ifunc_records", "r_addend: move _98", "r_addend: const 0_i64"),
        ("write_dynamic_impl", "r_irelative(", "r_relative("),
        ("jump_slot", "Shl(move _8, const 32_i32)", "Shl(move _8, const 31_i32)"),
        ("plt::write_x86_64", "_90 = AddWithOverflow(const 3", "_90 = AddWithOverflow(const 2"),
        ("write_x86_64_ibt", "_160 = AddWithOverflow(copy _159, const 4",
          "_160 = AddWithOverflow(copy _159, const 8"),
        ("plt::write_x86_64", "AddWithOverflow(copy _77, const 6_u64)", "AddWithOverflow(copy _77, const 5_u64)"),
        ("write_x86_64_ibt", "_155 = AddWithOverflow(const 3", "_155 = AddWithOverflow(const 2"),
        ("write_impl", "r_tpoff64(move _51)", "r_dtpoff(move _51)"),
        ("write_impl", "r_dtpoff(move _144)", "r_dtpmod(move _144)"),
        ("write_impl", "r_dtpmod(move _112)", "r_dtpoff(move _112)"),
        ("write_impl", "r_tlsdesc(", "r_tpoff64("),
        ("write_impl", "wrapping_sub(move _193", "wrapping_add(move _193"),
        ("write_impl", "r_addend: copy _36", "r_addend: const 0_i64"),
        ("write_impl", "AddWithOverflow(copy _32, copy _133)", "AddWithOverflow(copy _32, const 4_u64)"),
        ("symbolic_tpoff", "Shl(move _56, const 32_i32)", "Shl(move _56, const 24_i32)"),
        ("put", "_13 = AddWithOverflow(copy _12, const 24", "_13 = AddWithOverflow(copy _12, const 16"),
        ("table::write", "bald_elf_types::DT_PREINIT_ARRAY,", "bald_elf_types::DT_INIT_ARRAY,"),
        ("table::write", "_185 = copy ((*_186).5", "_185 = copy ((*_186).7"),
        ("table::write", "bald_elf_types::DT_FINI,", "bald_elf_types::DT_INIT,"),
    ]
    for name, old, new in changes:
        graph = gs[name]
        check(repr(graph).count(old) == 1, old)
        mutant = {**gs, name: {i: [s.replace(old, new) for s in bb] for i, bb in graph.items()}}
        if name == "put":
            try:
                generate(mutant)
            except ValueError as err:
                check(str(err) == "plt::write_x86_64", str(err))
            else:
                raise ValueError("store width escaped PLT cross-check")
        else:
            check(generate(mutant) != source, f"projection missed {old}")
        try:
            guard(mutant)
        except ValueError:
            continue
        raise ValueError(f"guard missed {old}")
    print(f"Rejected {len(changes)} relocation and lifecycle MIR mutations")


def native(linker, tmp):
    """Supply independent sites and IDs from section and symbol tables."""
    from dyn_ifunc import sections
    from dyn_mixed import PROVIDER, CONSUMER, LOADER

    extra = """
.section .preinit_array,"aw",@preinit_array
.balign 8
.quad init
.text
.global _init, _fini
_init: ret
_fini: ret
.type localfn,@gnu_indirect_function
resolver:
localfn: lea _init(%rip),%rax
ret
.data
.quad localfn
"""
    for obj, source in (("provider.o", PROVIDER), ("consumer.o", CONSUMER + extra)):
        subprocess.run(["as", "--64", "-o", obj], cwd=tmp, input=source, text=True, check=True)
    subprocess.run([linker, "-shared", "-soname", "provider.so", "-o", "provider.so", "provider.o"],
                   cwd=tmp, check=True)
    subprocess.run([linker, "-z", "lazy", "--dynamic-linker", LOADER,
                    "-o", "consumer", "consumer.o", "provider.so"], cwd=tmp, check=True)
    image = tmp / "consumer"
    sec, raw = sections(image), image.read_bytes()

    def symbols(table):
        _, start, size = sec[table]
        strings = sec[".dynstr" if table == ".dynsym" else ".strtab"][1]
        result = {}
        for i, p in enumerate(range(start, start + size, 24)):
            name, value = struct.unpack_from("<I4xQ", raw, p)
            n = strings + name
            result[raw[n:raw.index(0, n)].decode()] = (i, value)
        return result

    dyn, syms = symbols(".dynsym"), symbols(".symtab")
    args = [sec[".got"][0], dyn["tlsitem"][0], dyn["item"][1], dyn["item"][0],
            sec[".igot"][0], syms["resolver"][1], sec[".got.plt"][0], dyn["choose"][0], sec[".plt"][0],
            syms["_init"][1], syms["_fini"][1]]
    for array in (".preinit_array", ".init_array", ".fini_array"):
        addr, _, size = sec[array]
        args.extend([addr, size])
    output = subprocess.check_output(
        ["lean", "-DwarningAsError=true", "--run", "verification/DynEmitReplay.lean",
         *map(str, args)], cwd=ROOT, text=True)
    expected = bytes(json.loads(output))

    def payload(section):
        _, p, n = sec[section]
        return raw[p:p+n]

    directory = payload(".dynamic")
    hooks = b"".join(directory[i:i+16] for i in range(0, len(directory), 16)
                     if struct.unpack_from("<Q", directory, i)[0] in (12, 13, 32, 33, 25, 27, 26, 28))
    actual = payload(".rela.dyn") + payload(".rela.plt") + payload(".got.plt")[24:32] + hooks
    check(len(actual) == 232 and actual == expected, "Bald and Lean disagree on relocation or hook bytes")
    print("Verified four Bald RELA records, a lazy slot and eight lifecycle entries against generated Lean")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--linker", type=Path)
    args = parser.parse_args()
    if args.linker:
        with tempfile.TemporaryDirectory() as tmp:
            native(args.linker.resolve(), Path(tmp))
        if not args.check:
            return
    with tempfile.TemporaryDirectory() as tmp:
        gs = load(Path(tmp))
    guard(gs)
    source = generate(gs)
    if args.check:
        check(DEST.read_text() == source, f"stale {DEST}")
        mutations(gs, source)
    else:
        DEST.write_text(source)


if __name__ == "__main__":
    main()
