"""Extract and compare Bald's fully backed x86-64 PLT writer branches."""
import argparse
import hashlib
from pathlib import Path
import re
import subprocess
import tempfile

from dyn_emit import Slice, constant, definition, pod
from dyn_ifunc import sections
from dyn_writer import ROOT, check, declarations, graphs

DEST = Path(__file__).with_name("DynPltX86Mir.lean")
CLASSIC = "plt::write_x86_64"
SPLIT = "split_ibt::write_x86_64"
PINS = {CLASSIC: "78e26c28013b8defa8222934",
        SPLIT: "d1b258c9c9c4deff62d5dff4",
        "check_x86_64_reach": "d546ceaef14ba87df04c8a77"}


class Writer(Slice):
    """Project successful arithmetic and fixed layout fields in each writer."""
    def __init__(self, g, split):
        self.sections = {5: "bound", 6: "plt", 7: "got", 8: "rel"} if split else {
            3: "plt", 4: "got", 5: "rel"}
        super().__init__(g, {51: "i", 4: "dynamic", 134: "sym"} if split else
                         {75: "i", 6: "dynamic"})

    def expr(self, text):
        if m := re.fullmatch(r"copy \(\(\*_(\d+)\)\.(\d+): .*\)", text):
            section = self.sections[int(m[1])]
            field = declarations("layout-merge-types", "OutputSection")[int(m[2])][0]
            check(field in ("addr", "offset"), text)
            return ("v." if field == "addr" else "f.") + section
        if m := re.fullmatch(r"(?:copy|move) _(\d+) as (u32|usize|[iu]64) \(IntToInt\)", text):
            return self.local(int(m[1]))
        if m := re.fullmatch(r"(?:copy|move) \(_(\d+)\.0: usize\)", text):
            return self.local(int(m[1]))
        if m := re.fullmatch(r"FileOffset::get\((.+)\)", text):
            return self.expr(m[1])
        if m := re.fullmatch(r"(?:<FileOffset as Add<u64>>::add|.*::wrapping_add)\((.*), (.*)\)", text):
            return f"({self.expr(m[1])} + {self.expr(m[2])})"
        if m := re.fullmatch(r"(?:SubWithOverflow|.*::wrapping_sub)\((.*), (.*)\)", text):
            return f"(disp {self.expr(m[1])} {self.expr(m[2])})"
        if m := re.fullmatch(r"const (\d+)_usize", text):
            return m[1]
        if text == "const bald_elf_types::R_X86_64_JUMP_SLOT":
            return constant("R_X86_64_JUMP_SLOT")
        return super().expr(text)

    def put(self, k, width, buf="copy _1"):
        expr = definition(self.graph, k)
        m = re.fullmatch(r"<Order<false> as ByteOrder>::put_at::<u(\d+)>\((.*?), (.*?), (.*?)\)", expr)
        check(m and int(m[1]) == width and m[2] == buf, expr)
        return self.expr(m[3]), self.expr(m[4])

    def classic(self, base, items):
        # Coalesce only adjacent, non-overlapping stores. The offsets
        # come from the same graph as the written operand values.
        self.inputs[base] = "0"
        pos = 0
        body = []
        for item in items:
            if isinstance(item, tuple):
                bb, = item
                m = re.fullmatch(r"\(\*_1\)\[_(\d+)\] = const (.*)", self.graph[bb][0])
                check(m, bb)
                at = self.local(int(m[1]))
                body.append(f"[{byte('const ' + m[2])}]")
                n = 1
            else:
                at, val = self.put(item, 32)
                body.append(f"octets 4 {val}")
                n = 4
            check(at in ("0", "(0 + 0)") if not pos else at == f"(0 + {pos})", at)
            pos += n
        if pos == 12:
            start, end = self.local(64), self.local(66)
            check(start == "(0 + 12)" and end == "(0 + 16)", (start, end))
            pad = re.search(r"fill\(copy _62, (.+)\)", definition(self.graph, 61))[1]
            body.append(str([byte(pad)] * 4))
            pos += 4
        check(pos == 16, pos)
        return " ++ ".join(body)

    def array(self, init, fields):
        tmp = definition(self.graph, init)
        values = list(map(byte, tmp[1:-1].split(", ")))
        check(len(values) == 16, tmp)
        body = []
        start = 0
        for call, dst in fields:
            at, val = self.put(call, 32, f"move _{dst}")
            ref = re.match(r"copy _(\d+) as &mut", definition(self.graph, dst))
            check(definition(self.graph, int(ref[1])) == f"&mut _{init}", init)
            index = int(at)
            check(start <= index <= 12 and values[index:index+4] == [0]*4, at)
            body.extend([str(values[start:index]), f"octets 4 {val}"])
            start = index+4
        return " ++ ".join(body + [str(values[start:])])


def byte(text):
    return 255 if text == "const u8::MAX" else int(re.fullmatch(r"const (\d+)_u8", text)[1])


def generate(gs):
    a, b = Writer(gs[CLASSIC], False), Writer(gs[SPLIT], True)
    # Capture destinations before translating offsets relative to each base.
    base, entry = a.local(12), a.local(93)
    ag, av = a.put(145, 64)
    bg, bv = b.put(121, 64)
    check(a.put(8, 64) == b.put(9, 64) == ("f.got", "dynamic"), "GOT0")
    check(a.local(162) == b.local(143), "RELA locations")
    b.branches[139] = 62
    fields = pod(b.graph, 130, "Rela", b.expr)
    b.branches[139] = 63
    unmarked = pod(b.graph, 130, "Rela", b.expr)
    check(fields[:2] == unmarked[:2], "Rela")
    return f"""-- Generated from the normal Rust dev MIR by dyn_plt_x86.py.
import DynEmit

namespace Relr.Dynamic.PltX86

structure Bases where
  plt : Nat
  bound : Nat
  got : Nat
  rel : Nat

def disp (target next : Nat) := (target + 2^64 - next) % 2^32

namespace Mir

def header (v : Bases) : Bool → List Nat
  | false => {a.classic(12, [(4,), (6,), 23, (13,), (15,), 47])}
  | true => {b.array(13, [(14,15),(24,25)])}

def entry (v : Bases) (i : Nat) : Bool → List Nat
  | false => {a.classic(93, [(43,), (45,), 110, (51,), 125, (55,), 134])}
  | true => {b.array(73, [(74,75)])}

def tailCode (v : Bases) (i : Nat) :=
  {b.array(94, [(95,96),(99,100)])}

def cold (v : Bases) (i : Nat) : Bool → Nat
  | false => {av}
  | true => {bv}

def locations (f : Bases) (i : Nat) : Bool → List Nat
  | false => [{base}, {entry}, {ag}, {a.local(162)}]
  | true => [{b.local(34)}, {b.local(81)}, {b.local(107)}, {bg}, {b.local(143)}]

def fields (v : Bases) (i sym : Nat) (marked : Bool) : Bool → List Nat
  | false => Emit.Mir.fields (if marked then .jumpMarked v.got i sym v.plt else .jump v.got i sym)
  | true => [{fields[0]}, {fields[1]}, if marked then {fields[2]} else {unmarked[2]}]

end Mir
end Relr.Dynamic.PltX86
"""


def extract(root, write):
    path = root / "plt.mir"
    subprocess.run(["cargo", "rustc", "--locked", "--lib", "-p", "bald-output-dyn-tables",
                    "--", "--emit=mir=" + str(path)], cwd=ROOT, check=True)
    gs = graphs(path.read_text())
    for name, pin in PINS.items():
        actual = hashlib.sha256(repr(gs[name]).encode()).hexdigest()[:24]
        check(actual == pin, (name, actual))
    text = generate(gs)
    if write:
        DEST.write_text(text)
    else:
        check(text == DEST.read_text(), "stale DynPltX86Mir.lean")
    mutations(gs, text)
    print("Extracted x86-64 classic and split IBT PLT stubs, slot values and locations")


def mutations(gs, text):
    samples = [
        (CLASSIC, 6, "53_u8", "37_u8"), (CLASSIC, 55, "233_u8", "232_u8"),
        (CLASSIC, 35, "3_u64", "4_u64"), (CLASSIC, 63, "6_u64", "7_u64"),
        (SPLIT, 30, "250_u8", "251_u8"), (SPLIT, 40, "14_u64", "12_u64"),
        (SPLIT, 61, "4_i64", "5_i64"), (SPLIT, 64, "24_u64", "16_u64"),
    ]
    for key, bb, old, new in samples:
        body = gs[key][bb]
        replaced = [s.replace(old, new) for s in body]
        check(body != replaced, old)
        bad = {**gs, key: {**gs[key], bb: replaced}}
        try:
            result = generate(bad)
        except (ValueError, AssertionError):
            continue
        check(result != text, (key, old))
    print("Rejected eight independent mutations through the MIR projector")


def reject_unreachable(linker, root, obj):
    code = ".plt : { *(.plt) } .plt.sec : { *(.plt.sec) } .text : { *(.text) }"
    data = ".got.plt : { *(.got.plt) } .dynamic : { *(.dynamic) }"
    script = root / "distant.ld"
    for low, high in ((code, data), (data, code)):
        script.write_text("SECTIONS { . = 0x10000; " + low + " . = 0x90000000; " + high + " }")
        for flags in ([], ["-z", "ibtplt"]):
            result = subprocess.run([linker, "--flavor", "ld.bfd", "-shared", *flags, "-T",
                                     script, "-o", root / "distant.so", obj],
                                    capture_output=True, text=True, timeout=15)
            check(result.returncode != 0 and "R_X86_64_PC32 out of range" in result.stderr,
                  result.stderr)
    print("Rejected four out-of-reach PLT and GOT layouts in Bald")


def fixture(linker, root):
    import struct
    cases = []
    for count in (1, 2, 29, 257):
        obj = root / "calls.o"
        names = [f"target_{i}" for i in range(count)]
        src = ".text\n.globl thunk\nthunk:\n" + "".join(f"call {name}@PLT\n" for name in names)
        subprocess.run(["as", "--64", "-o", obj], input=src + "ret\n", text=True, check=True)
        if count == 2:
            reject_unreachable(linker, root, obj)
        for ibt in (0, 1):
            for marked in (0, 1):
                path = root / f"{count}-{ibt}-{marked}.so"
                flags = (["-z", "ibtplt"] if ibt else []) + (["-z", "mark-plt"] if marked else [])
                subprocess.run([linker, "--flavor", "ld.bfd", "-shared", "-z", "lazy", *flags,
                                "--hash-style=both", "-o", path, obj], check=True)
                raw, s = path.read_bytes(), sections(path)
                tab = subprocess.check_output(["readelf", "-W", "--dyn-syms", path], text=True)
                number = dict((name, int(i)) for i, name in re.findall(
                    r"^\s*(\d+): .*? UND (target_\d+)$", tab, re.M))
                syms = [number[name] for name in names]
                bound = s[".plt.sec"] if ibt else s[".plt"]
                bases = [s[".plt"], bound, s[".got.plt"], s[".rela.plt"]]
                check([x[2] for x in bases] == [16+16*count, 16*count if ibt else 16+16*count,
                                                 24+8*count, 24*count], "section sizes")
                dyn, pos, size = s[".dynamic"]
                tags = dict(struct.iter_unpack("<QQ", raw[pos:pos+size]))
                check((tags[3], tags[23], tags[2], tags[20]) ==
                      (bases[2][0], bases[3][0], 24*count, 7), "dynamic tags")
                marked_tags = [tags.get(0x70000000+i) for i in (0, 1, 3)]
                check(marked_tags == ([bound[0], bound[2], 16] if marked else [None]*3),
                      "mark-plt tags")
                addrs = [section[k] for k in range(2) for section in bases]
                cases.append(" ".join(map(str, [path, ibt, marked, dyn, *addrs, *syms])))
    manifest = root / "cases"
    manifest.write_text("\n".join(cases))
    subprocess.run(["lean", "-DwarningAsError=true", "--run",
                    "verification/DynPltX86Replay.lean", manifest], cwd=ROOT, check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linker", type=Path)
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as directory:
        if args.check or args.write or not args.linker:
            extract(Path(directory), args.write)
        if args.linker:
            fixture(args.linker.resolve(), Path(directory))
