"""Recover Bald's program-header reservation and emission policy."""
import argparse
import hashlib
from pathlib import Path
import re
import subprocess
import tempfile

from dyn_abi import object_file

HERE = Path(__file__).resolve().parent
CRATES = HERE.parent / "crates"
DEST = HERE / "DynHeadersRust.lean"
PINS = {'elf-abi': 'c7a42f5e7dc92c8ad1bf4aac',
        'elf-layout': 'e48e507e2c2288c8268fc232',
        'layout-placement': '31459719908d60d0a3824d95',
        'layout-segments': '2e9a3fa264d56c9f6fdd1b42',
        'layout-assign-sections': '5bf539b55e75a2e660081b03',
        'layout-unloaded': '156ced1c362db87e60d6cc95',
        'output-patch': '35d103f966310db8d59e44c0',
        'output-tail': '2e35bae38cd6dc3f0c24a2bf',
        'output': '9b4a9a31020930938baa4c3b'}


def source():
    src = {x: (CRATES / ("bald-"+x) / "src/lib.rs").read_text() for x in PINS if x != "elf-layout"}
    src["elf-layout"] = (CRATES / "bald-elf-abi/src/layout.rs").read_text()
    return src


def require(cond, msg):
    if not cond:
        raise ValueError(msg)


def header_sizes(src):
    """Follow the class selection to the packed records used by size_of."""
    place, layout = src["layout-placement"], src["elf-layout"]
    require("if arch.is_32bit() { ElfClass::Elf32 } else { ElfClass::Elf64 }" in place, "ELF class")
    require("fn ehdr_size(arch: Arch) -> u64 {\n    elf_class(arch).header_size()\n}" in place,
            "header size selection")
    require("ehdr_size: size_of::<$ehdr>()" in layout, "header record size")
    sizes = []
    for bits in (32, 64):
        require(f"Self::Elf{bits} => ELF{bits}.ehdr_size as u64," in layout, "class layout")
        record = re.search(rf"const ELF{bits}: Layout = layout!\(\d+, (\w+),", layout)[1]
        fields = re.search(rf"#\[repr\(C, packed\)\]\npub struct {record} \{{\n(.*?)\n\}}",
                           src["elf-abi"], re.S)
        require(fields, "packed ELF header")
        widths = {"[u8; 16]": 16, "u16": 2, "u32": 4, "u64": 8}
        sizes.append(sum(widths[field.split(": ")[1].removesuffix(",")] for field in fields[1].splitlines()))
    return sizes


def project(src):
    place = src["layout-placement"]
    output = src["output-patch"]
    assign = src["layout-assign-sections"]
    guard = src["layout-segments"]
    tail = src["output-tail"]
    alloc = src["output"]
    normal = re.search(r"if layout.lld \{\n        phdrs.extend\((.*?)\n    \} else \{(.*?)\n    \}", output, re.S)
    lld, gnu = [re.findall(r"\b(tls|dynamic|relro|eh_frame|sframe|stack|openbsd|property|notes|exidx|riscv)\b", x)
                for x in normal.groups()]
    require("splice(lead..lead, riscv)" in normal[2], "RISC-V lead")
    require("bald_layout_mbind::segments" in normal[2], "GNU MBIND")
    gnu.insert(gnu.index("relro"), "mbind")
    gnu.insert(1, "loads")
    lld.insert(0, "loads")
    fixed = re.search(r"let fixed_extra_phdrs = (.*?);", assign, re.S)[1]
    terms = {
        "mbind_phdrs": "f.mbind.length",
        "opts.image.gnu_stack.is_some()": "bit f.stack",
        "opts.image.s390_pgste": "bit f.pgste",
        "opts.image.openbsd_nobtcfi": "bit f.nobtcfi",
        "opts.image.openbsd_wxneeded": "bit f.wxneeded",
        "attribute_phdrs": "f.riscv",
        "has_tls": "bit f.tls",
        "eh_hdr_sec.is_some()": "bit f.eh_frame",
        "note_groups.len()": "f.notes",
        "has_property_header(&outsecs, &order, metadata.gnu_property.is_some())": "bit f.property",
        "metadata.sframe.is_some()": "bit f.sframe",
        "relro_phdr": "bit f.relro",
        "(arch.is_arm() && bald_arm_exidx::segment(&outsecs).is_some())": "bit f.exidx",
        "dyn_info.as_ref().is_some_and(|d| outsecs[d.layout.dynamic_sec].size > 0)": "bit f.dynamic",
        "interp_phdr.is_some()": "bit (interpreter f)",
        "phdr": "bit (advertise f)",
    }
    flags = [terms[x.strip().removesuffix(" as u64")] for x in fixed.split("+")]
    require("opts.image.spare_program_headers.checked_add(fixed_extra_phdrs)" in assign, "slot count")
    require("!opts.lld || !(opts.image.headerless || opts.image.magic == bald_args_elf::Magic::NMagic)"
            in assign, "interpreter visibility")
    require("interp || (lld && magic == bald_args_elf::Magic::Normal && !headerless)" in guard,
            "table visibility")
    require("size / 2 + (64 << 10)" in src["layout-unloaded"], "incremental room")
    require("program_headers >= u64::from(u16::MAX)" in guard, "extended numbering")
    require("seg.offset <= ehdr_len && table_end <= seg.offset.saturating_add(seg.filesz)" in place,
            "mapping check")
    require("e_phoff: if phnum == 0 { 0 } else { ehdr_len }" in output, "table origin")
    require("let total_size = if no_shdrs { symtab_off } else { shoff + shnum * shdr_size" in alloc,
            "allocation extent")
    small, wide = header_sizes(src)
    widths = [f"def ehdr (small : Bool) : Nat := if small then {small} else {wide}"]
    for k in ["phdr", "shdr", "sym"]:
        a, b = re.search(rf"const fn {k}_size.*?is_32bit\(\) \{{ (\d+) \}} else \{{ (\w+) \}}", place, re.S).groups()
        if not b.isdigit():
            b = re.search(rf"const {b}: u64 = (\d+);", place)[1]
        widths.append(f"def {k} (small : Bool) : Nat := if small then {a} else {b}")
    symAlign = re.search(r"let symtab_off = align_up\(layout.image.file_data_end, (\d+)\)", alloc)[1]
    nameAlign = re.search(r"self.bytes.len\(\) as u64\).next_multiple_of\((\d+)\)", tail)[1]
    extAlign, extSize = re.search(r"offset: strtab_end.next_multiple_of\((\d+)\), size: symbols \* (\d+)", tail).groups()
    withSym, without = re.search(r"order.len\(\) as u64 \+ if symbol_tables \{ (\d+) \} else \{ (\d+) \}", alloc).groups()
    types = dict(loads=1, notes=4, dynamic=2, tls=7, riscv=0x70000003, exidx=0x70000001,
                 eh_frame=0x6474e550, stack=0x6474e551, relro=0x6474e552, property=0x6474e553,
                 sframe=0x6474e554)
    def body(words):
        result = []
        for k in words:
            if k == "mbind":
                result.append("f.mbind")
            elif k == "openbsd":
                result.append(f"opt f.nobtcfi {0x65a3dbe8} ++ opt f.wxneeded {0x65a3dbe7}")
            elif k in ["notes", "loads", "riscv"]:
                result.append(f"List.replicate {'n' if k == 'loads' else 'f.'+k} {types[k]}")
            else:
                result.append(f"opt f.{k} {types[k]}")
        return " ++ ".join(result)
    return """-- Generated by dyn_headers.py from the production source.
import DynPlaceLoad
import DynTlsLayout

namespace Relr.Dynamic.Headers
open Place

""" + "\n".join(widths) + f"""

structure Features where
  lld : Bool
  normal : Bool := true
  nmagic : Bool := false
  headerless : Bool := false
  interp : Bool := false
  dynamic : Bool := false
  tls : Bool := false
  notes : Nat := 0
  property : Bool := false
  stack : Bool := false
  sframe : Bool := false
  eh_frame : Bool := false
  exidx : Bool := false
  riscv : Nat := 0
  mbind : List Nat := []
  relro : Bool := false
  pgste : Bool := false
  nobtcfi : Bool := false
  wxneeded : Bool := false
  spare : Nat := 0
  deriving Repr

def bit (b : Bool) := if b then 1 else 0
def opt (b : Bool) (tag : Nat) := List.replicate (bit b) tag

def interpreter (f : Features) :=
  f.interp && !(f.lld && (f.headerless || f.nmagic))

def advertise (f : Features) :=
  if f.lld && (f.headerless || f.nmagic) then false
  else interpreter f || (f.lld && f.normal && !f.headerless)

def initial (f : Features) :=
  opt (advertise f) 6 ++ opt (interpreter f) 3

def beforeTls (f : Features) (n : Nat) := initial f ++
  if f.lld then {body(lld[:lld.index("tls")])}
  else {body(gnu[:gnu.index("tls")])}

def afterTls (f : Features) :=
  (if f.lld then {body(lld[lld.index("tls")+1:])}
   else {body(gnu[gnu.index("tls")+1:])}) ++ opt f.pgste 1879048192

def ordered (f : Features) (n : Nat) :=
  beforeTls f n ++ opt f.tls 7 ++ afterTls f ++ List.replicate f.spare 0

def count (f : Features) (n : Nat) :=
  {" + ".join(flags[:5])} +
  {" + ".join(flags[5:10])} +
  {" + ".join(flags[10:])} + f.spare + n

def reserve (small : Bool) (num : Nat) := ehdr small + num * phdr small

def symStart (endPos : Nat) := Mir.up endPos {symAlign}
def namesStart (strEnd symbols : Nat) (ext : Bool) :=
  if ext then Mir.up strEnd {extAlign} + symbols * {extSize} else strEnd
def shStart (names bytes : Nat) := Mir.up (names + bytes) {nameAlign}
def sectionCount (n : Nat) (tabs ext : Bool) :=
  n + (if tabs then {withSym} else {without}) + bit ext

end Relr.Dynamic.Headers
"""


def check():
    src = source()
    for key, text in src.items():
        require(hashlib.sha256(text.encode()).hexdigest()[:24] == PINS[key], key + " source changed")
    expected = project(src)
    require(expected == DEST.read_text(), "stale DynHeadersRust.lean")
    changes = [
        ("output-patch", ".chain(notes).chain(tls)", ".chain(tls).chain(notes)"),
        ("output-patch", "tls.into_iter().chain(dynamic)", "dynamic.into_iter().chain(tls)"),
        ("layout-placement", "is_32bit() { ElfClass::Elf32 }", "is_32bit() { ElfClass::Elf64 }"),
        ("elf-layout", "Elf32 => ELF32.ehdr_size", "Elf32 => ELF64.ehdr_size"),
        ("elf-abi", "e_entry: u32,", "e_entry: u64,"),
        ("output", "align_up(layout.image.file_data_end, 8)", "align_up(layout.image.file_data_end, 4)"),
        ("output-tail", "size: symbols * 4", "size: symbols * 8"),
        ("output-tail", "self.bytes.len() as u64).next_multiple_of(8)",
                        "self.bytes.len() as u64).next_multiple_of(4)"),
        ("layout-segments", "program_headers >=", "program_headers >"),
        ("output-patch", "e_phoff: if phnum == 0", "e_phoff: if phnum != 0"),
    ]
    for key, old, new in changes:
        changed = src[key].replace(old, new)
        try:
            candidate = project(dict(src, **{key: changed}))
        except ValueError:
            continue
        require(candidate != expected, "missed header mutation " + old)
    print(f"Checked {len(src)} program-header and allocation sources and {len(changes)} mutations")


def targets():
    abi = (HERE / "DynWireMir.lean").read_text()
    for m in re.finditer(r"\| \.(\w+) => ⟨(\d+),(\d+),⟨(\d+),(\w+),(\w+),\d+,(\d+),", abi):
        name, machine, flags, w, be, rel, abso = m.groups()
        yield name, object_file(int(machine), int(w), be == "true", int(flags), rel == "true", int(abso))


def native(linker, tmp):
    asm = tmp / "tls.s"
    asm.write_text("""\
.text
.globl _start
_start: ret
.section .tdata,"awT",@progbits
.balign 32
.quad 998
.section .tbss,"awT",@nobits
.zero 25
.section .note.demo,"a",@note
.balign 4
.long 4,4,2
.asciz "ABC"
.long 1
""")
    tls = tmp / "tls.o"
    subprocess.run(["as", "--64", "-o", tls, asm], check=True)
    for flavor in ["ld.bfd", "ld.lld"]:
        cmd = [linker, "--flavor", flavor, "-z", "norelro", "-z", "noexecstack", "--hash-style=sysv"]
        for name, obj in targets():
            if name == "Ppc64V1" and flavor == "ld.lld":
                continue
            inp = tmp / "data.o"
            inp.write_bytes(obj)
            out = tmp / f"{name}-{flavor}.so"
            flags = ["--be8"] if name == "ArmBe" else []
            if name == "X86" and flavor == "ld.bfd":
                flags = ["-m", "elf_i386"]
            subprocess.run([*cmd, *flags, "--spare-program-headers=2", "-soname", "data.so",
                            "-shared", "-o", out, inp], check=True)
        for style, flags in [("static", []), ("pie", ["-pie", "--dynamic-linker=/ld.so"]),
                             ("shared", ["-shared"])]:
            for spare, extra in [(0, []), (2, ["-s"]), (5, ["-z", "nosectionheader"])]:
                out = tmp / f"{style}-{flavor}-{spare}"
                subprocess.run([*cmd, *flags, *extra, f"--spare-program-headers={spare}",
                                "-o", out, tls], check=True)
        bad = subprocess.run([*cmd, "--spare-program-headers=65535", "-o", tmp / "bad", tls],
                             capture_output=True, text=True)
        require(bad.returncode and "too many program headers" in bad.stderr, "accepted extended phnum")
    subprocess.run(["lean", "-DwarningAsError=true", "--run", HERE / "DynHeadersReplay.lean", tmp],
                   check=True)


def main():
    parser = argparse.ArgumentParser()
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--check", action="store_true")
    group.add_argument("--linker", type=Path)
    group.add_argument("--generate", action="store_true")
    args = parser.parse_args()
    if args.generate:
        DEST.write_text(project(source()))
    elif args.check:
        check()
    else:
        with tempfile.TemporaryDirectory() as tmp:
            native(args.linker.resolve(), Path(tmp))


if __name__ == "__main__":
    main()
