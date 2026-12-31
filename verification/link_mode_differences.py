"""Where GNU ld and LLD make different programs of one command, or only one of them links it, and whether the claim about whole links is true there.

Each case links a few small files with GNU ld, LLD, and Bald and the Lean linker in both modes. `gnu` and `lld` say what comes
out in each mode, `REFUSED` or what `look` reads from the file. `other` names the linkers that differ from their mode, with a reason.

About 1,100 generated links ask only for the claim (`EquivalenceFor`): that Bald links what the Lean linker links, that its file means what the command
says, and that it refuses what the claim calls a contradiction.
"""

import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass, field
import os
from pathlib import Path
import re
import struct
import subprocess
import tempfile

import system_link_meaning

REFUSED = "refused"
EXIT = "mov $60,%eax; xor %edi,%edi; syscall"
STACK = '.section .note.GNU-stack,"",@progbits\n'


def run(root, *args):
    return subprocess.run([str(a) for a in args], cwd=root, capture_output=True, text=True, timeout=60)


def names(root, file):
    """Defined names by address."""
    rows = [x.split() for x in run(root, "nm", "-n", file).stdout.splitlines()]
    return [x[2] for x in rows if len(x) == 3]


def values(root, file):
    rows = [x.split() for x in run(root, "nm", file).stdout.splitlines()]
    return {x[2]: int(x[0], 16) for x in rows if len(x) == 3}


def marks(root, file):
    """The names `in_*` of the parts that the file has, in the order of their addresses."""
    return " ".join(x[3:] for x in names(root, file) if x.startswith("in_")) or "none"


def needed(root, file):
    return " ".join(re.findall(r"NEEDED.*\[(.*)\]", run(root, "readelf", "-d", file).stdout)) or "none"


def dynamic(*wanted):
    """The rows of these names in the dynamic symbol table, with versions."""
    def look(root, file):
        rows = [x.split() for x in run(root, "readelf", "-W", "--dyn-syms", file).stdout.splitlines()]
        found = [x[7]+(" undefined" if x[6] == "UND" else "") for x in rows if len(x) >= 8 and x[7].split("@")[0] in wanted]
        return ", ".join(sorted(found)) or "none"
    return look


def shape(name):
    """The value, type and size of an exported name."""
    def look(root, file):
        rows = [x.split() for x in run(root, "readelf", "-W", "--dyn-syms", file).stdout.splitlines()]
        return ", ".join(f"{int(x[1], 16)} {x[3]} {x[2]}" for x in rows if len(x) >= 8 and x[7] == name) or "none"
    return look


def has(*wanted):
    return lambda root, file: " ".join(x for x in wanted if x in values(root, file)) or "none"


def zero(name):
    return lambda root, file: "zero" if values(root, file).get(name, 0) == 0 else "an address"


def word(section):
    """The first eight bytes of a section."""
    def look(root, file):
        run(root, "objcopy", "-O", "binary", "--only-section="+section, file, file+".raw")
        data = (root/(file+".raw")).read_bytes()[:8]
        return "zero" if not any(data) else "a number" if int.from_bytes(data, "little") < 4096 else "an address"
    return look


def stack(root, file):
    row = next((x for x in run(root, "readelf", "-lW", file).stdout.splitlines() if "GNU_STACK" in x), "")
    return "executable" if "RWE" in row else "not executable" if row else "not said"


def interpreter(root, file):
    return "a loader" if "INTERP" in run(root, "readelf", "-lW", file).stdout else "none"


def entry(root, file):
    text = run(root, "readelf", "-hW", file).stdout
    at = int(re.search(r"Entry point address:\s+0x([0-9a-f]+)", text)[1], 16)
    return "zero" if at == 0 else next((n for n, v in values(root, file).items() if v == at), "elsewhere")


def table(root, file):
    """How many functions the search table for unwinding has."""
    text = run(root, "readelf", "-SW", file).stdout
    m = re.search(r"\.eh_frame_hdr\s+PROGBITS\s+[0-9a-f]+\s+([0-9a-f]+)\s+([0-9a-f]+)", text)
    if not m:
        return "no table"
    at = int(m[1], 16)
    return str(int.from_bytes((root/file).read_bytes()[at+8:at+12], "little"))


def linked(root, file):
    return "linked"


def itself_first(root, file):
    """Whether the file tells the loader to look in itself first, and which names its relocations ask for."""
    tags = run(root, "readelf", "-dW", file).stdout
    asked = {name for name in re.findall(r" (\S+) \+ 0$", run(root, "readelf", "-rW", file).stdout, re.M)}
    return ("itself first" if "SYMBOLIC" in tags else "in order")+", open: "+(" ".join(sorted(asked)) or "none")


def flag(name):
    return lambda root, file: name if name in run(root, "readelf", "-dW", file).stdout else "no "+name


@dataclass
class Case:
    sources: dict
    command: str
    look: object
    gnu: str
    lld: str
    archives: dict = field(default_factory=dict)
    libraries: dict = field(default_factory=dict)
    files: dict = field(default_factory=dict)
    other: dict = field(default_factory=dict)


def start(body=""):
    return f".globl _start\n_start: {body}; {EXIT}\n"


def part(name, body="", kind="globl", size=8):
    return f".text\n.{kind} {name}\nin_{name}{len(body)}: .globl in_{name}{len(body)}\n{name}: {body}; ret\n"


def marked(mark, name, body="", weak=False):
    """A function with a mark of its own."""
    return f".text\n.globl in_{mark}\nin_{mark}: nop\n.{'weak' if weak else 'globl'} {name}\n{name}: {body}; ret\n"


def variable(name, value):
    return f".data\n.globl {name}\n.type {name},@object\n.size {name},4\n{name}: .long {value}\n"


def ctor(mark, name, body=""):
    return (f".globl {name}\n{name}: {body}; ret\n.section .init_array,\"aw\",@init_array\n.globl in_{mark}\nin_{mark}: .quad {name}\n")


def group(name, signature):
    label = f".local {signature}\n{signature}: " if signature == "nameless" else ""
    return f'.section .text.{name},"axG",@progbits,{signature},comdat\n.globl {name}\n{label}{name}: ret\n'


FRAME = ".cfi_startproc\nret\n.cfi_endproc\n"
KEPT = '.section kept,"a"\n.globl in_kept\nin_kept: .quad 5\n'

# Bald keeps the members of one round in the order of the command (output-order-policy.md). Both orders satisfy the claim.
ORDER = "order of members"
GOES_BACK = "goes back to an archive, which System.beyond leaves out"
UNSUPPORTED = "the Lean linker does not support it"
OWN_SHAPE = "a plain number has no type and size of its own, and nothing uses them"
KEEPS_STORAGE = "Bald and the Lean linker let the library's variable replace the storage here, too (LLD #73693)"
# A function, a weak one and data, all used by the library itself.
NAMES = (".globl f\n.type f,@function\nf: ret\n.weak w\n.type w,@function\nw: ret\n.globl use\n.hidden use\nuse: mov f@GOTPCREL(%rip),%rax\n"
         "mov w@GOTPCREL(%rip),%rax\nmov d@GOTPCREL(%rip),%rax\nret\n.data\n.globl d\n.type d,@object\n.size d,8\nd: .quad 7\n")

CASES = {
    # Archives
    "archive before its use": Case({"m": start("call f"), "a": marked("a", "f")}, "-static l.a m.o", marks, REFUSED, "a", {"l": "a"},
                                   other={"bald gnu": ("a", GOES_BACK)}),
    "archives that need each other": Case(
        {"m": start("call f"), "a": marked("a", "f", "call g"), "b": marked("b", "g", "call h"), "c": marked("c", "h")},
        "-static m.o l.a k.a", marks, REFUSED, "a b c", {"l": "ac", "k": "b"},
        other={"bald gnu": ("a b c", GOES_BACK), "bald": ("a c b", ORDER)}),
    "first archive or the one in use": Case(
        {"m": start("call g"), "a": marked("a", "f"), "b": marked("b", "g", "call f"), "c": marked("c", "f")},
        "-static m.o l.a k.a", marks, "b c", "b a", {"l": "a", "k": "bc"}, other={"bald": ("a b", ORDER)}),
    "order of members": Case(
        {"m": start("call g; call f"), "a": ctor("a", "f"), "b": ctor("b", "g")}, "-static m.o l.a", marks, "a b", "a b", {"l": "ab"}),
    "constructors of two archives": Case(
        {"m": start("call g"), "a": ctor("a", "f"), "b": ctor("b", "g", "call f")}, "-static m.o --start-group l.a k.a --end-group", marks, "b a", "b a", {"l": "a", "k": "b"},
        other={"bald": ("a b", ORDER)}),
    "constructors of members out of order": Case(
        {"m": start("call g"), "a": ctor("a", "f"), "b": ctor("b", "g", "call f"), "c": ctor("c", "h", "call g")}, "-static m.o l.a", marks, "b a", "b a", {"l": "abc"},
        other={"bald": ("a b", ORDER)}),
    "nested groups": Case({"m": start("call f"), "a": marked("a", "f")}, "-static m.o --start-group --start-group l.a --end-group --end-group",
                          marks, "a", REFUSED, {"l": "a"}),
    "member for tentative storage": Case(
        {"m": start("mov v,%eax")+".comm v,4,4\n", "a": ".data\n.globl v,in_a\nin_a:\nv: .long 7\n"}, "-static m.o l.a", marks, "a", "none", {"l": "a"}),
    "member for a library": Case(
        {"m": start("call *g@GOTPCREL(%rip)"), "s": marked("s", "g", "call f@PLT"), "a": marked("a", "f")}, "m.o s.so l.a", marks, "a", "a",
        {"l": "a"}, {"s": "s"}),
    "entry point in a passed archive": Case({"m": ".globl x\nx: ret\n", "a": marked("a", "_start")}, "-static l.a m.o", marks, "a", "a", {"l": "a"}),
    "name of --defsym in an archive": Case(
        {"m": start("call y"), "a": marked("a", "f")}, "-static l.a m.o --defsym y=f", marks, REFUSED, "a", {"l": "a"}),
    # Libraries
    "--as-needed library before its use": Case({"m": start("call f@PLT"), "s": marked("s", "f")}, "--as-needed s.so m.o", needed, REFUSED, "s.so", {}, {"s": "s"}),
    "--as-needed library for removed code": Case(
        {"m": start("nop")+'.section .text.x,"ax"\n.globl x\nx: call f@PLT\n', "s": marked("s", "f")}, "--gc-sections m.o --as-needed s.so", needed, "s.so", "none",
        {}, {"s": "s"}),
    "weak reference and an --as-needed library that goes": Case(
        {"m": ".weak v\n"+start("mov $v,%eax; call f@PLT")+".section .rodata\n.quad v\n", "s": variable("v", 1), "t": variable("v", 2)+marked("t", "f")},
        "m.o --as-needed s.so t.so", word(".rodata"), "an address", "zero", {}, {"s": "s", "t": "t"}),
    "weak reference and an --as-needed library that stays": Case(
        {"m": ".weak v\n"+start("mov $v,%eax; call f@PLT")+".section .rodata\n.quad v\n", "s": variable("v", 1), "t": variable("v", 2)+marked("t", "f")},
        "m.o --as-needed t.so s.so", word(".rodata"), "an address", "an address", {}, {"s": "s", "t": "t"}),
    "definition that only an --as-needed library uses that goes": Case(
        {"m": start("nop")+marked("m", "g"), "s": marked("s", "f", "call g@PLT")}, "m.o --as-needed s.so", dynamic("g"), "none", "g", {}, {"s": "s"}),
    "tentative storage that an --as-needed library replaces": Case(
        {"m": start("nop")+".comm v,4,4\n", "s": variable("v", 7)}, "m.o --as-needed s.so", needed, "s.so", "s.so", {}, {"s": "s"},
        other={"lld": ("none", KEEPS_STORAGE)}),
    "variable of a library and tentative storage": Case(
        {"m": start("mov v(%rip),%eax")+".comm v,4,4\n", "s": ".data\n.globl v\n.type v,@object\n.size v,4\nv: .long 7\n"}, "m.o s.so", dynamic("v"),
        "v", "v", {}, {"s": "s"}),
    "missing name of a library": Case({"m": start("call f@PLT"), "s": marked("s", "f", "call g@PLT")}, "m.o s.so", linked, REFUSED, REFUSED, {}, {"s": "s"}),
    "copy of a protected variable": Case(
        {"m": start("mov v,%eax"), "s": ".data\n.globl v\n.protected v\n.type v,@object\n.size v,4\nv: .long 7\n"}, "m.o s.so", dynamic("v"), REFUSED, REFUSED, {}, {"s": "s"}),
    # Definitions
    "equal absolute definitions": Case({"m": start("mov $v,%eax")+".globl v\nv=5\n", "a": ".globl v\nv=5\n"}, "-static m.o a.o", linked, "linked", "linked"),
    "equal absolute definitions of zero": Case({"m": start("mov $v,%eax")+".globl v\nv=0\n", "a": ".globl v\nv=0\n"}, "-static m.o a.o", linked, "linked", REFUSED),
    "equal numbers with another visibility": Case({"m": ".globl v\nv=5\n", "a": ".globl v\n.hidden v\nv=5\n"}, "-shared m.o a.o", shape("v"), "5 NOTYPE 0", "none"),
    "equal numbers with another type": Case(
        {"m": ".globl v\nv=5\n", "a": ".globl v\n.type v,@object\n.size v,4\nv=5\n"}, "-shared m.o a.o", shape("v"), "5 NOTYPE 0", "5 NOTYPE 0"),
    "equal numbers beside two functions": Case(
        {"m": start("mov $v,%eax")+marked("m", "f")+".globl v\nv=5\n", "a": marked("a", "f")+".globl v\nv=5\n"}, "-static m.o a.o", linked, REFUSED, REFUSED),
    "equal numbers of a member": Case(
        {"m": start("call f; mov $v,%eax")+".globl v\nv=5\n", "a": marked("a", "f")+".globl v\nv=5\n"}, "-static m.o l.a", marks, "a", "a", {"l": "a"}),
    "unequal absolute definitions": Case({"m": start("mov $v,%eax")+".globl v\nv=5\n", "a": ".globl v\nv=6\n"}, "-static m.o a.o", linked, REFUSED, REFUSED),
    "two strong definitions": Case({"m": start("call f")+marked("m", "f"), "a": marked("a", "f")}, "-static m.o a.o", linked, REFUSED, REFUSED),
    "number and tentative storage": Case({"m": ".comm v,4,4\n", "a": ".globl v\nv=7\n"}, "-shared m.o a.o", shape("v"), "7 OBJECT 4", "7 NOTYPE 0"),
    "number before a weak variable": Case(
        {"m": ".data\n.weak v\n.type v,@object\n.size v,8\nv: .quad 1\n", "a": ".globl v\nv=7\n"}, "-shared a.o m.o", shape("v"), "7 NOTYPE 0", "7 NOTYPE 0"),
    "number after a weak variable": Case(
        {"m": ".data\n.weak v\n.type v,@object\n.size v,8\nv: .quad 1\n", "a": ".globl v\nv=7\n"}, "-shared m.o a.o", shape("v"), "7 OBJECT 8", "7 NOTYPE 0",
        other={"bald gnu": ("7 NOTYPE 0", OWN_SHAPE)}),
    "number and a variable of a library": Case(
        {"a": ".globl v\nv=7\n", "s": ".data\n.globl v\n.type v,@object\n.size v,4\nv: .long 1\n"}, "-shared a.o s.so", shape("v"), "7 OBJECT 4", "7 NOTYPE 0",
        {}, {"s": "s"}, other={"bald gnu": ("7 NOTYPE 0", OWN_SHAPE)}),
    "number and a function of a library": Case(
        {"a": ".globl f\nf=7\n", "s": ".globl f\n.type f,@function\n.size f,1\nf: ret\n"}, "-shared a.o s.so", shape("f"), "7 FUNC 1", "7 NOTYPE 0",
        {}, {"s": "s"}, other={"bald gnu": ("7 NOTYPE 0", OWN_SHAPE)}),
    "weak and unique definition": Case(
        {"m": start("mov v,%eax")+".data\n.weak v\n.globl in_m\n.type v,@object\nin_m: v: .long 1\n",
         "a": ".data\n.globl v,in_a\n.type v,@gnu_unique_object\nin_a: v: .long 2\n.quad v\n"}, "-static m.o a.o", lambda r, f: "unique" if values(r, f)["v"] == values(r, f)["in_a"] else "weak",
        "unique", "weak", other={"lean": (REFUSED, UNSUPPORTED)}),
    "name that only debug information uses": Case({"m": start()+'.section .debug_x,"",@progbits\n.quad f\n'}, "-static m.o", linked, REFUSED, "linked"),
    "missing entry point": Case({"m": ".text\n.globl first\nfirst: ret\n"}, "-static m.o", entry, "first", "zero",
                                other={"lean gnu": ("zero", "the claim allows both, since nothing names an entry point")}),
    # Names of the linker
    "__dso_handle": Case({"m": start("mov $__dso_handle,%eax")}, "-static m.o", linked, REFUSED, "linked"),
    "__executable_start": Case({"m": start("mov $__executable_start,%eax")}, "-static m.o", linked, "linked", "linked"),
    "__GNU_EH_FRAME_HDR": Case({"m": start("mov $__GNU_EH_FRAME_HDR,%eax")+"f: "+FRAME}, "-static --eh-frame-hdr m.o", linked, "linked", REFUSED),
    "own definition of _end": Case({"m": start("lea _end(%rip),%rax")+".data\n.globl _end,in_m\n_end: in_m: .quad 3\n.quad 4\n"}, "-static m.o",
                                   lambda r, f: "own" if values(r, f)["_end"] == values(r, f)["in_m"] else "the linker's",
                                   "the linker's", "own", other={"lean gnu": ("own", "the symbol table differs, but the program reads the same address")}),
    # Versions
    "hidden version for a plain name": Case(
        {"m": start("call f"), "a": ".globl g,in_a\n.symver g,f@V\nin_a: g: ret\n"}, "-static m.o a.o", linked, REFUSED, REFUSED),
    "rule for a missing name": Case({"a": marked("a", "f")}, "-shared --version-script v a.o", dynamic("f"), "f@@V", REFUSED, files={"v": "V { global: f; nothing; };\n"}),
    "local rule and default version": Case(
        {"a": ".globl g\n.symver g,f@@@V\ng: ret\n"}, "-shared --version-script v a.o", dynamic("f"), "f@@V", "none", files={"v": "V { global: *; };\nW { local: f; };\n"}),
    "text of a C++ name": Case({"a": marked("a", "_Z1fSt6vectorIS_IiEE")}, "-shared --version-script v a.o", dynamic("_Z1fSt6vectorIS_IiEE"), "_Z1fSt6vectorIS_IiEE@@V", REFUSED,
                               files={"v": 'V { global: extern "C++" { "f(std::vector<std::vector<int> >)"; }; local: *; };\n'}),
    # Sections
    "writable strings to merge": Case({"m": start("mov s,%al")+'.section .x,"awMS",@progbits,1\ns: .asciz "a"\n'}, "-static m.o", linked, "linked", REFUSED,
                                      other={"lean": ("linked", "Excused.mergeable")}),
    "string without an end": Case({"m": start("mov s,%al")+'.section .x,"aMS",@progbits,1\ns: .ascii "a"\n'}, "-static m.o", linked, "linked", REFUSED,
                                  other={"lean gnu": (REFUSED, UNSUPPORTED)}),
    "__start_ of removed sections": Case({"m": start("mov $__start_kept,%eax")+KEPT}, "-static --gc-sections m.o", marks, "kept", REFUSED,
                                         other={who: ("kept", "both modes follow -z nostart-stop-gc by default, compatibility.md") for who in ("bald", "lean")}),
    "__start_ of removed sections with an owner": Case(
        {"m": start("mov $__start_kept,%eax")+'.section .text.x,"ax"\nx: ret\n.section kept,"ao",@progbits,.text.x\n.globl in_kept\nin_kept: .quad 5\n'},
        "-static --gc-sections m.o", marks, REFUSED, REFUSED),
    "no note about the stack": Case({"m": start()}, "-static m.o", stack, "not said", "not executable", files={"bare": ""},
                                   other={"lean gnu": ("not executable", "stricter than Linux for a file that says nothing")}),
    "two unwind records for one function": Case(
        {"m": start()+"f: "+FRAME+'.section .eh_frame,"a",@unwind\n'
         "1: .long 3f-2f\n2: .long 0\n.byte 1\n.asciz \"zR\"\n.uleb128 1\n.sleb128 -8\n.byte 16\n.uleb128 1\n.byte 0x1b\n.byte 0xc,7,8,0x90,1\n.balign 8\n3:\n"
         "4: .long 6f-5f\n5: .long 5b-1b\n.long f-.\n.long 1\n.uleb128 0\n.balign 8\n6:\n"}, "-static --eh-frame-hdr m.o", table, REFUSED, "1", other={"lean": (REFUSED, UNSUPPORTED)}),
    "unwind section with another name": Case(
        {"m": start()+"f: "+FRAME, "a": "g: "+FRAME}, "-static --eh-frame-hdr m.o a.o", table, "2", "1", files={"rename": "a.o"},
        other={"lean gnu": ("1", "reads such a section as data")}),
    "owner lost in a group": Case(
        {"m": start("call f")+'.section .text.f,"axG",@progbits,f,comdat\n.weak f\nf: ret\n',
         "a": '.section .text.f,"axG",@progbits,f,comdat\n.weak f\nf: ret\n.section tab,"ao",@progbits,.text.f\n.globl in_t\nin_t: .quad 5\n'}, "-static m.o a.o", marks, "none", REFUSED,
        other={who: ("none", "drops the section with its owner, like GNU ld") for who in ("bald", "lean")}),
    # Names of a library that stay open. Both modes leave the same ones open, but only LLD marks a library whose command names some.
    **{f"{binding or 'no binding'} {more}".strip(): Case({"a": NAMES}, f"-shared {binding} {more} a.o", itself_first, gnu, lld, files={"list": "{ f; w; };\n"})
       for binding, more, gnu, lld in [
           ("-Bsymbolic", "", "itself first, open: none", "itself first, open: none"),
           ("-Bsymbolic", "--dynamic-list list", "in order, open: f w", "itself first, open: f w"),
           ("-Bsymbolic", "--export-dynamic-symbol=f", "in order, open: f", "itself first, open: f"),
           ("-Bsymbolic-functions -Bsymbolic", "--dynamic-list list", "in order, open: f w", "itself first, open: f w"),
           ("-Bsymbolic -Bsymbolic-functions", "--dynamic-list list", "in order, open: f w", "in order, open: f w"),
           ("-Bsymbolic -Bno-symbolic", "--dynamic-list list", "in order, open: f w", "in order, open: f w"),
           ("-Bsymbolic-functions", "", "in order, open: d", "in order, open: d"),
           ("-Bsymbolic-functions", "--dynamic-list list", "in order, open: f w", "in order, open: f w"),
           ("", "--dynamic-list list", "in order, open: f w", "in order, open: f w")]},
    # Without these options in GNU ld 2.42, only LLD and Bald's LLD mode count.
    **{f"{binding} {more}".strip(): Case({"a": NAMES}, f"-shared {binding} {more} a.o", itself_first, lld, lld, files={"list": "{ f; w; };\n"}, other={"ld": (REFUSED, "GNU ld 2.42 lacks the option")})
       for binding, more, lld in [
           ("-Bsymbolic-non-weak", "", "in order, open: w"), ("-Bsymbolic-non-weak", "--dynamic-list list", "in order, open: f w"),
           ("-Bsymbolic -Bsymbolic-non-weak", "--dynamic-list list", "in order, open: f w"),
           ("-Bsymbolic-non-weak-functions", "", "in order, open: d w"), ("-Bsymbolic-non-weak-functions", "--dynamic-list list", "in order, open: f w")]},
    "groups signed by their sections": Case(
        {"m": start("call f; call g"), "a": group("f", ".text.f"), "b": group("g", ".text.g")}, "-static m.o a.o b.o", linked, "linked", REFUSED,
        other={who: ("linked", "takes the names of the sections, like GNU ld") for who in ("bald", "lean")}),
    "groups signed by labels without names": Case(
        {"m": start("call f; call g"), "a": group("f", "nameless"), "b": group("g", "nameless")}, "-static m.o a.o b.o", linked, REFUSED, REFUSED,
        files={"nameless": ["a.o", "b.o"]}),
    # Options and defaults
    "loader of a PIE": Case({"m": start()}, "-pie m.o", interpreter, "a loader", "none",
                            other={"bald gnu": ("none", "compilers always name the loader")}),
    "loader without libraries": Case({"m": start()}, "-dynamic-linker /ld.so m.o", interpreter, "none", "a loader",
                                    other={"bald": ("none", "such a program crashes")}),
    "address in read-only data": Case({"m": start()+'.section .rodata,"a"\n.quad _start\n'}, "-pie m.o", linked, "linked", REFUSED,
                                      other={"lean gnu": (REFUSED, UNSUPPORTED)}),
    "--defsym of an exported name": Case(
        {"a": ".globl f\n.type f,@function\n.hidden f\nf: ret\n"}, "-shared --defsym g=f a.o", dynamic("g"), "none", "g"),
    "quotes in a response file": Case({"m": start()}, "-static @r", linked, "linked", "linked", files={"r": "'m\\.o'"},
                                      other={who: (REFUSED, "newer binutils keep a backslash in single quotes, and only the name ld.lld has LLD's quoting") for who in
                                             ("bald gnu", "bald", "lean gnu", "lean")}),
    "optional name in a PIE": Case({"m": start()+".data\n.weak f\n.quad f\n", "s": marked("s", "g")}, "-pie -dynamic-linker /ld.so m.o s.so", dynamic("f"), "none", "f undefined", {}, {"s": "s"},
                                  other={"lean gnu": ("f undefined", "the loader finds nothing for it either way")}),
}


def limits_of_sections():
    """`__start_kept`, for each kind of section that can have the name."""
    kinds = {"plain": '"a"', "owned": '"ao",@progbits,.text.x', "owned by live code": '"ao",@progbits,.text', "writable": '"aw"', "zero": '"aw",@nobits', "retained": '"aR"',
             "grouped": '"aG",@progbits,g,comdat', "excluded": '"ae"', "not loaded": '"",@progbits', "no": None}
    for kind, flags in kinds.items():
        for binding in ("globl", "weak"):
            text = start("lea d(%rip),%rax")+f".data\n.{binding} __start_kept\n.hidden d\nd: .quad __start_kept\n.section .text.x,\"ax\"\nx: ret\n"
            if flags:
                text += f".section kept,{flags}\nin_kept: {'.zero 8' if kind == 'zero' else '.quad 5'}\n"
            for output, options in KINDS.items():
                if output in ("static", "pie", "shared"):
                    for gc in ("--gc-sections", "--no-gc-sections"):
                        yield f"{kind} section, {binding}, {output}, {gc}", Case({"m": text}, f"{options} {gc} m.o", linked, "", "")


def names_of_linkers():
    """The names that some linker gives a value."""
    for name in ("_GLOBAL_OFFSET_TABLE_ _DYNAMIC __ehdr_start __executable_start _etext etext __etext _edata edata __bss_start _end end __preinit_array_start "
                 "__init_array_start __fini_array_end __GNU_EH_FRAME_HDR __rela_iplt_start __rel_iplt_start _TLS_MODULE_BASE_ __dso_handle __tdata_start __data_start "
                 "data_start _PROCEDURE_LINKAGE_TABLE_ nothing").split():
        for output, options in KINDS.items():
            for binding in ("globl", "weak", "hidden"):
                text = start()+f".data\n.{binding} {name}\n.quad {name}\n"
                library = output not in ("static", "static PIE")
                yield f"{name}, {binding}, {output}", Case({"m": text, "s": marked("s", "g")}, options+" m.o"+" s.so"*library, linked, "", "", {}, {"s": "s"} if library else {})


def pairs_of_definitions():
    """Two definitions of one name in two files."""
    data = ".data\n.{} v\n.type v,@{}\n.size v,4\nv: .long 1\n"
    kinds = {"global": data.format("globl", "object"), "weak": data.format("weak", "object"), "unique": ".data\n.type v,@gnu_unique_object\n.size v,4\nv: .long 2\n",
             "common": ".comm v,4,4\n", "large common": ".comm v,32,16\n", "5": ".globl v\nv=5\n", "6": ".globl v\nv=6\n", "weak 5": ".weak v\nv=5\n",
             "hidden": ".hidden v\n"+data.format("globl", "object"), "thread-local": '.section .tdata,"awT"\n.globl v\nv: .long 1\n', "library": data.format("globl", "object"),
             "no": "", "excluded": '.section .x,"ae"\n.globl v\nv: .long 1\n'}
    use = start()+".data\n.globl v\n.quad v\n"
    for one in kinds:
        for two in kinds:
            libraries = {n: n for n, kind in (("a", one), ("b", two)) if kind == "library"}
            files = " ".join(n+(".so" if n in libraries else ".o") for n in "ab")
            for output in ("dynamic", "pie", "shared") if libraries else ("static", "shared"):
                yield f"{one} and {two} definition, {output}", Case({"m": use, "a": kinds[one], "b": kinds[two]}, f"{KINDS[output]} m.o {files}", linked, "", "", {}, libraries)


def definitions_behind_lost_groups():
    """A definition in a section that leaves the link only because it describes one of a COMDAT copy that lost. No code can use it, but a second strong one of
    the name is an error, and so is a use of the name if nothing else defines it."""
    group = '.section .text.g,"axG",@progbits,g,comdat\n.weak g\ng: ret\n'
    behind = lambda binding, name, own: f'{group}.section meta,"ao{"G" if own else ""}",@progbits,.text.g{",k,comdat" if own else ""}\n.{binding} {name}\n{name}: .quad 0\n'
    others = {"no": "", "a global": ".globl f\nf: ret\n", "a weak": ".weak f\nf: ret\n", "a common": ".comm f,8,8\n", "a number for": ".globl f\nf=5\n", "another lost": None}
    uses = {"no": "", "a": "lea f(%rip),%rax\n", "a weak": ".weak f\nlea f(%rip),%rax\n", "a removed": '.section .text.dead,"ax"\nlea f(%rip),%rax\n'}
    for binding in ("globl", "weak"):
        for own in (False, True):
            for other, text in others.items():
                for use, code in uses.items():
                    files = {"m": start("call g")+group+".text\n"+code, "a": behind(binding, "f", own), "b": behind(binding, "f", False) if text is None else text}
                    yield f"lost {binding} definition{' in a group' if own else ''}, {other} definition, {use} use", Case(files, "-static --gc-sections m.o a.o b.o", linked, "", "")
        for name in ("etext", "_end", "__ehdr_start"):
            files = {"m": start(f"call g; lea {name}(%rip),%rax")+group, "a": behind(binding, name, False)}
            yield f"lost {binding} definition of {name}", Case(files, "-static --gc-sections m.o a.o", linked, "", "")


def definitions_in_lost_groups():
    """A definition in a COMDAT copy that lost. The name is then undefined, or a weak one without a definition if the lost one was weak. So a name of the layout
    can take its place, and a shared library can leave it to others, though the Lean linker refuses that."""
    group = '.section .text.g,"axG",@progbits,g,comdat\n.weak g\ng: ret\n'
    lost = lambda binding, name, use: f"{group}.{binding} {name}\n{name}: ret\n.text\nnop\n"+(f"mov {name}@GOTPCREL(%rip),%rax\n" if use else "")
    uses = {"no": "", "a weak": ".weak f\nmov f@GOTPCREL(%rip),%rax\n", "a strong": "mov f@GOTPCREL(%rip),%rax\n"}
    for binding in ("globl", "weak"):
        for own in (False, True):
            for use, code in uses.items():
                for output in ("static", "pie", "shared"):
                    files = {"m": start("call g") if output != "shared" else ".text\nnop\n", "g": group, "a": lost(binding, "f", own), "b": code}
                    asked = binding == "globl" and (own or use != "no") or use == "a strong"
                    want = REFUSED if asked and output != "shared" else "linked"
                    # LLD forgets the strong use, and so does Bald in its mode.
                    other = {"lld": ("linked", ""), "bald": ("linked", "")} if binding == "weak" and want == REFUSED else {}
                    if binding == "globl" and asked and output == "shared":
                        other = {"lean gnu": (REFUSED, "it has no undefined name for the lost one"), "lean": (REFUSED, "")}
                    yield (f"{binding} definition in a lost group{', used there' if own else ''}, {use} use, {output}",
                           Case(files, f"{KINDS[output]} g.o m.o a.o b.o", linked, want, want, other=other))
        for name in ("etext", "_end", "__ehdr_start"):
            files = {"m": start("call g"), "g": group, "a": lost(binding, name, True)}
            yield f"{binding} definition of {name} in a lost group", Case(files, "-static g.o m.o a.o", linked, "linked", "linked")


def storage_and_libraries():
    """Tentative storage, a weak definition and a library's variable of one name, in each order."""
    word = ".data\n.{} v\n.type v,@object\n.size v,{}\nv: .long 3\n.zero {}\n"
    variables = {"zeros": ".bss\n.globl v\n.type v,@object\n.size v,32\nv: .zero 32\n", "values": word.format("globl", 32, 28), "a value": word.format("globl", 4, 0),
                 "weak zeros": ".bss\n.weak v\n.type v,@object\n.size v,32\nv: .zero 32\n"}
    for kind, text in variables.items():
        for order in ("m w c s", "m w s c", "m s w c", "m c w s", "m c s w", "m s c w", "m c s", "m s c", "s m c"):
            for output in ("dynamic", "pie"):
                files = " ".join(x+(".so" if x == "s" else ".o") for x in order.split())
                sources = {"m": start("mov v@GOTPCREL(%rip),%rax"), "w": word.format("weak", 4, 0), "c": ".comm v,8,8\n", "s": text}
                yield f"{kind} in a library, {files}, {output}", Case(sources, f"{KINDS[output]} {files}", linked, "", "", {}, {"s": "s"})
                if "w" not in order:
                    sources = sources | {"c": ".hidden v\n"+sources["c"]}
                    yield f"{kind} in a library, hidden {files}, {output}", Case(sources, f"{KINDS[output]} {files}", linked, "", "", {}, {"s": "s"})


def storage_and_weak_variables():
    """Tentative storage and a library's weak variable. GNU ld takes the variable only if the library comes first, gives it no version, and code
    that stays needs a copy of it."""
    word = ".data\n.weak v\n.type v,@object\n.size v,{}\nv: .long 3\n.zero {}\n"
    variables = {"value": word.format(4, 0), "large value": word.format(32, 28), "zeros": ".bss\n.weak v\n.type v,@object\n.size v,4\nv: .zero 4\n",
                 "value with a version": word.format(4, 0),
                 "protected value": word.format(4, 0)+".protected v\n"}
    uses = {"code": start("mov v(%rip),%eax"), "the GOT": start("mov v@GOTPCREL(%rip),%rax"), "a word": start("mov p(%rip),%rax")+".data\np: .quad v\n", "a distance in data": start("mov p(%rip),%rax")+".data\np: .quad v-p\n",
            "a distance in read-only data": start("mov p(%rip),%rax")+".section .rodata\np: .quad v-p\n",
            "a short address in data": start("mov p(%rip),%eax")+".data\np: .long v\n",
            "code that goes away": start("nop")+".section .text.dead,\"ax\"\nmov v(%rip),%eax\n"}
    for kind, text in variables.items():
        for use, code in uses.items():
            for size in (4, 16) if use == "code" else (4,):
                for order in ("s.so m.o", "m.o s.so", "u.o s.so c.o", "c.o s.so u.o", "s.so t.so m.o", "t.so s.so m.o"):
                    if "t.so" in order and (use != "code" or size != 4):
                        continue
                    for output in ("dynamic", "pie"):
                        sources = {"m": code+f".comm v,{size},{size}\n", "u": code, "c": f".comm v,{size},{size}\n", "s": text, "t": word.format(4, 0).replace("3", "9")}
                        flags = f"{KINDS[output]} "+("--gc-sections " if "away" in use else "")
                        version = {"s.map": "V { global: *; };\n"} if "version" in kind else {}
                        yield (f"storage of {size} bytes and a weak {kind}, used by {use}, {order}, {output}",
                               Case(sources, flags+order, linked, "", "", {}, {"s": "s", "t": "t"}, version))


KINDS = {"static": "-static", "dynamic": "-dynamic-linker /ld.so", "pie": "-pie -dynamic-linker /ld.so", "static PIE": "-static -pie --no-dynamic-linker", "shared": "-shared"}
# The Lean linker links these, and Excused says that Bald need not.
EXCUSED = {"writable strings to merge"}
# Known faults of the claim in LLD mode: Bald links these as LLD does, and the Lean linker asks for a definition.
FORGOTTEN = {f"weak definition in a lost group{own}, a strong use, {output}" for own in ("", ", used there") for output in ("static", "pie", "shared")}


CASES |= dict(definitions_in_lost_groups())
LINKS = CASES | {n: c for some in (limits_of_sections, names_of_linkers, pairs_of_definitions, definitions_behind_lost_groups, storage_and_libraries, storage_and_weak_variables) for n, c in some()}


def unname(file):
    """Take the name of the label `nameless` away. No assembler writes such a symbol."""
    data = bytearray(file.read_bytes())
    table, = struct.unpack_from("<Q", data, 40)
    count, = struct.unpack_from("<H", data, 60)
    heads = [struct.unpack_from("<IIQQQQIIQQ", data, table+64*i) for i in range(count)]
    symbols = next(h for h in heads if h[1] == 2)
    strings = heads[symbols[6]][4]
    row = next(p for p in range(symbols[4], symbols[4]+symbols[5], 24)
               if data[strings+struct.unpack_from("<I", data, p)[0]:].startswith(b"nameless\0"))
    struct.pack_into("<I", data, row, 0)
    file.write_bytes(data)


def make(root, case):
    """The inputs of a case. All objects say that they need no executable stack, unless the case is about that."""
    for name, text in case.sources.items():
        note = "" if "bare" in case.files else STACK
        done = subprocess.run(["as", "--64", "-o", name+".o"], cwd=root, input=text+note, text=True, capture_output=True)
        assert not done.returncode, (name, done.stderr)
    if "rename" in case.files:
        run(root, "objcopy", "--rename-section", ".eh_frame=.eh_frame.extra", case.files["rename"]).check_returncode()
    for name in case.files.get("nameless", []):
        unname(root/name)
    for name, members in case.archives.items():
        run(root, "ar", "rcs", name+".a", *(x+".o" for x in members)).check_returncode()
    for name, text in case.files.items():
        if name not in ("bare", "rename", "nameless"):
            (root/name).write_text(text)
    for name, members in case.libraries.items():
        version = ["--version-script", name+".map"] if name+".map" in case.files else []
        run(root, "ld.bfd", "-shared", "-soname", name+".so", "-z", "noexecstack", *version, "-o", name+".so", *(x+".o" for x in members)).check_returncode()


def linkers(args, root):
    """Each linker with its mode. Bald and the Lean linker see the name by which they are called."""
    for name in ("ld.bfd", "bald-elf"):
        (root/name).symlink_to(args.bald.resolve())
    lean = args.lean.resolve()
    return {"ld": (["ld.bfd"], "gnu"), "lld": ([args.lld.absolute()], "lld"), "bald gnu": ([root/"ld.bfd"], "gnu"), "bald": ([root/"bald-elf"], "lld"),
            "lean gnu": ([lean, "--driver", "ld.bfd"], "gnu"), "lean": ([lean, "--driver", "bald"], "lld")}


def outcomes(args, name):
    """What each linker makes of a case, and what it said if it refused."""
    case = LINKS[name]
    with tempfile.TemporaryDirectory() as directory:
        root = Path(directory)
        make(root, case)
        command = case.command.split()
        # Compilers always name the loader of a dynamic program.
        if case.libraries and "-dynamic-linker" not in command:
            command = ["-dynamic-linker", "/lib64/ld-linux-x86-64.so.2", *command]
        out = {}
        for who, (tool, _) in linkers(args, root).items():
            file = who.replace(" ", "-")+".out"
            more = ["-Map", file+".map"] if who.startswith("bald") else []
            done = run(root, *tool, *command, "-o", file, *more)
            # LLD 23 can crash after an error.
            assert done.returncode >= 0 or who == "lld" and "error:" in done.stderr, (name, who, done.stderr)
            out[who] = (REFUSED, done.stderr.strip().splitlines()[:1]) if done.returncode else (case.look(root, file), [])
        return out, {mode: claim(root, args.lean.resolve().parent, driver, command, out[bald][0] != REFUSED, " ".join(out[lean][1]), file)
                     for mode, driver, bald, lean, file in (("gnu", "ld.bfd", "bald gnu", "lean gnu", "bald-gnu.out"), ("lld", "bald", "bald", "lean", "bald.out"))}


def claim(root, tools, driver, command, bald, said, file):
    """What the claim about whole links says about Bald here: whether it speaks of this link, and whether Bald does what it asks. `said` is why the Lean
    linker refuses the link, if it does."""
    raw = ["--driver", driver, *command]
    if said:
        if bald and re.search("undefined reference|multiple definition", said):
            return "FALSE, Bald links what the claim calls a contradiction"
        return "only Bald links" if bald else "both refuse"
    survey = run(root, tools/"LinkReferenceCoveredMain", *raw).stdout
    if not survey.startswith("covered"):
        return "not covered: "+" ".join(survey.split("\t")[1:]).strip()
    if not bald:
        return "FALSE, only Bald refuses"
    (root/(file+".parts")).write_text(system_link_meaning.parts((root/(file+".map")).read_text()))
    said = run(root, tools/"SystemLinkMeaningMain", file, "--", *raw).stdout.strip()
    # `unusual` conditions only matter to the proof about the short description. The file is right.
    failed = said.partition(": ")[2].split(", ")
    if said.startswith("means") or said.startswith("differs") and all(x.startswith("unusual ") for x in failed):
        return "holds"
    return "FALSE, "+", ".join(x for x in failed if not x.startswith("unusual "))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("lean", type=Path, help="LinkReferenceLinker")
    parser.add_argument("bald", type=Path)
    parser.add_argument("lld", type=Path)
    parser.add_argument("--only")
    parser.add_argument("--show", action="store_true", help="print all outcomes and expect nothing")
    args = parser.parse_args()
    chosen = [n for n in LINKS if not args.only or args.only in n]
    modes = {"ld": "gnu", "bald gnu": "gnu", "lean gnu": "gnu", "lld": "lld", "bald": "lld", "lean": "lld"}
    bad = 0
    verdicts = Counter()
    with ThreadPoolExecutor(os.cpu_count()) as pool:
        for name, (out, claims) in zip(chosen, pool.map(lambda n: outcomes(args, n), chosen)):
            if args.show:
                print(name)
                for who, (got, said) in out.items():
                    print(f"    {who:9} {got}   {' '.join(said)[:150]}")
                for mode, said in claims.items():
                    print(f"    claim {mode}: {said}")
                continue
            for who, (got, said) in out.items() if name in CASES else ():
                case = CASES[name]
                want = case.other[who][0] if who in case.other else getattr(case, modes[who])
                if got != want:
                    bad += 1
                    print(f"{name}: {who} gives {got!r} instead of {want!r}", *said)
            for mode, said in claims.items():
                if mode == "gnu" and name in CASES and CASES[name].other.get("bald gnu", ("", ""))[1] == GOES_BACK:
                    said = "not covered"
                known = mode == "lld" and name in EXCUSED | FORGOTTEN
                verdicts[mode, "known fault" if said.startswith("FALSE") else said.partition(":")[0]] += 1
                if said.startswith("FALSE") and not known:
                    bad += 1
                    print(f"{name}: the claim in {mode} mode: {said}")
    if bad:
        raise SystemExit(f"{bad} unexpected outcomes")
    for (mode, said), count in sorted(verdicts.items()):
        print(f"{count:4} {mode}: {said}")


if __name__ == "__main__":
    main()
