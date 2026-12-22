"""Random inputs for difftest-pe-resolution.py: objects that disagree about names.

A case plans a few names, each with a kind that says which objects define it
and how, then writes one source per object. Every definition holds a unique
word (0xC0DE, the object, a counter), so an image shows which definition each
name reached. Objects list the names they use in fixed-size `.tab` rows.
"""
import random
import re
import zlib
from dataclasses import dataclass, field

ID = 0xC0DE0000
ROW = 0x5AB50000
ROW_BYTES = 32
# The definitions of one object number from its own multiple of this.
IDS_PER_OBJECT = 0x200
# From here in an object's numbers, ARM64EC function bodies.
EC_BODY = 0x180

SECTIONS = ['.data,"dw"', '.rdata,"dr"', '.text,"xr"', '.data$b,"dw"', '.data$a,"dw"', '.rdata$z,"dr"',
            '.text$m,"xr"', '.foo,"dw"', '.foo$b,"dw"', '.foo$a,"dw"', '.foo$,"dw"', '.longsectionname,"dr"',
            '.CRT$XCU,"dr"', '.text$zz,"xr"', '.bar,"dr"']
GNU_SECTIONS = [name.replace('"xr"', '"x"') for name in SECTIONS if "CRT" not in name]
SELECTIONS = ["discard", "discard", "discard", "one_only", "same_size", "same_contents", "largest"]


@dataclass
class Name:
    text: str
    kind: str
    owner: int
    selection: str


@dataclass
class Plan:
    seed: int
    arch: str
    gnu: bool
    count: int
    names: list
    # ARM64EC links: functions, and each object's machine.
    functions: list = field(default_factory=list)
    machines: list = field(default_factory=list)

    @property
    def prefix(self):
        return "_" if self.arch == "i686" else ""


def plan(rng, seed, arch, count, gnu):
    selections = [name for name in SELECTIONS if not (gnu and name == "largest")]
    kinds = ["strong", "comdat", "comdat", "weak", "weak-strong", "common", "common-strong", "absolute"]
    names = [Name(f"s{i}", rng.choice(kinds), rng.randrange(count), rng.choice(selections))
             for i in range(rng.randint(4, 10))]
    if rng.random() < 0.08:
        rng.choice(names).kind = "clash"
    return Plan(seed, arch, gnu, count, names)


def add_ec_functions(plan, rng):
    """Mixed x64 and ARM64EC objects, and functions some of them define."""
    plan.machines = ["x86_64", *(rng.choice(["x86_64", "arm64ec", "arm64ec"]) for _ in range(plan.count - 1))]
    plan.functions = [Name(f"f{i}", rng.choice(["strong", "comdat"]), rng.randrange(plan.count), "discard")
                      for i in range(rng.randint(1, 4))]


def form(name, index, rng, gnu):
    """How object `index` declares `name`: a definition's form, "undefined-weak" or None."""
    own, chance = name.owner == index, rng.random()
    match name.kind:
        case "clash":
            return "strong" if own or chance < 0.5 else None
        case "strong" | "absolute":
            return name.kind if own else None
        case "comdat":
            return "comdat" if own or chance < 0.5 and name.selection != "one_only" else None
        case "common":
            return "common" if own or chance < 0.4 else None
        case "common-strong":
            return "strong" if own else "common" if chance < 0.4 else None
        case "weak" | "weak-strong":
            if own:
                return "weak" if name.kind == "weak" else "strong"
            # lld-link rejects a second weak default; GNU ld takes the first.
            if gnu and chance < 0.12:
                return "weak"
            return "undefined-weak" if chance < 0.6 else None


def object_source(plan, index, structure=0, edit=0):
    """Object `index`'s assembly. `structure` rerolls what it defines and
    `edit` changes its contents, for relinks."""
    rng = random.Random(f"{plan.seed}/{index}/{structure}")
    writer = Writer(plan, index, rng, IDS_PER_OBJECT * (index + 1) + structure % 6 * 70)
    for name in rng.sample(plan.names, len(plan.names)):
        writer.declare(name)
    for function in plan.functions:
        writer.function(function)
    writer.table()
    if index == 0:
        entry = plan.prefix + "entry"
        writer.lines += [".text", f".globl {entry}", f"{entry}:", "ret"]
    if edit:
        edit_lines(writer.lines, random.Random(f"{plan.seed}/{index}/{structure}/{edit}"))
    return "\n".join(writer.lines) + "\n"


class Writer:
    def __init__(self, plan, index, rng, first_id):
        self.plan, self.index, self.rng, self.next_id = plan, index, rng, first_id
        self.defined = set()
        self.lines = []
        if plan.gnu:
            # GNU ld's --gc-sections drops an object no name reaches.
            self.lines += [".text", f".globl {plan.prefix}object{index}", f"{plan.prefix}object{index}:"]
        elif plan.arch == "i686":
            self.lines += ['.globl "@feat.00"', '.set "@feat.00", 1']

    def word(self):
        self.next_id += 1
        return f".long {ID | self.next_id}"

    def section(self):
        return f".section {self.rng.choice(GNU_SECTIONS if self.plan.gnu else SECTIONS)}"

    def comdat(self, selection, symbol):
        name, flags = self.section().split(" ")[1].split(",")
        if not self.plan.gnu:
            return [f".section {name},{flags},{selection},{symbol}"]
        # GNU as keys a COMDAT by its section name: every copy needs the same.
        flags = {".data": '"dw"', ".rdata": '"dr"', ".text": '"x"', ".foo": '"dw"'}
        name = list(flags)[zlib.crc32(symbol.encode()) % 4]
        return [f".section {name}${symbol.removeprefix('_')},{flags[name]}", f".linkonce {selection}"]

    def associative(self, symbol):
        if self.plan.gnu:
            # Without a symbol of its own GNU ld cannot tell that it is a COMDAT.
            return [f'.section .xdata${symbol.removeprefix("_")},"dr"', ".linkonce discard",
                    f".globl {symbol}_data", f"{symbol}_data:"]
        return [f'.section .xd${self.rng.choice("ab")},"dr",associative,{symbol}']

    def declare(self, name):
        rng, symbol, lines = self.rng, self.plan.prefix + name.text, self.lines
        match form(name, self.index, rng, self.plan.gnu):
            case "strong":
                lines += [self.section(), ".p2align 2", f".globl {symbol}", f"{symbol}:", self.word()]
            case "comdat":
                same = name.selection == "same_contents"
                body = [f".long {ID | self.plan.names.index(name)}"] if same else [self.word()]
                if name.selection == "largest" or name.selection == "discard" and rng.random() < 0.15:
                    body.append(f".zero {4 * rng.randint(0, 4)}")
                lines += [*self.comdat(name.selection, symbol), ".p2align 2", f".globl {symbol}", f"{symbol}:", *body]
                if rng.random() < 0.5:
                    lines += [*self.associative(symbol), ".p2align 2", self.word(), ".long 7"]
            case "common":
                alignment = f",{rng.randint(0, 4)}" if rng.random() < 0.5 else ""
                lines.append(f".comm {symbol},{rng.choice([1, 4, 16, 64])}{alignment}")
            case "weak":
                self.weak(name, symbol)
            case "absolute":
                values = [1, 0x1234, 0x7FFF0000] if self.plan.gnu else [1, 0x1234]
                lines += [f".globl {symbol}", f".set {symbol}, {rng.choice(values)}"]
            case "undefined-weak":
                lines.append(f".weak {symbol}")

    def weak(self, name, symbol):
        """A weak definition: in place, over a private default, or over another name."""
        style = "in place" if self.plan.gnu else self.rng.choice(["in place", "private", "private", "other", "other"])
        others = [other for other in self.plan.names if other is not name and other.kind != "common"]
        if style == "other" and others:
            self.lines += [f".weak {symbol}", f".set {symbol}, {self.plan.prefix}{self.rng.choice(others).text}"]
        elif style == "in place":
            self.lines += [self.section(), ".p2align 2", f".weak {symbol}", f"{symbol}:", self.word()]
        else:
            label = f"L{symbol}_default"
            self.lines += [self.section(), ".p2align 2", f"{label}:", self.word(), f".weak {symbol}",
                           f".set {symbol}, {label}"]

    def function(self, function):
        """An x64 body `f`, or an ARM64EC `#f` with the anti-dependency
        alias `f` and the entry thunk compilers emit."""
        if not form(function, self.index, self.rng, False):
            return
        name = function.text
        self.defined.add(name)
        comdat = function.kind == "comdat"
        if self.plan.machines[self.index] != "arm64ec":
            section = f'.section .text,"xr",discard,{name}' if comdat else ".text"
            self.lines += [section, ".p2align 4", f".globl {name}", f"{name}:", self.word(), "ret"]
            return
        body = ID | IDS_PER_OBJECT * (self.index + 1) + EC_BODY + int(name[1:])
        section = f'.section .text,"xr",discard,"#{name}"' if comdat else ".text"
        self.lines += [section, ".p2align 4", f'.globl "#{name}"', f'.def "#{name}"', ".scl 2", ".type 32", ".endef",
                       f'"#{name}":', f".long {body}", "ret", f".weak_anti_dep {name}", f'.set {name}, "#{name}"']
        if comdat and self.rng.random() < 0.6:
            thunk = f'"$ientry_{name}"'
            self.lines += [f'.section .wowthk$aa,"xr",discard,{thunk}', f".globl {thunk}", ".p2align 2", f"{thunk}:",
                           f".long {body + 0x40}", "ret", '.section .hybmp$x,"yi"', f'.symidx "#{name}"',
                           f".symidx {thunk}", ".word 1"]

    def table(self):
        """The rows of the names this object uses, all of them in the first."""
        plan, first = self.plan, self.index == 0
        self.lines += [f'.section .tab${self.index:02d},"dw"', ".p2align 3"]
        if first:
            self.lines += [f".globl {plan.prefix}tab", f"{plan.prefix}tab:"]
        for at, name in enumerate([*plan.names, *plan.functions]):
            if first or self.rng.random() < 0.3:
                if name in plan.functions and name.text not in self.defined and plan.machines[self.index] == "arm64ec":
                    # As compilers declare every function they do not define.
                    self.lines += [f".weak_anti_dep {name.text}", f'.set {name.text}, "#{name.text}"']
                self.row(at, name, relative=first and name.kind not in ("absolute", "weak"))

    def row(self, at, name, relative):
        symbol = self.plan.prefix + name.text
        target = symbol
        if name.text in self.defined and self.plan.machines[self.index] == "arm64ec" and self.rng.random() < 0.5:
            target = f'"#{symbol}"'
        address = [f".long {target}", ".long 0"] if self.plan.arch == "i686" else [f".quad {target}"]
        if not relative:
            others = [".long 0, 0, 0, 0"]
        elif self.plan.gnu:
            others = [f".rva {symbol}", ".long 0, 0, 0"]
        else:
            others = [f".long {symbol}@IMGREL", f".secidx {symbol}", ".short 0", f".secrel32 {symbol}", ".long 0"]
        self.lines += [f".long {ROW + at}, {int(relative)}", *address, *others]


def edit_lines(lines, rng):
    """Change contents, sizes and sections as an edited source would."""
    for _ in range(rng.randint(1, 2)):
        words = [i for i, line in enumerate(lines) if re.fullmatch(r"\.long 3\d{9}", line)]
        chance = rng.random()
        if chance < 0.35 and words:
            lines.insert(rng.choice(words) + 1, f".long {rng.randrange(1, 99)}")
        elif chance < 0.5:
            lines[:] = [line for line in lines if not line.startswith(".zero")]
        elif chance < 0.6:
            size = rng.choice([2, 8, 128])
            lines[:] = [re.sub(r"(\.comm \w+),\d+", rf"\1,{size}", line) for line in lines]
        elif chance < 0.75:
            lines += [f'.section .new${rng.randint(0, 3)},"dr"', f".long {rng.randrange(99)}"]
        elif chance < 0.9:
            lines += [".text", ".long 0x90909090"]
        else:
            lines += ['.section .data,"dw"', ".p2align 4", ".long 5"]


DATA_LAYOUTS = {
    "x86_64": "e-m:w-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128",
    "i686": "e-m:x-p:32:32-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32-a:0:32-S32",
}


@dataclass
class IrName(Name):
    function: bool = False


def ir_plan(rng, seed, arch, count):
    kinds = ["strong", "strong", "inline", "inline", "exported-inline", "weak", "common", "common-strong",
             "undefined-weak", "alias"]
    names = [IrName(f"s{i}", rng.choice(kinds), rng.randrange(count), "any", rng.random() < 0.5)
             for i in range(rng.randint(3, 9))]
    return Plan(seed, arch, False, count, names)


def ir_source(plan, index):
    """Object `index` as LLVM IR, compiled to bitcode or to a native object."""
    rng = random.Random(f"{plan.seed}/{index}")
    out = [f'target datalayout = "{DATA_LAYOUTS[plan.arch]}"',
           f'target triple = "{plan.arch}-pc-windows-msvc19.29.0"']
    next_id = IDS_PER_OBJECT * (index + 1)
    defined, calls = set(), []

    def define(name, linkage="", comdat=False):
        nonlocal next_id
        next_id += 1
        value = (ID | next_id) - (1 << 32)
        symbol = name.text
        if comdat:
            out.append(f"${symbol} = comdat any")
        defined.add(symbol)
        if name.kind == "alias":
            target = f"target_{symbol}"
            out.append(f"define internal i32 @{target}() noinline {{ ret i32 {value} }}" if name.function
                       else f"@{target} = internal global i32 {value}")
            out.append(f"@{symbol} = alias {'i32 ()' if name.function else 'i32'}, ptr @{target}")
        elif name.function:
            out.append(f"define {linkage} i32 @{symbol}() noinline {'comdat' if comdat else ''} {{ ret i32 {value} }}")
        else:
            out.append(f"@{symbol} = {linkage} global i32 {value}{', comdat' if comdat else ''}")

    used = [name for name in plan.names if index == 0 or rng.random() < 0.5]
    for name in plan.names:
        own, chance = name.owner == index, rng.random()
        match name.kind:
            case "strong" if own:
                define(name, rng.choice(["", "", "dllexport"]))
            # Each object that uses an inline function has its body.
            case "inline" if name in used:
                define(name, "linkonce_odr", comdat=True)
            case "exported-inline" if own or chance < 0.5:
                define(name, rng.choice(["weak_odr", "weak_odr dllexport"]), comdat=True)
            case "alias" if own:
                define(name)
            case "weak" if own:
                define(name, "weak")
            case "common-strong" if own:
                define(name)
            case "common" | "common-strong" if not name.function and (own or chance < 0.4):
                defined.add(name.text)
                out.append(f"@{name.text} = common global [{rng.choice([1, 4, 16])} x i32] zeroinitializer, "
                           f"align {rng.choice([4, 8, 16])}")
            case "common" if own:
                define(name)

    word = "i64" if plan.arch == "x86_64" else "i32"
    rows = []
    for at, name in enumerate(plan.names):
        if name not in used:
            continue
        weak = name.text not in defined and (name.kind == "undefined-weak" or rng.random() < 0.2)
        if name.text not in defined:
            linkage = "extern_weak" if weak else ""
            out.append(f"declare {linkage} i32 @{name.text}()" if name.function
                       else f"@{name.text} = {linkage or 'external'} global i32")
        rows.append((ROW + at, name.text))
        if name.kind in ("strong", "inline", "alias") and not weak and rng.random() < 0.25:
            # An undefined `__imp_` reference to a name the link defines.
            symbol = f'"\\01__imp__{name.text}"' if plan.arch == "i686" else f"__imp_{name.text}"
            out.append(f"@{symbol} = external global ptr")
            rows.append((ROW + 0x100 + at, symbol))
        if name.function and not weak and rng.random() < 0.5:
            calls.append(name.text)
    kept = []
    if rows:
        kept.append(f"tab{index}")
        row = f"{{{word}, ptr}}"
        values = ", ".join(f"{row} {{{word} {tag}, ptr @{symbol}}}" for tag, symbol in rows)
        out.append(f'@tab{index} = global [{len(rows)} x {row}] [{values}], section ".tab${index:02d}", align 8')
    if index == 0:
        kept.append("entry")
        out.append("define i32 @entry() { ret i32 0 }")
    if calls:
        out += [f"define i32 @use{index}() {{", *(f"%v{i} = call i32 @{name}()" for i, name in enumerate(calls)),
                f"ret i32 %v{len(calls) - 1}", "}"]
    if kept:
        out.append(f"@llvm.used = appending global [{len(kept)} x ptr] "
                   f"[{', '.join(f'ptr @{name}' for name in kept)}], section \"llvm.metadata\"")
    return "\n".join(out) + "\n"
