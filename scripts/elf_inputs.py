"""Checks of a linked ELF file against the objects its command line names.

elf_verify.py reads the output alone, so it cannot see what a link lost: a
section placed below its input's alignment, a destructor or an export that is
missing, a property note one input never agreed to. `check(args, cwd, path)`
compares the output with every relocatable object among `args` and returns
`(rule, message)` pairs, as elf_verify.check does.

Each rule claims only what holds for both GNU ld and LLD whatever the unread
inputs (archives, bitcode, shared libraries) hold, and says nothing when an
option may ask for something else.
"""

import bisect
import collections
import os
import shlex
import struct

from elf_facts import LINKER_SYMBOLS, Elf, NotElf

SHF_WRITE, SHF_ALLOC, SHF_EXEC, SHF_MERGE, SHF_LINK_ORDER, SHF_GROUP, SHF_TLS = (
    0x1, 0x2, 0x4, 0x10, 0x80, 0x200, 0x400)
SHF_EXCLUDE = 0x80000000
SHT_SYMTAB, SHT_DYNSYM, SHT_GROUP = 2, 11, 17
SHN_ABS, SHN_COMMON, STT_SECTION, STT_GNU_IFUNC = 0xFFF1, 0xFFF2, 3, 10
SHT_AARCH64_ATTRIBUTES = 0x70000003
EM_AARCH64, EM_RISCV, EM_LOONGARCH = 183, 243, 258
# Machines whose relaxation moves code within an input section.
RELAXES = (EM_RISCV, EM_LOONGARCH)
STARTUP = (".preinit_array", ".init_array", ".fini_array")
# Options whose separate value may name a file that is not linked.
VALUED = {"-o", "--output", "-T", "--script", "-dT", "--default-script", "-R", "--just-symbols",
          "-plugin", "--plugin", "-plugin-opt", "--plugin-opt", "-Map", "--Map", "-dynamic-linker",
          "--dynamic-linker", "-I", "-soname", "--soname", "-h", "-e", "--entry", "-L", "-m", "-z",
          "--version-script", "--dynamic-list", "--retain-symbols-file", "-u", "--undefined",
          "--defsym", "-defsym", "--exclude-libs", "-rpath", "--rpath", "-rpath-link", "--rpath-link",
          "--in-implib", "--out-implib", "--wrap", "-init", "-fini", "--symbol-ordering-file",
          "--dependency-file", "--reproduce", "-y", "-l", "-b", "--format", "--oformat", "-A"}
SCRIPTS = ("-T", "--script", "-dT", "--default-script")
PROGRAMS = ("-pie", "--pie", "-no-pie", "--no-pie", "-static-pie", "-r", "--relocatable")
EXPORT_LISTS = ("--version-script", "--dynamic-list", "--retain-symbols-file")
# Starts of `-z` keywords that set or clear bits of the feature property by hand.
FEATURE_KEYWORDS = ("ibt", "shstk", "cet", "force-", "bti", "pac", "gcs", "lam", "zicf")


class Link:
    """What the command line says, as far as the rules ask."""

    def __init__(self, args, cwd):
        self.cwd = cwd
        self.objects: list[tuple[str, Elf]] = []
        self.archives: list[str] = []
        self.libraries: list[str] = []
        self.dirs: list[str] = []
        self.keywords: list[str] = []
        self.assigned: set[str] = set()
        # Inputs whose contents the rules cannot read.
        self.opaque = self.shared = False
        self.scripted = self.lists = self.foreign = False
        self.args = list(self.expand(args, 0))
        # An address given by hand may be less aligned than its contents.
        self.placed = any(a.lstrip("-").startswith(("Ttext", "Tdata", "Tbss", "section-start")) for a in self.args)
        lazy, take = False, None
        for arg in self.args:
            if take is not None:
                self.option(take, arg)
                take = None
            elif arg in VALUED:
                take = arg
            elif arg in ("--start-lib", "-start-lib"):
                lazy = True
            elif arg in ("--end-lib", "-end-lib"):
                lazy = False
            elif arg.startswith("-"):
                self.joined(arg)
            else:
                self.file(arg, lazy)

    def expand(self, args, depth):
        for arg in args:
            path = os.path.join(self.cwd, arg[1:])
            if arg.startswith("@") and depth < 8 and os.path.isfile(path):
                with open(path, encoding="utf-8", errors="replace") as f:
                    text = f.read()
                try:
                    words = shlex.split(text)
                except ValueError:
                    self.opaque = self.scripted = self.lists = True
                    continue
                yield from self.expand(words, depth + 1)
            else:
                yield arg

    def joined(self, arg):
        name, equals, value = arg.partition("=")
        if equals:
            self.option("-" + name if name[:2] != "--" and "-" + name in VALUED else name, value)
        elif arg[:2] in ("-l", "-L", "-z", "-T", "-R") and arg[2:]:
            self.option(arg[:2], arg[2:])

    def option(self, name, value):
        if name in SCRIPTS:
            self.scripted = True
        elif name in EXPORT_LISTS:
            self.lists = True
        elif name in ("-b", "--format"):
            self.foreign |= value not in ("default", "elf") and not value.startswith("elf")
        elif name in ("--defsym", "-defsym"):
            self.assigned.add(value.partition("=")[0])
        elif name in ("-R", "--just-symbols"):
            self.opaque = True
        elif name == "-l":
            self.libraries.append(value)
        elif name == "-L":
            self.dirs.append(value)
        elif name == "-z":
            self.keywords.append(value.partition("=")[0])

    def file(self, name, lazy):
        path = os.path.join(self.cwd, name)
        try:
            with open(path, "rb") as f:
                data = f.read()
        except OSError:
            self.opaque = True
            return
        if data[:8] in (b"!<arch>\n", b"!<thin>\n"):
            self.archives.append(path)
            return
        try:
            elf = Elf(data)
        except (NotElf, struct.error, IndexError):
            # Bitcode, or a linker script.
            self.opaque = True
            self.scripted |= data[:4] not in (b"BC\xc0\xde", b"\xde\xc0\x17\x0b")
            return
        if elf.type != 1:
            self.shared = True
            return
        if lazy or any(s["name"].startswith(".gnu.lto_") for s in elf.sections):
            self.opaque = True
            return
        self.objects.append((name, elf))

    def given(self, *names):
        return any(arg in names for arg in self.args)

    def members(self):
        """Every member of the archives, or None where one cannot be read."""
        paths = list(self.archives)
        for library in self.libraries:
            name = library[1:] if library.startswith(":") else f"lib{library}.a"
            found = [p for d in self.dirs if os.path.isfile(p := os.path.join(self.cwd, d, name))]
            if not found:
                return None
            paths += found
        out = []
        for path in paths:
            with open(path, "rb") as f:
                data = f.read()
            if data[:8] != b"!<arch>\n":
                return None
            at = 8
            while at + 60 <= len(data):
                size = int(data[at + 48:at + 58])
                body = data[at + 60:at + 60 + size]
                if data[at:at + 16].rstrip() not in (b"/", b"//", b"/SYM64/"):
                    try:
                        out.append(Elf(body))
                    except NotElf:
                        return None
                at += 60 + size + (size & 1)
        return out


def named(elf):
    """The named symbols of an object, each with its section or None."""
    for table in elf.sections:
        if table["type"] == SHT_SYMTAB:
            for symbol in elf.symbols(table):
                if symbol["name"]:
                    index = symbol["shndx"]
                    yield symbol, elf.sections[index] if 0 < index < len(elf.sections) else None


def globals_of(elf):
    return (pair for pair in named(elf) if pair[0]["bind"])


def grouped(elf):
    """The sections in COMDAT groups, each with its group's signature."""
    out: dict[int, str] = {}
    for s in elf.sections:
        if s["type"] == SHT_GROUP and elf.u("I", s["offset"])[0] & 1:
            signature = elf.symbols(elf.sections[s["link"]])[s["info"]]
            name = signature["name"]
            if signature["type"] == STT_SECTION and signature["shndx"] < len(elf.sections):
                name = elf.sections[signature["shndx"]]["name"]
            for i in range(1, s["size"] // 4):
                out[elf.u("I", s["offset"] + 4 * i)[0]] = name
    return out


def properties(elf):
    """Each `.note.gnu.property` entry's value; a file's own notes combine."""
    out: dict[int, int] = {}
    word = 8 if elf.is64 else 4
    for s in elf.sections:
        if s["name"] != ".note.gnu.property" or s["flags"] & 0x800:
            continue
        at, end = s["offset"], s["offset"] + s["size"]
        while at + 16 <= end:
            name, size, kind = elf.u("III", at)
            body = at + 12 + (name + 3 & ~3)
            if kind == 5 and elf.data[at + 12:at + 16] == b"GNU\0":
                entry = body
                while entry + 8 <= body + size:
                    typ, length = elf.u("II", entry)
                    if length == 4:
                        out[typ] = out.get(typ, 0) | elf.u("I", entry + 8)[0]
                    entry += 8 + (length + word - 1 & -word)
            at = body + (size + word - 1 & -word)
    return out


class Inputs:
    def __init__(self, link, output):
        self.link, self.elf = link, output
        self.problems: list[tuple[str, str]] = []

    def bad(self, rule, message):
        self.problems.append((rule, message))

    def output_symbols(self, *kinds):
        return ((symbol["name"].partition("@")[0], symbol) for table in self.elf.sections
                if table["type"] in kinds for symbol in self.elf.symbols(table) if symbol["shndx"])

    def alignment(self):
        """A definition keeps the alignment its input section gave it, and
        its output section claims at least that."""
        elf, link = self.elf, self.link
        if link.scripted or link.opaque or link.placed:
            return
        # A strong global wins over all but its like; the output's symbol of
        # another name is this one only if no other input defines the name.
        alone = not (link.archives or link.libraries)
        strong, defined, kept = (collections.Counter(names) for names in (
            (s["name"] for _, obj in link.objects for s, _ in named(obj) if s["shndx"] and s["bind"] == 1),
            (s["name"].partition("@")[0] for _, obj in link.objects for s, _ in named(obj) if s["shndx"]),
            (name for name, _ in self.output_symbols(SHT_SYMTAB))))
        found = dict(self.output_symbols(SHT_SYMTAB, SHT_DYNSYM))
        for path, obj in link.objects:
            for symbol, section in named(obj):
                name = symbol["name"]
                # An indirect function may stand at its PLT entry.
                if section is None or symbol["type"] in (STT_SECTION, STT_GNU_IFUNC) \
                        or name in link.assigned or name not in found:
                    continue
                if not (alone or symbol["bind"] == 1 and strong[name] == 1) or defined[name] != 1 or kept[name] > 1:
                    continue
                align, value = section["align"], symbol["value"]
                if align <= 1 or not section["size"] or not section["flags"] & SHF_ALLOC or section["flags"] & SHF_TLS \
                        or section["name"] == ".eh_frame":
                    continue
                if section["flags"] & SHF_MERGE:
                    # Merging moves each piece by itself.
                    align, value = min(align, value & -value or align), 0
                elif elf.machine in RELAXES and value:
                    continue
                at = found[name]
                if not 0 < at["shndx"] < len(elf.sections):
                    continue
                home = elf.sections[at["shndx"]]
                where = f"{name} of {path}({section['name']})"
                if (at["value"] - value) % align:
                    self.bad("input-alignment", f"{where} is at {at['value']:#x}, input offset "
                             f"{symbol['value']:#x}: its section wants alignment {align}")
                elif home["align"] < align:
                    self.bad("input-alignment", f"{home['name']} has alignment {home['align']} but "
                             f"holds {where}, which wants {align}")

    def startup_arrays(self):
        """No object's own constructors and destructors go missing."""
        if self.link.scripted or not self.elf.sections:
            return
        for family in STARTUP:
            def total(elf, family=family):
                return sum(s["size"] for s in elf.sections
                           if s["name"] == family or s["name"].startswith(family + ".")
                           if not s["flags"] & (SHF_GROUP | SHF_LINK_ORDER | SHF_EXCLUDE) and s["flags"] & SHF_ALLOC)
            want, have = sum(total(obj) for _, obj in self.link.objects), total(self.elf)
            if have < want:
                self.bad("startup-array", f"{family} has {have} bytes; the objects' own have {want}")

    def exports(self):
        """A shared library exports every definition nothing hides."""
        link = self.link
        if not link.given("-shared", "--shared", "-Bshareable") or link.given(*PROGRAMS) or link.scripted or link.lists or link.opaque:
            return
        exported = {name for name, _ in self.output_symbols(SHT_DYNSYM)}
        hidden = {s["name"] for _, obj in link.objects for s, _ in globals_of(obj) if s["vis"] in (1, 2)}
        lost, seen = {}, set()
        for path, obj in link.objects:
            groups = grouped(obj)
            for symbol, section in globals_of(obj):
                name = symbol["name"]
                # A shared library's definition may win over a common symbol.
                if section is None and symbol["shndx"] != SHN_ABS \
                        and (symbol["shndx"] != SHN_COMMON or link.shared or link.libraries):
                    continue
                # A descriptor in .opd goes with its code.
                if section is not None and (section["flags"] & SHF_EXCLUDE or not section["flags"] & SHF_ALLOC
                                            or section["name"] == ".opd"):
                    continue
                # An earlier group of the same signature takes this one's place.
                group = groups.get(symbol["shndx"])
                if name not in exported and name not in hidden and "@" not in name and group not in seen \
                        and name not in link.assigned and name not in LINKER_SYMBOLS:
                    lost.setdefault(name, (path, group))
            seen |= set(groups.values())
        members = link.members() if lost else []
        if members is None:
            return
        # An archive's visibility, or its own definition under --exclude-libs,
        # may be what decided, but not a copy of the same group.
        for member in members:
            groups = grouped(member)
            defined = {s["name"] for s, _ in globals_of(member) if s["shndx"]}
            for symbol, _ in globals_of(member):
                name = symbol["name"]
                if name in lost and (symbol["vis"] in (1, 2) or symbol["shndx"] and (
                        lost[name][1] is None or groups.get(symbol["shndx"]) != lost[name][1])):
                    del lost[name]
            for name in [name for name, (_, group) in lost.items() if group in groups.values() and name not in defined]:
                del lost[name]
        for name, (path, _) in lost.items():
            self.bad("lost-export", f"{name} of {path} is not in .dynsym")

    def gnu_properties(self):
        """A property every file must agree on needs every file."""
        given = [(path, properties(obj)) for path, obj in self.link.objects]
        alone = not (self.link.archives or self.link.libraries or self.link.opaque)
        # Build attributes say the same as AArch64's feature property.
        by_hand = any(k.startswith(FEATURE_KEYWORDS) for k in self.link.keywords) or self.elf.machine == EM_AARCH64 \
            and any(s["type"] == SHT_AARCH64_ATTRIBUTES for _, obj in self.link.objects for s in obj.sections)
        for typ, value in properties(self.elf).items():
            if 0xC0000000 <= typ < 0xC0008000:  # AND of all
                if by_hand:
                    continue
                for path, theirs in given:
                    if value & ~theirs.get(typ, 0):
                        self.bad("gnu-property", f"property {typ:#x} is {value:#x} but {path} has "
                                 f"{theirs.get(typ, 0):#x}")
            elif 0xC0010000 <= typ < 0xC0018000:  # OR of all, if all have it
                either = 0
                for path, theirs in given:
                    either |= theirs.get(typ, 0)
                    if typ not in theirs:
                        self.bad("gnu-property", f"property {typ:#x} is kept though {path} lacks it")
                if either & ~value or alone and either != value:
                    self.bad("gnu-property", f"property {typ:#x} is {value:#x}, not {either:#x}")

    def cortex_a53_843419(self):
        """`--fix-cortex-a53-843419` leaves none of the plainest sequences:
        ADRP in a page's last two words, a load or store, at most one more
        instruction, and a load or store through the ADRP's register."""
        elf = self.elf
        fix = [a for a in self.link.args if a.endswith("fix-cortex-a53-843419")]
        if elf.machine != EM_AARCH64 or not fix or "no-fix" in fix[-1]:
            return
        marks = sorted((s["value"], s["name"][:2] == "$x") for table in elf.sections if table["type"] == SHT_SYMTAB
                       for s in elf.symbols(table) if s["name"][:2] in ("$x", "$d") and not s["bind"])

        def memory(word):  # LDR or STR (immediate, unsigned offset)
            return word & 0x3B000000 == 0x39000000

        def branch(word):
            return word >> 26 & 31 == 5 or word >> 25 & 63 in (0x1A, 0x1B) or word >> 24 == 0x54 or word >> 25 == 0x6B

        for s in elf.sections:
            if s["flags"] & (SHF_ALLOC | SHF_EXEC) != SHF_ALLOC | SHF_EXEC or s["type"] == 8:
                continue
            for page in range(s["addr"] & ~0xFFF, s["addr"] + s["size"], 0x1000):
                for at in (page + 0xFF8, page + 0xFFC):
                    left = s["addr"] + s["size"] - at
                    if at < s["addr"] or at & 3 or left < 12:
                        continue
                    first, second, *rest = elf.u("I" * min(left // 4, 4), s["offset"] + at - s["addr"])
                    base = first & 31
                    if first & 0x9F000000 != 0x90000000 or not memory(second) \
                            or second >> 22 & 3 and not second >> 26 & 1 and second & 31 == base:
                        continue
                    if any(memory(w) and w >> 5 & 31 == base for w in rest[:1]) or len(rest) > 1 \
                            and not branch(rest[0]) and memory(rest[1]) and rest[1] >> 5 & 31 == base:
                        mark = bisect.bisect(marks, (at, True))
                        if mark and marks[mark - 1][1] and all(code or value >= at + 16 for value, code in marks[mark:mark + 4]):
                            self.bad("cortex-a53-843419", f"the sequence at {at:#x} is not fixed")


def check(args, cwd, path):
    with open(path, "rb") as f:
        data = f.read()
    try:
        output = Elf(data)
    except NotElf:
        return []
    link = Link(args, cwd)
    if output.type not in (2, 3) or link.foreign:
        return []
    checks = Inputs(link, output)
    for step in (checks.alignment, checks.startup_arrays, checks.exports, checks.gnu_properties,
                 checks.cortex_a53_843419):
        try:
            step()
        except (struct.error, IndexError, KeyError, ValueError):
            # An input that is malformed, as many tests' are, says nothing.
            continue
    return checks.problems
