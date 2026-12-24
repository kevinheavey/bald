"""Reference-free consistency checks for a linked ELF file.

Every check is a rule any correct linker output satisfies, whatever the
linker: segments map the sections they claim to, symbols lie inside their
sections, dynamic tags point at the tables they name, hash tables find every
exported symbol, version indices resolve, `.eh_frame_hdr` finds every FDE
`.eh_frame` holds, segments grant only what their sections need, relocations
stay inside their sections, and so on.

`check(path)` returns a list of `(rule, message)`; an empty list means the file
passed. Rules are named so that findings cluster by kind. Only the standard
library is used (see elf_facts.py).
"""

import re
import struct

from elf_facts import Elf, NotElf, PT, section_type

SHF_WRITE, SHF_ALLOC, SHF_EXEC = 0x1, 0x2, 0x4
SHF_MERGE, SHF_STRINGS, SHF_INFO_LINK, SHF_GROUP, SHF_TLS = 0x10, 0x20, 0x40, 0x200, 0x400
SHT_PROGBITS, SHT_SYMTAB, SHT_STRTAB, SHT_RELA, SHT_HASH = 1, 2, 3, 4, 5
SHT_DYNAMIC, SHT_NOTE, SHT_NOBITS, SHT_REL, SHT_DYNSYM = 6, 7, 8, 9, 11
SHT_INIT_ARRAY, SHT_FINI_ARRAY, SHT_PREINIT_ARRAY, SHT_GROUP = 14, 15, 16, 17
SHT_RELR, SHT_GNU_HASH, SHT_VERDEF, SHT_VERNEED, SHT_VERSYM = (
    19, 0x6FFFFFF6, 0x6FFFFFFD, 0x6FFFFFFE, 0x6FFFFFFF)
PT_LOAD, PT_DYNAMIC, PT_INTERP, PT_NOTE, PT_PHDR, PT_TLS = 1, 2, 3, 4, 6, 7
PT_GNU_EH_FRAME, PT_GNU_RELRO = 0x6474E550, 0x6474E552
EM_386, EM_PPC64, EM_X86_64, EM_ARM, EM_AARCH64, EM_AMDGPU, EM_RISCV = 3, 21, 62, 40, 183, 224, 243
EM_68K, EM_S390, EM_SH, EM_LOONGARCH = 4, 22, 42, 258
# Dynamic tags whose value is the address of a section of the given type.
DT_POINTERS = {
    5: ("DT_STRTAB", (SHT_STRTAB,)), 6: ("DT_SYMTAB", (SHT_DYNSYM,)),
    4: ("DT_HASH", (SHT_HASH,)), 0x6FFFFEF5: ("DT_GNU_HASH", (SHT_GNU_HASH,)),
    0x6FFFFFF0: ("DT_VERSYM", (SHT_VERSYM,)), 0x6FFFFFFC: ("DT_VERDEF", (SHT_VERDEF,)),
    0x6FFFFFFE: ("DT_VERNEED", (SHT_VERNEED,)),
}
# (address tag, size tag, name, section types) for ranges the tags describe.
DT_RANGES = [
    (7, 8, "DT_RELA", (SHT_RELA,)), (17, 18, "DT_REL", (SHT_REL,)),
    (23, 2, "DT_JMPREL", (SHT_RELA, SHT_REL)), (36, 35, "DT_RELR", (SHT_RELR,)),
    (25, 27, "DT_INIT_ARRAY", (SHT_INIT_ARRAY,)),
    (26, 28, "DT_FINI_ARRAY", (SHT_FINI_ARRAY,)),
    (32, 33, "DT_PREINIT_ARRAY", (SHT_PREINIT_ARRAY,)),
]
DT_STRINGS = {1: "DT_NEEDED", 14: "DT_SONAME", 15: "DT_RPATH", 29: "DT_RUNPATH"}
# R_*_RELATIVE and R_*_JUMP_SLOT per machine.
RELATIVE = {EM_X86_64: 8, EM_386: 8, EM_AARCH64: 1027, EM_ARM: 23, EM_RISCV: 3,
            EM_PPC64: 22, EM_AMDGPU: 13}
# R_*_JUMP_SLOT per machine: a slot lazy binding writes after startup.
JUMP_SLOT = {EM_X86_64: 7, EM_386: 7, EM_AARCH64: 1026, EM_ARM: 22, EM_RISCV: 5,
             EM_PPC64: 21, EM_68K: 21, EM_S390: 11, EM_SH: 164, EM_LOONGARCH: 5}
# The words .got.plt begins with, which only the loader writes, once.
GOTPLT_RESERVED = {EM_X86_64: 3, EM_386: 3, EM_AARCH64: 3, EM_RISCV: 2, EM_ARM: 3,
                   EM_68K: 3, EM_S390: 3, EM_SH: 3, EM_LOONGARCH: 2}
IRELATIVE = {EM_X86_64: 37, EM_386: 42, EM_AARCH64: 1032, EM_RISCV: 58, EM_ARM: 160,
             EM_S390: 61, EM_LOONGARCH: 12}
TLSDESC = {EM_X86_64: 36, EM_386: 41, EM_AARCH64: 1031, EM_RISCV: 12, EM_ARM: 13,
           EM_LOONGARCH: 14}
# Writable sections only the loader writes, which RELRO is for.
RELRO_SECTIONS = {".dynamic", ".got", ".data.rel.ro", ".bss.rel.ro", ".tdata"}
RELRO_TYPES = (SHT_INIT_ARRAY, SHT_FINI_ARRAY, SHT_PREINIT_ARRAY)
LINKER_NOTES = (".note.gnu.build-id", ".note.gnu.property")
# Layouts a linker script may ask for on purpose (GNU ld writes them too):
# overlapping or unsorted LOADs, NOBITS inside a LOAD's file image, sections
# outside every LOAD, and so on. verify-output.py skips these for scripted
# links unless asked to be strict.
SCRIPT_LAYOUT = {
    "load-order", "load-overlap", "load-congruence", "nobits-in-file",
    "section-unmapped", "segment-in-file", "segment-sizes", "phdr", "permissions",
    "section-addr-align", "section-offset", "section-past-filesz", "section-split",
    "section-overlap", "relro", "note-segment", "interp", "tls", "dynamic-range",
    "symbol-range", "function-in-data", "eh-frame", "arm-exidx", "note",
    "excess-permissions", "eh-frame-no-segment",
}
# Symbols of a removed output section move to a neighbour, as in GNU ld, so
# these flag a GNU-compatible choice as often as a defect.
MOVED_SYMBOLS = {"symbol-range", "function-in-data"}


# Both hashes run over a name's raw bytes: names need not be valid UTF-8,
# and a decoded name re-encodes differently.
def elf_hash(name):  # type: (bytes) -> int
    h = 0
    for c in name:
        h = ((h << 4) + c) & 0xFFFFFFFF
        g = h & 0xF0000000
        if g:
            h ^= g >> 24
        h &= ~g & 0xFFFFFFFF
    return h


def gnu_hash(name):  # type: (bytes) -> int
    h = 5381
    for c in name:
        h = (h * 33 + c) & 0xFFFFFFFF
    return h


class Checker:
    def __init__(self, elf):  # type: (Elf) -> None
        self.elf = elf
        self.problems: list[tuple[str, str]] = []
        # Compressed sections cannot be read in place; leave them alone.
        self.secs = [s for s in elf.sections if s["idx"] and not s["flags"] & 0x800]
        self.final = elf.type in (2, 3)
        self.loads = [p for p in elf.segments if p["type"] == PT_LOAD]
        self.ptr = 8 if elf.is64 else 4

    def bad(self, rule, message):
        self.problems.append((rule, message))

    def by_type(self, typ):
        return [s for s in self.secs if s["type"] == typ]

    def section_at(self, addr, want=None):
        for s in self.secs:
            if s["flags"] & SHF_ALLOC and s["addr"] <= addr < s["addr"] + s["size"] \
                    and not (s["flags"] & SHF_TLS and s["type"] == SHT_NOBITS):
                if want is None or s["type"] in want:
                    return s
        return None

    def load_of(self, s):
        """The LOAD that maps `s`; with overlapping LOADs, the one whose file
        bytes are the section's."""
        hits = [p for p in self.loads if p["vaddr"] <= s["addr"] < p["vaddr"] + p["memsz"]]
        for p in hits:
            if s["type"] == SHT_NOBITS or s["offset"] == p["offset"] + s["addr"] - p["vaddr"]:
                return p
        return hits[0] if hits else None


    def structure(self):
        elf, size = self.elf, len(self.elf.data)
        for s in self.secs:
            name = s["name"]
            if s["type"] != SHT_NOBITS and s["offset"] + s["size"] > size:
                self.bad("section-in-file", f"{name} extends past the end of the file")
            if s["link"] >= len(elf.sections):
                self.bad("section-link", f"{name} sh_link {s['link']} is not a section")
            if s["align"] > 1 and s["align"] & (s["align"] - 1):
                self.bad("section-align", f"{name} alignment {s['align']} is not a power of two")
            if s["flags"] & SHF_ALLOC and s["align"] > 1 and s["addr"] % s["align"]:
                self.bad("section-addr-align",
                         f"{name} address {s['addr']:#x} is not {s['align']}-aligned")
            ent = {SHT_SYMTAB: 24 if elf.is64 else 16, SHT_DYNSYM: 24 if elf.is64 else 16,
                   SHT_RELA: 24 if elf.is64 else 12, SHT_REL: 16 if elf.is64 else 8,
                   SHT_DYNAMIC: 16 if elf.is64 else 8}.get(s["type"])
            if ent and s["entsize"] != ent:
                self.bad("entsize", f"{name} sh_entsize {s['entsize']}, expected {ent}")
            if ent and s["size"] % ent:
                self.bad("entsize", f"{name} size {s['size']:#x} is not a multiple of {ent}")
            if s["type"] in (SHT_SYMTAB, SHT_DYNSYM) and \
                    elf.sections[s["link"]]["type"] != SHT_STRTAB:
                self.bad("section-link", f"{name} sh_link is not a string table")
            if s["type"] in (SHT_REL, SHT_RELA):
                if s["link"] and elf.sections[s["link"]]["type"] not in (SHT_SYMTAB, SHT_DYNSYM):
                    self.bad("section-link", f"{name} sh_link is not a symbol table")
                if s["info"] >= len(elf.sections):
                    self.bad("section-link", f"{name} sh_info {s['info']} is not a section")
                elif s["info"] and not s["flags"] & SHF_INFO_LINK:
                    self.bad("info-link-flag", f"{name} sh_info names "
                             f"{elf.sections[s['info']]['name']} without SHF_INFO_LINK")
            if s["flags"] & SHF_MERGE:
                if s["entsize"] and s["size"] % s["entsize"]:
                    self.bad("merge-entsize", f"{name} size {s['size']:#x} is not a "
                             f"multiple of its entsize {s['entsize']}")
                # Downstream links parse a relocatable output's strings.
                if s["flags"] & SHF_STRINGS and s["size"] and s["type"] != SHT_NOBITS \
                        and not self.final:
                    width = s["entsize"] or 1
                    if elf.body(s)[-width:] != b"\0" * width:
                        self.bad("merge-strings", f"{name} does not end with a NUL")
            # Notes the linker writes itself; others are copied from inputs.
            if s["type"] == SHT_NOTE and s["name"] in LINKER_NOTES:
                self.notes(s["name"], elf.body(s), max(s["align"], 4))
        filed = sorted((s for s in self.secs if s["type"] != SHT_NOBITS and s["size"]),
                       key=lambda s: s["offset"])
        for a, b in zip(filed, filed[1:]):
            if a["offset"] + a["size"] > b["offset"]:
                self.bad("section-overlap", f"{a['name']} and {b['name']} overlap in the file")

    def notes(self, where, body, align):
        off = 0
        align = 8 if align >= 8 else 4
        while off < len(body):
            if off + 12 > len(body):
                self.bad("note", f"{where}: truncated note header at +{off:#x}")
                return
            namesz, descsz, _ = struct.unpack_from(self.elf.e + "III", body, off)
            off += 12 + ((namesz + align - 1) & -align) + ((descsz + align - 1) & -align)
            if off > len(body) + (align - 1):
                self.bad("note", f"{where}: note runs past the end of its section")
                return


    def segments(self):
        elf = self.elf
        if not self.final or not elf.segments:
            return
        size = len(elf.data)
        last = -1
        for i, p in enumerate(elf.segments):
            name = f"{PT.get(p['type'], hex(p['type']))}#{i}"
            if p["filesz"] > p["memsz"] and p["type"] != PT_PHDR:
                self.bad("segment-sizes", f"{name} p_filesz > p_memsz")
            if p["offset"] + p["filesz"] > size:
                self.bad("segment-in-file", f"{name} extends past the end of the file")
            if p["align"] > 1 and p["align"] & (p["align"] - 1):
                self.bad("segment-align", f"{name} p_align {p['align']:#x} is not a power of two")
            if p["type"] == PT_LOAD:
                if p["align"] > 1 and (p["offset"] - p["vaddr"]) % p["align"]:
                    self.bad("load-congruence", f"{name} p_offset {p['offset']:#x} is not "
                             f"congruent to p_vaddr {p['vaddr']:#x} modulo {p['align']:#x}")
                if p["vaddr"] < last:
                    self.bad("load-order", f"{name} p_vaddr {p['vaddr']:#x} is below the "
                             "previous LOAD's (PT_LOADs must ascend)")
                last = p["vaddr"]
        loads = sorted(self.loads, key=lambda p: p["vaddr"])
        for a, b in zip(loads, loads[1:]):
            # OVERLAY members share addresses but load from disjoint LMAs.
            overlay = not (a["paddr"] < b["paddr"] + b["memsz"]
                           and b["paddr"] < a["paddr"] + a["memsz"])
            if a["vaddr"] + a["memsz"] > b["vaddr"] and not overlay:
                self.bad("load-overlap", f"LOAD {a['vaddr']:#x}+{a['memsz']:#x} overlaps "
                         f"LOAD {b['vaddr']:#x}")
        for s in self.secs:
            if not s["flags"] & SHF_ALLOC or not s["size"]:
                continue
            tbss = s["flags"] & SHF_TLS and s["type"] == SHT_NOBITS
            if tbss:
                continue
            p = self.load_of(s)
            if p is None:
                if self.loads:
                    self.bad("section-unmapped", f"{s['name']} is in no PT_LOAD")
                continue
            end = s["addr"] + s["size"]
            if end > p["vaddr"] + p["memsz"]:
                self.bad("section-split", f"{s['name']} runs past the end of its LOAD")
            if s["type"] != SHT_NOBITS:
                if end > p["vaddr"] + p["filesz"]:
                    self.bad("section-past-filesz",
                             f"{s['name']} has file contents past its LOAD's p_filesz")
                elif s["offset"] != p["offset"] + s["addr"] - p["vaddr"]:
                    self.bad("section-offset",
                             f"{s['name']} is at file offset {s['offset']:#x}, but its "
                             f"LOAD maps that address from {p['offset'] + s['addr'] - p['vaddr']:#x}")
            elif s["addr"] < p["vaddr"] + p["filesz"]:
                self.bad("nobits-in-file", f"NOBITS {s['name']} lies inside its LOAD's "
                         "file image, so the loader maps file bytes over it instead of zeros")
            if s["align"] > p["align"] > 1:
                self.bad("section-align-load", f"{s['name']} alignment {s['align']:#x} exceeds "
                         f"its LOAD's p_align {p['align']:#x}")
            if s["flags"] & SHF_WRITE and not p["flags"] & 2:
                self.bad("permissions", f"writable {s['name']} is in a read-only LOAD")
            if s["flags"] & SHF_EXEC and not p["flags"] & 1:
                self.bad("permissions", f"executable {s['name']} is in a non-executable LOAD")
        self.excess_permissions()
        for i, p in enumerate(elf.segments):
            if p["type"] == PT_PHDR:
                # LLD reserves room for headers it later drops, so only a
                # table larger than PT_PHDR is an error.
                if p["offset"] != elf.phoff or p["filesz"] < elf.phnum * elf.phentsize:
                    self.bad("phdr", "PT_PHDR does not describe the program header table")
                if not any(q["vaddr"] <= p["vaddr"] and p["vaddr"] + p["memsz"]
                           <= q["vaddr"] + q["memsz"] for q in self.loads):
                    self.bad("phdr", "PT_PHDR is not inside a PT_LOAD")
                if any(q["type"] == PT_LOAD for q in elf.segments[:i]):
                    self.bad("phdr", "PT_PHDR follows a PT_LOAD")
            elif p["type"] == PT_INTERP:
                text = elf.data[p["offset"]:p["offset"] + p["filesz"]]
                if not text.endswith(b"\0"):
                    self.bad("interp", "PT_INTERP's string is not NUL-terminated")
                if not any(q["vaddr"] <= p["vaddr"] < q["vaddr"] + q["memsz"] for q in self.loads):
                    self.bad("interp", "PT_INTERP is not inside a PT_LOAD")
            elif p["type"] == PT_DYNAMIC:
                dyn = self.by_type(SHT_DYNAMIC)
                if dyn and (dyn[0]["addr"] != p["vaddr"] or dyn[0]["size"] != p["memsz"]):
                    self.bad("dynamic-segment", "PT_DYNAMIC does not match .dynamic")
            elif p["type"] == PT_GNU_EH_FRAME:
                hdr = [s for s in self.secs if s["name"] == ".eh_frame_hdr"]
                if hdr and (hdr[0]["addr"] != p["vaddr"] or hdr[0]["size"] != p["memsz"]):
                    self.bad("eh-frame-segment", "PT_GNU_EH_FRAME does not match .eh_frame_hdr")
            elif p["type"] == PT_TLS:
                self.tls_segment(p)
            elif p["type"] == PT_GNU_RELRO:
                self.relro(p)
            elif p["type"] == PT_NOTE:
                for s in self.secs:
                    if s["flags"] & SHF_ALLOC and s["size"] and s["type"] != SHT_NOTE and \
                            p["vaddr"] <= s["addr"] < p["vaddr"] + p["memsz"]:
                        self.bad("note-segment", f"PT_NOTE covers non-note {s['name']}")
        if not any(p["type"] == PT_GNU_EH_FRAME for p in elf.segments):
            for s in self.secs:
                if s["name"] == ".eh_frame_hdr" and s["flags"] & SHF_ALLOC and s["size"]:
                    self.bad("eh-frame-no-segment", "no PT_GNU_EH_FRAME names .eh_frame_hdr")
        tls = [s for s in self.secs if s["flags"] & SHF_TLS and s["flags"] & SHF_ALLOC
               and s["size"]]
        if tls and not any(p["type"] == PT_TLS for p in elf.segments) and self.loads:
            self.bad("tls", f"{tls[0]['name']} is TLS but there is no PT_TLS")

    def excess_permissions(self):
        """A LOAD may be written or run only where a section of it is."""
        for p in self.loads:
            end = p["vaddr"] + p["memsz"]
            # Empty sections count: linkers size a LOAD's permissions by them.
            held = [s for s in self.secs if s["flags"] & SHF_ALLOC
                    and p["vaddr"] <= s["addr"] <= end]
            if not held:
                continue
            where = f"LOAD {p['vaddr']:#x}+{p['memsz']:#x}"
            needless = [word for flag, word, need in ((2, "writable", SHF_WRITE), (1, "executable", SHF_EXEC))
                        if p["flags"] & flag and not any(s["flags"] & need for s in held)]
            for word in needless:
                self.bad("excess-permissions", f"{where} is {word}, but no section in it is")
            if p["flags"] & 3 == 3 and not needless and not any(
                    s["flags"] & (SHF_WRITE | SHF_EXEC) == SHF_WRITE | SHF_EXEC for s in held):
                self.bad("excess-permissions", f"{where} is both writable and executable, "
                         "but no section in it is both")

    def tls_segment(self, p):
        top = 1
        for s in self.secs:
            if not s["flags"] & SHF_TLS or not s["flags"] & SHF_ALLOC or not s["size"]:
                continue
            top = max(top, s["align"])
            if not (p["vaddr"] <= s["addr"]
                    and s["addr"] + s["size"] <= p["vaddr"] + p["memsz"]):
                self.bad("tls", f"{s['name']} lies outside PT_TLS")
            if s["type"] != SHT_NOBITS and s["addr"] + s["size"] > p["vaddr"] + p["filesz"]:
                self.bad("tls", f"{s['name']} has contents past PT_TLS's p_filesz")
        if p["align"] < top:
            self.bad("tls", f"PT_TLS p_align {p['align']:#x} is below its sections' {top:#x}")

    def relro(self, p):
        holder = [q for q in self.loads
                  if q["vaddr"] <= p["vaddr"] and p["vaddr"] + p["memsz"] <= q["vaddr"] + q["memsz"]]
        if not holder:
            # lld lets RELRO span two LOADs; only a gap is an error.
            if not any(q["vaddr"] <= p["vaddr"] < q["vaddr"] + q["memsz"] for q in self.loads):
                self.bad("relro", "PT_GNU_RELRO starts outside every PT_LOAD")
        if (p["vaddr"] + p["memsz"]) % 0x1000:
            self.bad("relro", f"PT_GNU_RELRO ends at {p['vaddr'] + p['memsz']:#x}, inside a page, "
                     "which the loader leaves writable")
        for s in self.secs:
            if not s["size"] or not s["flags"] & SHF_ALLOC:
                continue
            if s["flags"] & SHF_TLS and s["type"] == SHT_NOBITS:
                continue
            if p["vaddr"] <= s["addr"] < p["vaddr"] + p["memsz"]:
                name = s["name"]
                if name in (".data", ".bss", ".sdata", ".sbss") or (
                        name.startswith((".data.", ".bss.")) and ".rel.ro" not in name):
                    self.bad("relro", f"PT_GNU_RELRO covers {name}, which the program writes")
                if s["addr"] + s["size"] > p["vaddr"] + p["memsz"] and s["type"] != SHT_NOBITS \
                        and not self.lazy_plt_relro_prefix(p, s):
                    self.bad("relro", f"PT_GNU_RELRO ends inside {name}")
            elif self.wants_relro(s):
                self.bad("relro", f"PT_GNU_RELRO leaves out {s['name']}, which only the loader writes")

    def dynamic_tags(self):
        """The first value of each dynamic tag."""
        fmt, size = ("qQ", 16) if self.elf.is64 else ("iI", 8)
        tags = {}
        for dynamic in self.by_type(SHT_DYNAMIC):
            for offset in range(dynamic["offset"], dynamic["offset"] + dynamic["size"], size):
                tag, value = self.elf.u(fmt, offset)
                if tag == 0:
                    break
                tags.setdefault(tag, value)
        return tags

    def wants_relro(self, s):
        if not s["flags"] & SHF_WRITE:
            return False
        if s["type"] not in RELRO_TYPES and s["name"] not in RELRO_SECTIONS and \
                not s["name"].startswith((".data.rel.ro.", ".bss.rel.ro.")):
            return False
        # Slots bound at the first call must stay writable.
        slot = JUMP_SLOT.get(self.elf.machine)
        return s["name"] != ".got" or slot is not None and not any(
            kind == slot and s["addr"] <= offset < s["addr"] + s["size"]
            for table in self.by_type(SHT_RELA) + self.by_type(SHT_REL) if table["flags"] & SHF_ALLOC
            for offset, kind, _, _ in self.elf.relocations(table))

    def lazy_plt_relro_prefix(self, relro, section):
        """GNU ld protects .got.plt's reserved words, not its lazy slots.

        Keep this exception ABI-specific and prove its complete shape: the
        boundary is exactly after the reserved prefix, dynamic tags select
        lazy binding, and every slot they advertise stays writable.
        """
        elf = self.elf
        end = relro["vaddr"] + relro["memsz"]
        # x32's slots are as wide as x86-64's.
        width = 8 if elf.machine == EM_X86_64 else self.ptr
        slot, reserved = JUMP_SLOT.get(elf.machine), GOTPLT_RESERVED.get(elf.machine)
        if slot is None or reserved is None or section["name"] != ".got.plt" \
                or not section["flags"] & SHF_WRITE or end != section["addr"] + reserved * width:
            return False
        tags = self.dynamic_tags()
        if 24 in tags or tags.get(30, 0) & 8 or tags.get(0x6FFFFFFB, 0) & 1:
            return False  # DT_BIND_NOW / DF_BIND_NOW / DF_1_NOW
        # DT_PLTGOT must name this section, and DT_PLTREL the table's type.
        if tags.get(3) != section["addr"] or tags.get(20) not in (7, 17):
            return False
        table = next((s for s in self.by_type(SHT_RELA if tags[20] == 7 else SHT_REL)
                      if s["addr"] == tags.get(23) and s["size"] == tags.get(2)), None)
        load = self.load_of(section)
        if table is None or not table["size"] or load is None or not load["flags"] & 2:
            return False
        size = {(SHT_RELA, True): 24, (SHT_RELA, False): 12, (SHT_REL, False): 8}.get((table["type"], elf.is64))
        if table["entsize"] not in (0, size) or size is None or table["size"] % size \
                or not table["flags"] & SHF_ALLOC:
            return False
        records = elf.relocations(table)
        # Indirect functions, which the table may also list, are resolved
        # before the loader protects anything: their slots may be anywhere
        # but in the prefix.
        eager = [offset for offset, kind, _, _ in records if kind == IRELATIVE.get(elf.machine)]
        lazy = [row for row in records if row[1] != IRELATIVE.get(elf.machine)]
        return bool(lazy) and not any(section["addr"] <= offset < end for offset in eager) and all(
            (symbol if kind == slot else kind == TLSDESC.get(elf.machine)) and end <= offset
            and offset + width <= section["addr"] + section["size"]
            and offset % width == 0
            for offset, kind, symbol, _ in lazy)


    def symbols(self):
        elf = self.elf
        tls = next((p for p in elf.segments if p["type"] == PT_TLS), None)
        dyn_undef = set()
        for tab in self.by_type(SHT_DYNSYM):
            dyn_undef |= {s["name"] for s in elf.symbols(tab) if s["shndx"] == 0}
        for tab in self.by_type(SHT_SYMTAB) + self.by_type(SHT_DYNSYM):
            syms = elf.symbols(tab)
            first_global = next((i for i, s in enumerate(syms) if s["bind"] != 0), len(syms))
            if tab["info"] != first_global:
                self.bad("symtab-info", f"{tab['name']} sh_info {tab['info']}, but the first "
                         f"non-local symbol is {first_global}")
            if any(s["bind"] == 0 for s in syms[first_global:]):
                self.bad("symtab-order", f"{tab['name']} has a local symbol after a global")
            for s in syms[1:]:
                self.symbol(tab, s, tls, dyn_undef)

    def symbol(self, tab, sym, tls, dyn_undef):
        elf, name = self.elf, sym["name"] or "<unnamed>"
        idx = sym["shndx"]
        where = f"{tab['name']} {name}"
        if idx == 0:
            # .symtab may spell a versioned import `func@v1`; .dynsym says `func`.
            plain = sym["name"].split("@", 1)[0]
            if self.final and tab["type"] == SHT_SYMTAB and sym["value"] and \
                    plain not in dyn_undef and sym["bind"] != 2:
                self.bad("undefined-with-value",
                         f"{where} is undefined but has value {sym['value']:#x} "
                         "(a defined symbol written as undefined?)")
            return
        if 0xFF00 <= idx:
            return
        if idx >= len(elf.sections):
            self.bad("symbol-section", f"{where} section index {idx} is not a section")
            return
        s = elf.sections[idx]
        if sym["type"] == 4:  # STT_FILE
            return
        if not self.final:
            if s["type"] != SHT_GROUP and sym["value"] > s["size"]:
                self.bad("symbol-range", f"{where} value {sym['value']:#x} is past "
                         f"{s['name']}'s size {s['size']:#x}")
            return
        if not s["flags"] & SHF_ALLOC:
            return
        if sym["type"] == 6:  # STT_TLS: an offset in the TLS image
            if tls and sym["value"] > tls["memsz"] and elf.machine != EM_PPC64:
                self.bad("symbol-range", f"{where} TLS offset {sym['value']:#x} is past "
                         f"PT_TLS's size {tls['memsz']:#x}")
            return
        if s["flags"] & SHF_TLS:
            return
        # Script and --defsym assignments may put NOTYPE symbols anywhere.
        if sym["type"] != 0 and not s["addr"] <= sym["value"] <= s["addr"] + s["size"]:
            self.bad("symbol-range", f"{where} = {sym['value']:#x} is outside its section "
                     f"{s['name']} [{s['addr']:#x}, {s['addr'] + s['size']:#x})")
        if sym["type"] in (2, 10) and not s["flags"] & SHF_EXEC and elf.machine != EM_PPC64 \
                and s["type"] != SHT_NOBITS:
            self.bad("function-in-data", f"{where} is a function in non-executable {s['name']}")


    def dynamic(self):
        elf = self.elf
        dyn = self.by_type(SHT_DYNAMIC)
        if not dyn:
            return
        fmt, size = ("qQ", 16) if elf.is64 else ("iI", 8)
        tags = []
        for i in range(dyn[0]["size"] // size):
            tag, val = elf.u(fmt, dyn[0]["offset"] + i * size)
            if tag == 0:
                break
            tags.append((tag, val))
        first = {}
        for tag, val in tags:
            first.setdefault(tag, val)
        for tag, (name, types) in DT_POINTERS.items():
            if tag in first:
                s = self.section_at(first[tag], types)
                if s is None or s["addr"] != first[tag]:
                    self.bad("dynamic-pointer", f"{name} {first[tag]:#x} is not the start "
                             f"of a {'/'.join(section_type(t) for t in types)} section")
        # The loader finds a table by its tag alone.
        for tag, (name, types) in DT_POINTERS.items():
            if tag not in first:
                for s in self.secs:
                    if s["type"] in types and s["type"] != SHT_STRTAB and s["flags"] & SHF_ALLOC and s["size"]:
                        self.bad("dynamic-pointer", f"no {name} names {s['name']}")
        strsz = first.get(10)
        for tag, val in tags:
            if tag in DT_STRINGS and strsz is not None and val >= strsz:
                self.bad("dynamic-string", f"{DT_STRINGS[tag]} offset {val} is past DT_STRSZ")
        for addr_tag, size_tag, name, types in DT_RANGES:
            if addr_tag not in first:
                continue
            start, length = first[addr_tag], first.get(size_tag, 0)
            covered = 0
            for s in sorted(self.secs, key=lambda s: s["addr"]):
                if s["type"] in types and s["flags"] & SHF_ALLOC and \
                        start <= s["addr"] and s["addr"] + s["size"] <= start + length:
                    covered += s["size"]
            if covered != length:
                self.bad("dynamic-range", f"{name} [{start:#x}, +{length:#x}) is not "
                         f"exactly a run of {'/'.join(section_type(t) for t in types)} sections")
        textrel = 22 in first or first.get(30, 0) & 4
        self.dynamic_relocs(first, textrel)
        if 0x6FFFFFF9 in first or 0x6FFFFFFA in first:  # DT_RELACOUNT / DT_RELCOUNT
            count = first.get(0x6FFFFFF9, first.get(0x6FFFFFFA))
            rtab = first.get(7, first.get(17))
            sec = self.section_at(rtab) if rtab is not None else None
            rel = RELATIVE.get(elf.machine)
            if sec is not None and rel is not None:
                recs = elf.relocations(sec)
                if count > len(recs) or any(r[1] != rel for r in recs[:count]):
                    self.bad("relcount", f"DT_REL(A)COUNT {count} does not match the leading "
                             "RELATIVE relocations")

    def dynamic_relocs(self, tags, textrel):
        elf = self.elf
        dynsym = self.by_type(SHT_DYNSYM)
        nsyms = dynsym[0]["size"] // dynsym[0]["entsize"] if dynsym and dynsym[0]["entsize"] else 0
        rel = RELATIVE.get(elf.machine)
        for s in self.secs:
            if s["type"] not in (SHT_REL, SHT_RELA) or not s["flags"] & SHF_ALLOC:
                continue
            for off, typ, sym, _ in elf.relocations(s):
                target = self.section_at(off)
                where = f"{s['name']} {typ} at {off:#x}"
                if target is None:
                    self.bad("reloc-target", f"{where} is in no allocated section")
                    continue
                if not target["flags"] & SHF_WRITE and not textrel:
                    self.bad("textrel", f"{where} writes read-only {target['name']} "
                             "without DT_TEXTREL")
                if sym >= max(nsyms, 1):
                    self.bad("reloc-symbol", f"{where} symbol index {sym} is past .dynsym")
                if typ == rel and sym:
                    self.bad("reloc-symbol", f"{where} RELATIVE has a symbol")
        for s in self.by_type(SHT_RELR):
            for addr in self.relr(s):
                target = self.section_at(addr)
                if target is None:
                    self.bad("relr", f"{s['name']} relocates {addr:#x}, in no allocated section")
                elif not target["flags"] & SHF_WRITE and not textrel:
                    self.bad("relr", f"{s['name']} relocates read-only {target['name']}")

    def relr(self, s):
        elf, word = self.elf, self.ptr
        fmt = "Q" if elf.is64 else "I"
        out, base = [], 0
        for i in range(s["size"] // word):
            entry = elf.u(fmt, s["offset"] + i * word)[0]
            if entry & 1 == 0:
                out.append(entry)
                base = entry + word
            else:
                bits, j = entry >> 1, 0
                while bits:
                    if bits & 1:
                        out.append(base + j * word)
                    bits >>= 1
                    j += 1
                base += (word * 8 - 1) * word
            if len(out) > 1_000_000:
                break
        return out


    def hashes(self):  # type: () -> None
        elf = self.elf
        dynsym = self.by_type(SHT_DYNSYM)
        if not dynsym:
            return
        syms = elf.symbols(dynsym[0])
        # Nothing looks up a local, such as the section symbols GNU ld keeps.
        defined = [i for i, s in enumerate(syms) if s["bind"] != 0 and s["shndx"] != 0]
        for h in self.by_type(SHT_HASH):
            if elf.sections[h["link"]] is not dynsym[0]:
                continue
            # A script's empty `.hash` under --hash-style=gnu holds no table
            # (GNU ld keeps it so, and writes no DT_HASH): nothing to check.
            if h["size"] == 0:
                continue
            w = 8 if h["entsize"] == 8 else 4  # s390x and Alpha use 8
            fmt = "Q" if w == 8 else "I"
            nbucket, nchain = elf.u(fmt + fmt, h["offset"])
            if nchain != len(syms):
                self.bad("sysv-hash", f".hash nchain {nchain} != {len(syms)} dynamic symbols")
                continue
            base = h["offset"] + 2 * w
            for i in defined:
                b = elf_hash(elf.cbytes(syms[i]["name_at"])) % nbucket if nbucket else 0
                j, steps = elf.u(fmt, base + b * w)[0] if nbucket else 0, 0
                while j and j != i and steps <= nchain:
                    j = elf.u(fmt, base + (nbucket + j) * w)[0]
                    steps += 1
                if j != i:
                    self.bad("sysv-hash", f".hash cannot find {syms[i]['name']}")
        for h in self.by_type(SHT_GNU_HASH):
            if elf.sections[h["link"]] is not dynsym[0]:
                continue
            nbucket, symoff, bloom_size, shift = elf.u("IIII", h["offset"])
            bloom = h["offset"] + 16
            buckets = bloom + bloom_size * self.ptr
            chains = buckets + nbucket * 4
            bits = self.ptr * 8
            fmt = "Q" if elf.is64 else "I"
            for i in defined:
                name = syms[i]["name"]
                if i < symoff:
                    self.bad("gnu-hash", f".gnu.hash leaves out {name}")
                    continue
                hv = gnu_hash(elf.cbytes(syms[i]["name_at"]))
                if bloom_size:
                    wv = elf.u(fmt, bloom + ((hv // bits) % bloom_size) * self.ptr)[0]
                    if not (wv >> (hv % bits)) & 1 or not (wv >> ((hv >> shift) % bits)) & 1:
                        self.bad("gnu-hash", f".gnu.hash bloom filter rejects {name}")
                        continue
                j = elf.u("I", buckets + (hv % nbucket) * 4)[0] if nbucket else 0
                found = False
                while j and j >= symoff and j < len(syms):
                    ch = elf.u("I", chains + (j - symoff) * 4)[0]
                    if ch | 1 == hv | 1 and j == i:
                        found = True
                        break
                    if ch & 1:
                        break
                    j += 1
                if not found:
                    self.bad("gnu-hash", f".gnu.hash cannot find {name}")


    def versions(self):  # type: () -> None
        elf = self.elf
        versym = self.by_type(SHT_VERSYM)
        dynsym = self.by_type(SHT_DYNSYM)
        if not versym or not dynsym:
            return
        n = dynsym[0]["size"] // (24 if elf.is64 else 16)
        if versym[0]["size"] // 2 != n:
            self.bad("versym", f".gnu.version has {versym[0]['size'] // 2} entries for {n} symbols")
        known = {0, 1}
        weak = {}
        for s in self.by_type(SHT_VERDEF):
            strtab = elf.sections[s["link"]]
            off = s["offset"]
            for k in range(s["info"]):
                _, flags, ndx, cnt, h, aux, nxt = elf.u("HHHHIII", off)
                known.add(ndx)
                if k == 0 and not flags & 1:
                    self.bad("verdef", "the first verdef entry lacks VER_FLG_BASE")
                if cnt:
                    at = strtab["offset"] + elf.u("I", off + aux)[0]
                    if elf_hash(elf.cbytes(at)) != h:
                        self.bad("verdef", f"verdef {elf.cstr(at)} hash {h:#x} != {elf_hash(elf.cbytes(at)):#x}")
                if not nxt:
                    break
                off += nxt
        for s in self.by_type(SHT_VERNEED):
            strtab = elf.sections[s["link"]]
            off = s["offset"]
            for _ in range(s["info"]):
                _, cnt, _, aux, nxt = elf.u("HHIII", off)
                a = off + aux
                for _ in range(cnt):
                    h, flags, other, name, anext = elf.u("IHHII", a)
                    known.add(other & 0x7FFF)
                    at = strtab["offset"] + name
                    if elf_hash(elf.cbytes(at)) != h:
                        self.bad("verneed", f"vernaux {elf.cstr(at)} hash {h:#x} != {elf_hash(elf.cbytes(at)):#x}")
                    if flags & 2:
                        weak[other & 0x7FFF] = elf.cstr(at)
                    if not anext:
                        break
                    a += anext
                if not nxt:
                    break
                off += nxt
        syms = elf.symbols(dynsym[0])
        for i in range(min(n, versym[0]["size"] // 2)):
            v = elf.u("H", versym[0]["offset"] + 2 * i)[0] & 0x7FFF
            if v not in known:
                self.bad("versym", f"{syms[i]['name']} has version index {v}, defined nowhere")
            if v in weak and syms[i]["bind"] != 2 and not syms[i]["shndx"]:
                self.bad("verneed-weak", f"{syms[i]['name']} needs version {weak[v]}, whose absence "
                         "VER_FLG_WEAK excuses")


    def fde_encoding(self, body, at):
        """The pointer encoding a CIE gives its FDEs, or None if unknown."""
        def leb():
            nonlocal at
            while body[at] & 0x80:
                at += 1
            at += 1

        version = body[at + 8]
        end = body.index(b"\0", at + 9)
        augmentation = body[at + 9:end]
        at = end + 1
        if version not in (1, 3) or augmentation.startswith(b"eh"):
            return None
        leb()  # code alignment
        leb()  # data alignment
        if version == 1:
            at += 1  # return address register
        else:
            leb()
        if not augmentation.startswith(b"z"):
            return None if augmentation else 0
        leb()  # augmentation length
        for c in augmentation[1:]:
            if c == ord("R"):
                return body[at]
            if c == ord("L"):
                at += 1
            elif c == ord("P"):
                size = {0: self.ptr, 2: 2, 3: 4, 4: 8}.get(body[at] & 7)
                if size is None or body[at] & 0x70 == 0x50:
                    return None
                at += 1 + size
            elif c not in b"SBG":
                return None
        return 0

    def fde_range(self, section, body, fde, encoding):
        """The address an FDE's code starts at and its length, or None if its
        encoding is not decoded."""
        native = "Q" if self.elf.is64 else "I"
        size, fmt = {0: (self.ptr, native), 2: (2, "H"), 3: (4, "I"), 4: (8, "Q"),
                     10: (2, "h"), 11: (4, "i"), 12: (8, "q")}.get(encoding & 15, (0, ""))
        if not size or encoding & 0xF0 not in (0, 0x10):
            return None
        start = struct.unpack_from(self.elf.e + fmt, body, fde + 8)[0]
        if encoding & 0x10:
            start += section["addr"] + fde + 8
        length = struct.unpack_from(self.elf.e + fmt.upper(), body, fde + 8 + size)[0]
        return start & ((1 << 8 * self.ptr) - 1), length

    def eh_frame(self):
        elf = self.elf
        frames = [s for s in self.secs if s["name"] == ".eh_frame" and s["type"] != SHT_NOBITS]
        if not frames or not self.final:
            return
        s = frames[0]
        body, off, cies, fdes = elf.body(s), 0, {}, {}
        while off + 4 <= len(body):
            length = struct.unpack_from(elf.e + "I", body, off)[0]
            if length == 0:
                break
            if length == 0xFFFFFFFF:
                return  # 64-bit DWARF; not checked
            if off + 4 + length > len(body):
                self.bad("eh-frame", f".eh_frame record at +{off:#x} runs past the section")
                return
            cie_id = struct.unpack_from(elf.e + "I", body, off + 4)[0]
            if cie_id == 0:
                cies[off] = self.fde_encoding(body, off)
            else:
                cie = off + 4 - cie_id
                if cie not in cies:
                    self.bad("eh-frame", f".eh_frame FDE at +{off:#x} points to +{cie:#x}, "
                             "which is not a CIE before it")
                encoding = cies.get(cie)
                fdes[s["addr"] + off] = None if encoding is None else \
                    self.fde_range(s, body, off, encoding)
            off += 4 + length
        hdr = [h for h in self.secs if h["name"] == ".eh_frame_hdr"]
        if not hdr:
            return
        h = hdr[0]
        data = elf.body(h)
        if len(data) < 4 or data[0] != 1:
            self.bad("eh-frame-hdr", ".eh_frame_hdr version is not 1")
            return
        ptr_enc, count_enc, table_enc = data[1], data[2], data[3]
        if (ptr_enc, count_enc, table_enc) != (0x1B, 0x03, 0x3B) or len(data) < 12:
            return  # only the encoding every linker uses is decoded
        frame_ptr = h["addr"] + 4 + struct.unpack_from(elf.e + "i", data, 4)[0]
        count = struct.unpack_from(elf.e + "I", data, 8)[0]
        if frame_ptr != s["addr"]:
            self.bad("eh-frame-hdr", ".eh_frame_hdr's eh_frame_ptr is not .eh_frame")
        if 12 + 8 * count > len(data):
            self.bad("eh-frame-hdr", f".eh_frame_hdr fde_count {count} overruns the section")
            return
        prev = None
        found = set()
        for i in range(count):
            loc, fde = struct.unpack_from(elf.e + "ii", data, 12 + 8 * i)
            loc += h["addr"]
            fde += h["addr"]
            found.add(loc)
            if fde not in fdes:
                self.bad("eh-frame-hdr", f".eh_frame_hdr entry {i} points to {fde:#x}, "
                         "which is not an FDE")
            elif fdes[fde] is not None and fdes[fde][0] != loc:
                self.bad("eh-frame-hdr", f".eh_frame_hdr entry {i} starts at {loc:#x}, "
                         f"but its FDE at {fdes[fde][0]:#x}")
            if prev is not None and loc < prev:
                self.bad("eh-frame-hdr", ".eh_frame_hdr's table is not sorted")
                break
            prev = loc
        # Of several FDEs for one address (folded functions), one is enough,
        # and one of no length, as a patch leaves of code it moves, covers none.
        lost = sorted({known[0] for known in fdes.values() if known is not None and known[1]} - found)
        if lost:
            self.bad("eh-frame-hdr", f".eh_frame_hdr has no entry for {len(lost)} of "
                     f"{len(fdes)} FDEs, the first for {lost[0]:#x}")


    def static_relocs(self):
        elf = self.elf
        for s in self.secs:
            if s["type"] not in (SHT_REL, SHT_RELA) or s["flags"] & SHF_ALLOC:
                continue
            if not s["info"] or s["info"] >= len(elf.sections):
                continue
            target = elf.sections[s["info"]]
            if target["flags"] & 0x800:  # offsets are into the uncompressed bytes
                continue
            syms = elf.sections[s["link"]] if s["link"] < len(elf.sections) else None
            nsyms = syms["size"] // (24 if elf.is64 else 16) if syms else 0
            base = target["addr"] if self.final and target["flags"] & SHF_ALLOC else 0
            for off, typ, sym, _ in elf.relocations(s):
                where = f"{s['name']} type {typ} at {off:#x}"
                if sym >= max(nsyms, 1):
                    self.bad("reloc-symbol", f"{where}: symbol index {sym} is past {syms['name'] if syms else 'the symbol table'}")
                if typ and not base <= off < base + max(target["size"], 1):
                    self.bad("reloc-offset", f"{where} is outside {target['name']} "
                             f"[{base:#x}, {base + target['size']:#x})")
                if self.final and elf.machine == EM_X86_64 and typ in (41, 42) \
                        and base <= off < base + target["size"] and off - base >= 2:
                    at = target["offset"] + off - base
                    op = elf.data[at - 2]
                    if op in (0x8D, 0xC7, 0x81, 0xF7) or (op == 0x67 and typ == 41):
                        self.bad("emit-relocs-relaxed",
                                 f"{where}: GOTPCRELX kept for an instruction relaxed to "
                                 f"opcode {op:#x}; the record no longer describes it")

    def groups(self):
        elf = self.elf
        for s in self.by_type(SHT_GROUP):
            words = [elf.u("I", s["offset"] + 4 * i)[0] for i in range(s["size"] // 4)]
            for w in words[1:]:
                if w >= len(elf.sections):
                    self.bad("group", f"{s['name']} lists section {w}, which does not exist")
                elif not elf.sections[w]["flags"] & SHF_GROUP:
                    self.bad("group", f"{s['name']} member {elf.sections[w]['name']} "
                             "lacks SHF_GROUP")

    def arm_exidx(self):
        elf = self.elf
        if elf.machine != EM_ARM or not self.final:
            return
        for s in self.secs:
            if s["type"] != 0x70000001 or not s["size"]:
                continue
            prev = None
            for i in range(s["size"] // 8):
                word = elf.u("I", s["offset"] + 8 * i)[0]
                rel = word & 0x7FFFFFFF
                if rel & 0x40000000:
                    rel -= 0x80000000
                fn = (s["addr"] + 8 * i + rel) & 0xFFFFFFFF
                if prev is not None and fn <= prev:
                    self.bad("arm-exidx", f"{s['name']} entry {i} at {fn:#x} is not "
                             f"above the previous {prev:#x}")
                    break
                prev = fn

    def riscv_compressed(self):
        """Code whose mapping symbol names an ISA without C (as `.option
        norvc` makes the assembler write) has four-byte instructions only."""
        elf = self.elf
        if elf.machine != EM_RISCV or not self.final:
            return
        marks: dict[int, list[tuple[int, str]]] = {}
        for tab in self.by_type(SHT_SYMTAB):
            for sym in elf.symbols(tab):
                if sym["name"][:2] in ("$x", "$d") and not sym["bind"]:
                    marks.setdefault(sym["shndx"], []).append((sym["value"], sym["name"]))
        for index, found in marks.items():
            if index >= len(elf.sections) or elf.sections[index]["type"] == SHT_NOBITS:
                continue
            s = elf.sections[index]
            found.sort(key=lambda mark: mark[0])
            ends = [value for value, _ in found[1:]] + [s["addr"] + s["size"]]
            for (at, name), end in zip(found, ends, strict=True):
                if not name.startswith("$xrv") or re.search(r"(^\$xrv\d+[a-bd-z]*|_)(c|zca)(\d|_|$)", name):
                    continue
                while at + 2 <= end:
                    word = elf.u("H", s["offset"] + at - s["addr"])[0]
                    if not word:  # Padding up to the next input section.
                        break
                    if word & 3 != 3:
                        self.bad("riscv-norvc", f"{s['name']} has a compressed instruction at {at:#x}, under {name}")
                        break
                    at += 4


def check(path):
    with open(path, "rb") as f:
        data = f.read()
    try:
        elf = Elf(data)
    except NotElf:
        return None
    c = Checker(elf)
    for step in (c.structure, c.segments, c.symbols, c.dynamic, c.hashes,
                 c.versions, c.eh_frame, c.static_relocs, c.groups, c.arm_exidx,
                 c.riscv_compressed):
        try:
            step()
        except (struct.error, IndexError, KeyError, ZeroDivisionError) as e:
            c.bad("unreadable", f"{step.__name__}: {type(e).__name__}: {e}")
    return c.problems
