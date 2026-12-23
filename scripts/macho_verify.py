"""Reference-free consistency rules for Mach-O outputs (verify-output.py).

`check(path)` returns None when the file is not Mach-O, else a list of
(rule, message) pairs. Universal files are checked slice by slice. The
rules hold for every correct linker's output (ld64, ld-prime, ld64.lld):
load commands that fit, segments and sections that map their file bytes,
a __LINKEDIT that holds every linkedit blob once, symbol and indirect
tables that index what exists, fixups (dyld info opcodes or chained
fixups) whose locations lie in the image and whose binds name real imports, an export trie whose
addresses lie in sections, and a code signature whose page hashes match.
"""

import hashlib
import struct

MH_MAGIC, MH_MAGIC_64 = 0xFEEDFACE, 0xFEEDFACF
FAT_MAGIC, FAT_MAGIC_64 = 0xCAFEBABE, 0xCAFEBABF
MH_OBJECT, MH_EXECUTE, MH_DYLIB, MH_DYLINKER, MH_BUNDLE, MH_DSYM = 1, 2, 6, 7, 8, 0xA
CPU_ARM64, CPU_X86_64 = 0x0100000C, 0x01000007

LC_SEGMENT, LC_SEGMENT_64 = 0x1, 0x19
LC_SYMTAB, LC_DYSYMTAB, LC_UNIXTHREAD = 0x2, 0xB, 0x5
LC_LOAD_DYLIB, LC_ID_DYLIB, LC_LOAD_DYLINKER = 0xC, 0xD, 0xE
LC_UUID, LC_CODE_SIGNATURE = 0x1B, 0x1D
LC_DYLD_INFO, LC_DYLD_INFO_ONLY = 0x22, 0x80000022
LC_MAIN = 0x80000028
LC_FUNCTION_STARTS, LC_DATA_IN_CODE = 0x26, 0x29
LC_DYLD_EXPORTS_TRIE, LC_DYLD_CHAINED_FIXUPS = 0x80000033, 0x80000034
# Load commands naming a dylib: the name's offset is the first field.
DYLIB_COMMANDS = {LC_LOAD_DYLIB, LC_ID_DYLIB, 0x80000018, 0x8000001F, 0x20, 0x80000023}
STRING_COMMANDS = {LC_LOAD_DYLINKER: "LC_LOAD_DYLINKER", 0x8000001C: "LC_RPATH",
                   0xF: "LC_ID_DYLINKER", 0x27: "LC_DYLD_ENVIRONMENT"}
LINKEDIT_DATA = {LC_CODE_SIGNATURE: "code signature", 0x1E: "segment split info",
                 LC_FUNCTION_STARTS: "function starts", LC_DATA_IN_CODE: "data in code",
                 0x2B: "dylib code sign DRs", 0x2E: "linker optimization hints",
                 LC_DYLD_EXPORTS_TRIE: "exports trie", LC_DYLD_CHAINED_FIXUPS: "chained fixups",
                 0x36: "atom info"}

S_ZEROFILL, S_GB_ZEROFILL, S_THREAD_LOCAL_ZEROFILL = 0x1, 0xC, 0x12
ZEROFILL = {S_ZEROFILL, S_GB_ZEROFILL, S_THREAD_LOCAL_ZEROFILL}
S_NON_LAZY, S_LAZY, S_STUBS, S_LAZY_DYLIB, S_TLV_POINTERS = 0x6, 0x7, 0x8, 0x10, 0x14
INDIRECT_SECTIONS = {S_NON_LAZY, S_LAZY, S_STUBS, S_LAZY_DYLIB, S_TLV_POINTERS}
S_THREAD_LOCAL_REGULAR = 0x11
S_ATTR_PURE_INSTRUCTIONS, S_ATTR_SOME_INSTRUCTIONS = 0x80000000, 0x400
INDIRECT_SYMBOL_LOCAL, INDIRECT_SYMBOL_ABS = 0x80000000, 0x40000000

N_STAB, N_PEXT, N_TYPE, N_EXT = 0xE0, 0x10, 0x0E, 0x01
N_UNDF, N_ABS, N_SECT, N_INDR = 0x0, 0x2, 0xE, 0xA

ARM64_RELOC_ADDEND = 10

# Chained-fixup pointer formats: (stride, family).
CHAINED_FORMATS = {1: (8, "arm64e"), 2: (4, "64"), 6: (4, "64-offset"), 9: (8, "arm64e-offset"),
                   12: (8, "arm64e-offset24"), 3: (4, "32")}
# Dylib ordinals of the special lookups: self, the main executable, flat, weak.
SPECIAL_ORDINALS = {0, -1, -2, -3}


class NotMachO(Exception):
    pass


def uleb(data, at):
    value = shift = 0
    while True:
        byte = data[at]
        at += 1
        value |= (byte & 0x7F) << shift
        shift += 7
        if byte < 0x80:
            return value, at


def sleb(data, at):
    value = shift = 0
    while True:
        byte = data[at]
        at += 1
        value |= (byte & 0x7F) << shift
        shift += 7
        if byte < 0x80:
            if byte & 0x40:
                value -= 1 << shift
            return value, at


def cstring(data, at, end=None):
    stop = data.find(b"\0", at, len(data) if end is None else end)
    if stop < 0:
        raise ValueError(f"unterminated string at {at:#x}")
    return data[at:stop]


def fixed_name(raw):
    return raw.split(b"\0", 1)[0].decode("latin-1")


class MachO:
    def __init__(self, data):
        if len(data) < 28:
            raise NotMachO()
        magic = struct.unpack_from("<I", data)[0]
        if magic not in (MH_MAGIC, MH_MAGIC_64):
            raise NotMachO()
        self.data = data
        self.is64 = magic == MH_MAGIC_64
        self.ptr = 8 if self.is64 else 4
        (_, self.cputype, _, self.filetype, self.ncmds, self.sizeofcmds,
         self.flags) = struct.unpack_from("<7I", data)
        self.header_size = 32 if self.is64 else 28
        self.commands = []  # (cmd, offset, cmdsize)
        self.segments = []
        self.sections = []  # 1-based in symbols: index 0 is section 1
        self.dylibs = 0
        at = self.header_size
        for _ in range(self.ncmds):
            if at + 8 > len(data):
                break
            cmd, size = struct.unpack_from("<II", data, at)
            self.commands.append((cmd, at, size))
            if cmd in (LC_SEGMENT, LC_SEGMENT_64) and size:
                self.segment(cmd, at)
            if cmd in DYLIB_COMMANDS and cmd != LC_ID_DYLIB:
                self.dylibs += 1
            if size < 8:
                break
            at += size

    def segment(self, cmd, at):
        if cmd == LC_SEGMENT_64:
            name, vmaddr, vmsize, fileoff, filesize, _, initprot, nsects, flags = \
                struct.unpack_from("<16s4Q4I", self.data, at + 8)
            sect_at, sect_size, sect_fmt = at + 72, 80, "<16s16s2Q8I"
        else:
            name, vmaddr, vmsize, fileoff, filesize, _, initprot, nsects, flags = \
                struct.unpack_from("<16s8I", self.data, at + 8)
            sect_at, sect_size, sect_fmt = at + 56, 68, "<16s16s9I"
        segment = {"name": fixed_name(name), "vmaddr": vmaddr, "vmsize": vmsize,
                   "fileoff": fileoff, "filesize": filesize, "initprot": initprot,
                   "nsects": nsects, "sections": [], "index": len(self.segments)}
        for i in range(nsects):
            fields = struct.unpack_from(sect_fmt, self.data, sect_at + i * sect_size)
            sectname, segname, addr, size, offset, align, reloff, nreloc, sflags, r1, r2 = fields[:11]
            section = {"name": f"{fixed_name(segname)},{fixed_name(sectname)}", "addr": addr,
                       "size": size, "offset": offset, "align": align, "reloff": reloff,
                       "nreloc": nreloc, "flags": sflags, "type": sflags & 0xFF,
                       "reserved1": r1, "reserved2": r2, "segment": segment,
                       "number": len(self.sections) + 1}
            segment["sections"].append(section)
            self.sections.append(section)
        self.segments.append(segment)

    def command(self, cmd):
        return [(at, size) for c, at, size in self.commands if c == cmd]

    def u32s(self, at, count):
        return struct.unpack_from(f"<{count}I", self.data, at)


class Checker:
    def __init__(self, macho, where=""):
        self.m = macho
        self.where = where
        self.problems = []
        self.final = macho.filetype not in (MH_OBJECT, MH_DSYM)
        mapped = [s for s in macho.segments if s["vmsize"]]
        text = next((s for s in macho.segments if s["name"] == "__TEXT"), None)
        self.base = text["vmaddr"] if text else 0
        self.vm_low = min((s["vmaddr"] for s in mapped), default=0)
        self.vm_high = max((s["vmaddr"] + s["vmsize"] for s in mapped), default=0)
        self.symbols = []
        self.strings = b""

    def bad(self, rule, message):
        self.problems.append((rule, self.where + message))

    def section_at(self, addr, end_ok=False):
        """The section holding addr; with end_ok, else one that ends there."""
        for s in self.m.sections:
            if s["addr"] <= addr < s["addr"] + s["size"]:
                return s
        if end_ok:
            for s in self.m.sections:
                if addr == s["addr"] + s["size"]:
                    return s
        return None

    def segment_at(self, addr):
        for s in self.m.segments:
            if s["vmsize"] and s["vmaddr"] <= addr < s["vmaddr"] + s["vmsize"]:
                return s
        return None

    def in_image(self, addr):
        return self.vm_low <= addr <= self.vm_high

    def file_bytes(self, addr, width):
        """The file bytes at a virtual address, or None in zero fill."""
        segment = self.segment_at(addr)
        if segment is None or addr + width > segment["vmaddr"] + segment["filesize"]:
            return None
        at = segment["fileoff"] + addr - segment["vmaddr"]
        return self.m.data[at:at + width]

    # Load commands, segments and sections.

    def structure(self):
        m, size = self.m, len(self.m.data)
        end = m.header_size + m.sizeofcmds
        if end > size:
            self.bad("load-commands", f"sizeofcmds {m.sizeofcmds:#x} runs past the end of the file")
        if len(m.commands) != m.ncmds:
            self.bad("load-commands", f"{len(m.commands)} of ncmds {m.ncmds} load commands could be read")
        total = 0
        for cmd, at, cmdsize in m.commands:
            total += cmdsize
            if cmdsize < 8 or cmdsize % (8 if m.is64 else 4):
                self.bad("load-commands", f"load command {cmd:#x} at {at:#x} has cmdsize {cmdsize}")
            if at + cmdsize > end:
                self.bad("load-commands", f"load command {cmd:#x} at {at:#x} runs past sizeofcmds")
            if cmd in DYLIB_COMMANDS or cmd in STRING_COMMANDS:
                offset = struct.unpack_from("<I", m.data, at + 8)[0]
                if not 8 <= offset < cmdsize or m.data.find(b"\0", at + offset, at + cmdsize) < 0:
                    self.bad("load-command-string",
                             f"load command {cmd:#x} at {at:#x} has no terminated string at +{offset}")
        if total != m.sizeofcmds and len(m.commands) == m.ncmds:
            self.bad("load-commands", f"load commands total {total:#x} bytes, sizeofcmds {m.sizeofcmds:#x}")
        for count, cmd, name in ((1, LC_SYMTAB, "LC_SYMTAB"), (1, LC_DYSYMTAB, "LC_DYSYMTAB"),
                                 (1, LC_UUID, "LC_UUID"), (1, LC_MAIN, "LC_MAIN"),
                                 (1, LC_CODE_SIGNATURE, "LC_CODE_SIGNATURE"),
                                 (1, LC_DYLD_CHAINED_FIXUPS, "LC_DYLD_CHAINED_FIXUPS")):
            if len(m.command(cmd)) > count:
                self.bad("duplicate-command", f"more than one {name}")
        if m.command(LC_DYLD_CHAINED_FIXUPS) and (m.command(LC_DYLD_INFO) or m.command(LC_DYLD_INFO_ONLY)):
            self.bad("fixup-kind", "both chained fixups and dyld info opcodes")
        if m.filetype == MH_DYLIB and len(m.command(LC_ID_DYLIB)) != 1:
            self.bad("dylib-id", "a dylib needs exactly one LC_ID_DYLIB")
        if m.filetype == MH_EXECUTE and not m.command(LC_MAIN) and not m.command(LC_UNIXTHREAD):
            self.bad("entry", "an executable has neither LC_MAIN nor LC_UNIXTHREAD")
        if m.filetype == MH_EXECUTE and m.command(LC_MAIN) and not m.command(LC_LOAD_DYLINKER):
            self.bad("entry", "LC_MAIN without LC_LOAD_DYLINKER")
        for at, _ in m.command(LC_MAIN):
            entry = struct.unpack_from("<Q", m.data, at + 8)[0]
            section = self.section_at_file(entry)
            if section is None or not section["flags"] & (S_ATTR_PURE_INSTRUCTIONS | S_ATTR_SOME_INSTRUCTIONS):
                self.bad("entry", f"LC_MAIN entryoff {entry:#x} is not in an instruction section")

    def section_at_file(self, offset):
        for s in self.m.sections:
            if s["type"] not in ZEROFILL and s["size"] and s["offset"] <= offset < s["offset"] + s["size"]:
                return s
        return None

    def segments(self):
        m, size = self.m, len(self.m.data)
        page = 0x4000 if m.cputype == CPU_ARM64 else 0x1000
        mapped = []
        for s in m.segments:
            name = s["name"] or "(unnamed)"
            if s["fileoff"] + s["filesize"] > size:
                self.bad("segment-in-file", f"segment {name} extends past the end of the file")
            if s["filesize"] > s["vmsize"]:
                self.bad("segment-sizes", f"segment {name} filesize {s['filesize']:#x} > vmsize {s['vmsize']:#x}")
            if self.final and s["vmsize"]:
                if s["vmaddr"] % page or s["fileoff"] % page:
                    self.bad("segment-align", f"segment {name} vmaddr {s['vmaddr']:#x} or fileoff "
                             f"{s['fileoff']:#x} is not {page:#x}-aligned")
                mapped.append(s)
            for sec in s["sections"]:
                self.section(s, sec)
            body = sorted((sec for sec in s["sections"] if sec["size"]), key=lambda sec: sec["addr"])
            for a, b in zip(body, body[1:]):
                if a["addr"] + a["size"] > b["addr"]:
                    self.bad("section-overlap", f"{a['name']} and {b['name']} overlap")
        mapped.sort(key=lambda s: s["vmaddr"])
        for a, b in zip(mapped, mapped[1:]):
            if a["vmaddr"] + a["vmsize"] > b["vmaddr"]:
                self.bad("segment-overlap", f"segments {a['name']} and {b['name']} overlap in memory")
        filed = sorted((s for s in m.segments if s["filesize"]), key=lambda s: s["fileoff"])
        for a, b in zip(filed, filed[1:]):
            if a["fileoff"] + a["filesize"] > b["fileoff"]:
                self.bad("segment-overlap", f"segments {a['name']} and {b['name']} overlap in the file")
        if self.final:
            linkedit = [s for s in m.segments if s["name"] == "__LINKEDIT"]
            if linkedit and filed and filed[-1] is not linkedit[0]:
                self.bad("linkedit-last", "__LINKEDIT is not the last segment in the file")
            if linkedit and linkedit[0]["sections"]:
                self.bad("linkedit-sections", "__LINKEDIT has sections")
            header = next((s for s in m.segments if s["fileoff"] == 0 and s["filesize"]), None)
            if header is None:
                self.bad("header-mapped", "no segment maps the Mach-O header")

    def section(self, segment, s):
        name = s["name"]
        if s["align"] < 64 and s["addr"] % (1 << s["align"]):
            self.bad("section-addr-align", f"{name} address {s['addr']:#x} is not 2^{s['align']}-aligned")
        if s["size"] and not (segment["vmaddr"] <= s["addr"]
                              and s["addr"] + s["size"] <= segment["vmaddr"] + segment["vmsize"]):
            self.bad("section-in-segment", f"{name} lies outside segment {segment['name']}")
        if s["type"] in ZEROFILL:
            if s["offset"] and self.final:
                self.bad("zerofill-offset", f"zero-fill {name} has file offset {s['offset']:#x}")
        elif s["size"]:
            if s["offset"] + s["size"] > len(self.m.data):
                self.bad("section-in-file", f"{name} extends past the end of the file")
            if self.final and s["offset"] - segment["fileoff"] != s["addr"] - segment["vmaddr"]:
                self.bad("section-congruence", f"{name} file offset {s['offset']:#x} does not match its "
                         f"address {s['addr']:#x} within segment {segment['name']}")
        if s["type"] in (S_NON_LAZY, S_LAZY, S_LAZY_DYLIB, S_TLV_POINTERS) and s["size"] % self.m.ptr:
            self.bad("pointer-section-size", f"{name} size {s['size']:#x} is not a multiple of {self.m.ptr}")
        if s["type"] == S_STUBS and (not s["reserved2"] or s["size"] % s["reserved2"]):
            self.bad("stub-size", f"{name} size {s['size']:#x} is not a multiple of its stub size "
                     f"{s['reserved2']}")
        if s["nreloc"]:
            end = s["reloff"] + 8 * s["nreloc"]
            if end > len(self.m.data):
                self.bad("relocations-in-file", f"{name} relocations extend past the end of the file")
            elif not self.final:
                self.relocations(s)

    def relocations(self, s):
        m = self.m
        nsyms = len(self.symbols) if self.symbols else None
        for i in range(s["nreloc"]):
            address, info = struct.unpack_from("<iI", m.data, s["reloff"] + 8 * i)
            if address < 0:
                continue  # scattered (i386)
            number, extern, kind = info & 0xFFFFFF, info >> 27 & 1, info >> 28
            if m.cputype == CPU_ARM64 and kind == ARM64_RELOC_ADDEND:
                continue  # its symbol field is the addend
            if address >= max(s["size"], 1):
                self.bad("relocation-address", f"{s['name']} relocation {i} at +{address:#x} is past the section")
            if extern and nsyms is not None and number >= nsyms:
                self.bad("relocation-symbol", f"{s['name']} relocation {i} names symbol {number} of {nsyms}")
            if not extern and not 1 <= number <= len(m.sections):
                self.bad("relocation-section", f"{s['name']} relocation {i} names section {number}")

    # __LINKEDIT and the tables in it.

    def linkedit(self):
        m = self.m
        blobs = []
        for at, _ in m.command(LC_SYMTAB):
            symoff, nsyms, stroff, strsize = m.u32s(at + 8, 4)
            blobs += [("symbol table", symoff, nsyms * (16 if m.is64 else 12)), ("string table", stroff, strsize)]
        for at, _ in m.command(LC_DYSYMTAB):
            fields = m.u32s(at + 8, 18)
            blobs += [("indirect symbols", fields[12], fields[13] * 4), ("external relocations", fields[14],
                                                                         fields[15] * 8),
                      ("local relocations", fields[16], fields[17] * 8),
                      ("table of contents", fields[6], fields[7] * 8),
                      ("external references", fields[10], fields[11] * 4)]
        for cmd in (LC_DYLD_INFO, LC_DYLD_INFO_ONLY):
            for at, _ in m.command(cmd):
                fields = m.u32s(at + 8, 10)
                for i, name in enumerate(("rebase", "bind", "weak bind", "lazy bind", "export")):
                    blobs.append((f"{name} opcodes", fields[2 * i], fields[2 * i + 1]))
        for cmd, name in LINKEDIT_DATA.items():
            for at, _ in m.command(cmd):
                dataoff, datasize = m.u32s(at + 8, 2)
                blobs.append((name, dataoff, datasize))
        blobs = [b for b in blobs if b[2]]
        for name, offset, length in blobs:
            if offset + length > len(m.data):
                self.bad("linkedit-in-file", f"{name} at {offset:#x}+{length:#x} runs past the end of the file")
        linkedit = next((s for s in m.segments if s["name"] == "__LINKEDIT"), None)
        if self.final and linkedit:
            low, high = linkedit["fileoff"], linkedit["fileoff"] + linkedit["filesize"]
            for name, offset, length in blobs:
                if not (low <= offset and offset + length <= high):
                    self.bad("linkedit-range", f"{name} at {offset:#x}+{length:#x} is outside __LINKEDIT")
        ordered = sorted(blobs, key=lambda b: b[1])
        for a, b in zip(ordered, ordered[1:]):
            if a[1] + a[2] > b[1]:
                self.bad("linkedit-overlap", f"{a[0]} and {b[0]} overlap")
        for at, _ in m.command(LC_CODE_SIGNATURE):
            dataoff, datasize = m.u32s(at + 8, 2)
            if dataoff % 16:
                self.bad("code-signature", f"code signature offset {dataoff:#x} is not 16-aligned")
            if ordered and ordered[-1][0] != "code signature":
                self.bad("code-signature", "the code signature is not the last linkedit blob")

    def symtab(self):
        m = self.m
        commands = m.command(LC_SYMTAB)
        if not commands:
            return
        symoff, nsyms, stroff, strsize = m.u32s(commands[0][0] + 8, 4)
        if symoff + nsyms * (16 if m.is64 else 12) > len(m.data) or stroff + strsize > len(m.data):
            return
        self.strings = m.data[stroff:stroff + strsize]
        fmt, width = ("<IBBHQ", 16) if m.is64 else ("<IBBHI", 12)
        for i in range(nsyms):
            strx, ntype, nsect, desc, value = struct.unpack_from(fmt, m.data, symoff + i * width)
            name = b""
            if strx >= strsize:
                self.bad("symbol-name", f"symbol {i} name offset {strx:#x} is past the string table")
            elif strx:
                end = self.strings.find(b"\0", strx)
                if end < 0:
                    self.bad("symbol-name", f"symbol {i} name is not terminated")
                else:
                    name = self.strings[strx:end]
            self.symbols.append({"name": name, "type": ntype, "sect": nsect, "desc": desc, "value": value})
            if ntype & N_STAB:
                continue
            kind = ntype & N_TYPE
            label = name.decode("latin-1") or f"#{i}"
            if kind == N_SECT:
                if not 1 <= nsect <= len(m.sections):
                    self.bad("symbol-section", f"symbol {label} names section {nsect}")
                    continue
                section = m.sections[nsect - 1]
                # ld64 places __mh_execute_header (and the like) at the header, in section 1.
                header = name.startswith(b"__mh_") and name.endswith(b"_header") and value == self.base
                if not header and not section["addr"] <= value <= section["addr"] + section["size"]:
                    self.bad("symbol-in-section", f"symbol {label} at {value:#x} is outside {section['name']}")
            elif kind == N_UNDF and nsect:
                self.bad("symbol-section", f"undefined symbol {label} names section {nsect}")
            elif kind == N_INDR and value >= strsize:
                self.bad("symbol-name", f"indirect symbol {label} names string {value:#x}")
            elif kind not in (N_UNDF, N_ABS, N_SECT, N_INDR):
                self.bad("symbol-type", f"symbol {label} has type {kind:#x}")
            if self.final and kind == N_UNDF and ntype & N_EXT and m.command(LC_DYSYMTAB):
                ordinal = desc >> 8 & 0xFF
                if m.flags & 0x80 and ordinal not in (0, 0xFE, 0xFF, 0xFD) and ordinal > m.dylibs:
                    self.bad("symbol-ordinal", f"undefined {label} names dylib {ordinal} of {m.dylibs}")

    def dysymtab(self):
        m = self.m
        commands = m.command(LC_DYSYMTAB)
        if not commands or not self.symbols:
            return
        fields = m.u32s(commands[0][0] + 8, 18)
        nsyms = len(self.symbols)
        groups = [("local", fields[0], fields[1]), ("external", fields[2], fields[3]),
                  ("undefined", fields[4], fields[5])]
        at = 0
        for name, first, count in groups:
            if count and first != at:
                self.bad("dysymtab-groups", f"{name} symbols start at {first}, expected {at}")
            if first + count > nsyms:
                self.bad("dysymtab-groups", f"{name} symbols {first}+{count} exceed {nsyms} symbols")
                return
            at = first + count if count else at
        if at != nsyms:
            self.bad("dysymtab-groups", f"the symbol groups cover {at} of {nsyms} symbols")
        for name, first, count in groups:
            for i in range(first, first + count):
                symbol = self.symbols[i]
                stab, kind, external = symbol["type"] & N_STAB, symbol["type"] & N_TYPE, symbol["type"] & N_EXT
                label = symbol["name"].decode("latin-1")
                if name == "local" and external and not stab:
                    self.bad("dysymtab-groups", f"local symbol {label} is external")
                if name == "external" and (not external or kind == N_UNDF):
                    self.bad("dysymtab-groups", f"exported symbol {label} is not an external definition")
                if name == "undefined" and (kind != N_UNDF or not external):
                    self.bad("dysymtab-groups", f"undefined symbol {label} is not an external reference")
        indirect_at, indirect_count = fields[12], fields[13]
        if indirect_at + 4 * indirect_count > len(m.data):
            return
        indirect = m.u32s(indirect_at, indirect_count) if indirect_count else ()
        for i, entry in enumerate(indirect):
            if not entry & (INDIRECT_SYMBOL_LOCAL | INDIRECT_SYMBOL_ABS) and entry >= nsyms:
                self.bad("indirect-symbol", f"indirect entry {i} names symbol {entry} of {nsyms}")
        for s in m.sections:
            if s["type"] not in INDIRECT_SECTIONS:
                continue
            width = s["reserved2"] if s["type"] == S_STUBS else m.ptr
            count = s["size"] // width if width else 0
            if s["reserved1"] + count > indirect_count:
                self.bad("indirect-range", f"{s['name']} needs indirect entries {s['reserved1']}+{count}, "
                         f"the table has {indirect_count}")

    # Fixups.

    def rebase_target(self, where, addr):
        # Only the location: a rebased value may lie outside the image (Apple
        # arm64 tags non-unique RTTI names with bit 63; addends reach anywhere).
        if self.file_bytes(addr, self.m.ptr) is None:
            self.bad("rebase-location", f"{where} rebase at {addr:#x} is not in file bytes")

    def dyld_info(self):
        m = self.m
        for cmd in (LC_DYLD_INFO, LC_DYLD_INFO_ONLY):
            for at, _ in m.command(cmd):
                fields = m.u32s(at + 8, 10)
                if fields[0] + fields[1] <= len(m.data):
                    self.rebase_opcodes(m.data[fields[0]:fields[0] + fields[1]])
                for i, name in ((1, "bind"), (2, "weak bind"), (3, "lazy bind")):
                    offset, size = fields[2 * i], fields[2 * i + 1]
                    if offset + size <= len(m.data):
                        self.bind_opcodes(name, m.data[offset:offset + size], lazy=name == "lazy bind",
                                          weak=name == "weak bind")
                if fields[8] + fields[9] <= len(m.data) and fields[9]:
                    self.export_trie(m.data[fields[8]:fields[8] + fields[9]])

    def location(self, kind, segment, offset):
        segments = self.m.segments
        if not 0 <= segment < len(segments):
            self.bad(f"{kind}-location", f"{kind} names segment {segment}")
            return None
        s = segments[segment]
        if offset + self.m.ptr > s["vmsize"]:
            self.bad(f"{kind}-location", f"{kind} at {s['name']}+{offset:#x} is past the segment")
            return None
        return s["vmaddr"] + offset

    def rebase_opcodes(self, data):
        at, segment, offset, ptr = 0, None, 0, self.m.ptr
        locations = set()

        def rebase():
            if segment is None:
                self.bad("rebase-opcodes", "rebase before a segment is set")
                return False
            addr = self.location("rebase", segment, offset)
            if addr is not None:
                if addr in locations:
                    self.bad("rebase-duplicate", f"two rebases at {addr:#x}")
                locations.add(addr)
                self.rebase_target("opcode", addr)
            return True

        while at < len(data):
            byte = data[at]
            at += 1
            op, imm = byte & 0xF0, byte & 0x0F
            if op == 0x00:
                break
            elif op == 0x10:
                pass
            elif op == 0x20:
                segment = imm
                offset, at = uleb(data, at)
            elif op == 0x30:
                step, at = uleb(data, at)
                offset = (offset + step) & 0xFFFFFFFFFFFFFFFF
            elif op == 0x40:
                offset += imm * ptr
            elif op in (0x50, 0x60):
                if op == 0x60:
                    imm, at = uleb(data, at)
                for _ in range(imm):
                    if not rebase():
                        return
                    offset += ptr
            elif op == 0x70:
                if not rebase():
                    return
                step, at = uleb(data, at)
                offset = (offset + step + ptr) & 0xFFFFFFFFFFFFFFFF
            elif op == 0x80:
                count, at = uleb(data, at)
                skip, at = uleb(data, at)
                for _ in range(count):
                    if not rebase():
                        return
                    offset += skip + ptr
            else:
                self.bad("rebase-opcodes", f"unknown rebase opcode {byte:#x}")
                return
        self.rebases = locations

    def bind_opcodes(self, name, data, lazy, weak):
        at, segment, offset, ptr, symbol, ordinal = 0, None, 0, self.m.ptr, None, 0
        dylibs = self.m.dylibs

        def bind():
            if segment is None or symbol is None:
                self.bad("bind-opcodes", f"{name} binds before a segment and symbol are set")
                return False
            addr = self.location("bind", segment, offset)
            # A lazy pointer starts at its stub helper, so it is rebased too.
            if addr is not None and addr in getattr(self, "rebases", ()) and not weak and not lazy:
                self.bad("fixup-overlap", f"{name} at {addr:#x} is also rebased")
            if not weak and ordinal > dylibs:
                self.bad("bind-ordinal", f"{name} of {symbol!r} names dylib {ordinal} of {dylibs}")
            return True

        while at < len(data):
            byte = data[at]
            at += 1
            op, imm = byte & 0xF0, byte & 0x0F
            if op == 0x00:
                if not lazy:
                    break
            elif op == 0x10:
                ordinal = imm
            elif op == 0x20:
                ordinal, at = uleb(data, at)
            elif op == 0x30:
                ordinal = (imm | 0xF0) - 0x100 if imm else 0
            elif op == 0x40:
                symbol = cstring(data, at)
                at += len(symbol) + 1
            elif op == 0x50:
                pass
            elif op == 0x60:
                _, at = sleb(data, at)
            elif op == 0x70:
                segment = imm
                offset, at = uleb(data, at)
            elif op == 0x80:
                step, at = uleb(data, at)
                offset = (offset + step) & 0xFFFFFFFFFFFFFFFF
            elif op == 0x90:
                if not bind():
                    return
                offset += ptr
            elif op == 0xA0:
                if not bind():
                    return
                step, at = uleb(data, at)
                offset = (offset + step + ptr) & 0xFFFFFFFFFFFFFFFF
            elif op == 0xB0:
                if not bind():
                    return
                offset += imm * ptr + ptr
            elif op == 0xC0:
                count, at = uleb(data, at)
                skip, at = uleb(data, at)
                for _ in range(count):
                    if not bind():
                        return
                    offset += skip + ptr
            elif op == 0xD0:
                return  # threaded binds (arm64e) carry their own chains
            else:
                self.bad("bind-opcodes", f"unknown {name} opcode {byte:#x}")
                return

    def chained_fixups(self):
        m = self.m
        for at, _ in m.command(LC_DYLD_CHAINED_FIXUPS):
            dataoff, datasize = m.u32s(at + 8, 2)
            blob = m.data[dataoff:dataoff + datasize]
            if len(blob) < 28:
                self.bad("chained-header", "chained fixups blob is shorter than its header")
                return
            version, starts, imports_at, symbols_at, count, imports_format, _ = struct.unpack_from("<7I", blob)
            if version != 0:
                self.bad("chained-header", f"chained fixups version {version}")
            width = {1: 4, 2: 8, 3: 16}.get(imports_format)
            if width is None:
                self.bad("chained-header", f"imports format {imports_format}")
                return
            if not (starts <= imports_at <= symbols_at <= len(blob)) or imports_at + width * count > symbols_at:
                self.bad("chained-header", "chained fixups starts, imports and symbols are out of order or overlap")
                return
            for i in range(count):
                if imports_format == 3:
                    first, name_offset, _ = struct.unpack_from("<IIQ", blob, imports_at + 16 * i)
                    ordinal = first & 0xFFFF
                    ordinal = ordinal - 0x10000 if ordinal >= 0xFFF0 else ordinal
                else:
                    first = struct.unpack_from("<I", blob, imports_at + width * i)[0]
                    ordinal, name_offset = first & 0xFF, first >> 9
                    ordinal = ordinal - 0x100 if ordinal >= 0xF0 else ordinal
                if ordinal not in SPECIAL_ORDINALS and not 0 < ordinal <= m.dylibs:
                    self.bad("chained-import", f"import {i} names dylib {ordinal} of {m.dylibs}")
                if symbols_at + name_offset >= len(blob) or blob.find(b"\0", symbols_at + name_offset) < 0:
                    self.bad("chained-import", f"import {i} name offset {name_offset:#x} is past the symbols")
            seg_count = struct.unpack_from("<I", blob, starts)[0]
            if seg_count != len(m.segments):
                self.bad("chained-starts", f"chained starts cover {seg_count} segments, the image has "
                         f"{len(m.segments)}")
            for index in range(min(seg_count, len(m.segments))):
                info = struct.unpack_from("<I", blob, starts + 4 + 4 * index)[0]
                if info:
                    self.chained_segment(blob, starts + info, m.segments[index], count)

    def chained_segment(self, blob, at, segment, imports):
        size, page_size, pointer_format, segment_offset, _, page_count = struct.unpack_from("<IHHQIH", blob, at)
        name = segment["name"]
        if pointer_format not in CHAINED_FORMATS:
            self.bad("chained-format", f"{name} pointer format {pointer_format}")
            return
        if segment_offset != segment["vmaddr"] - self.base:
            self.bad("chained-starts", f"{name} chained starts give segment offset {segment_offset:#x}, "
                     f"expected {segment['vmaddr'] - self.base:#x}")
        stride, family = CHAINED_FORMATS[pointer_format]
        for page in range(page_count):
            start = struct.unpack_from("<H", blob, at + 22 + 2 * page)[0]
            if start == 0xFFFF:
                continue
            if start & 0x8000:
                self.bad("chained-format", f"{name} page {page} has multiple starts in a 64-bit format")
                continue
            offset = page * page_size + start
            for _ in range(page_size // stride + 1):
                addr = segment["vmaddr"] + offset
                raw = self.file_bytes(addr, 8 if family != "32" else 4)
                if raw is None:
                    self.bad("chained-location", f"{name} fixup at {addr:#x} is not in file bytes")
                    break
                value = int.from_bytes(raw, "little")
                step = self.chained_pointer(family, value, addr, imports, name)
                if step is None:
                    break
                if not step:
                    break
                offset += step * stride
                if offset >= segment["vmsize"] or offset >= (page + 1) * page_size:
                    self.bad("chained-location", f"{name} chain from page {page} runs off its page")
                    break

    def chained_pointer(self, family, value, addr, imports, name):
        """Check one chained pointer; return its next delta (0 ends the chain).
        Rebase targets are not checked: like opcode rebases, they may lie
        outside the image."""
        if family == "32":
            bind, next_delta = value >> 31, value >> 26 & 0x1F
            if bind and value & 0xFFFFF >= imports:
                self.bad("chained-bind", f"{name} bind at {addr:#x} names import {value & 0xFFFFF}")
            return next_delta
        if family in ("64", "64-offset"):
            bind, next_delta = value >> 63, value >> 51 & 0xFFF
            if bind and value & 0xFFFFFF >= imports:
                self.bad("chained-bind", f"{name} bind at {addr:#x} names import {value & 0xFFFFFF}")
            return next_delta
        auth, bind, next_delta = value >> 63, value >> 62 & 1, value >> 51 & 0x7FF
        if bind:
            ordinal = value & (0xFFFFFF if family == "arm64e-offset24" else 0xFFFF)
            if ordinal >= imports:
                self.bad("chained-bind", f"{name} bind at {addr:#x} names import {ordinal}")
        return next_delta

    def exports(self):
        for at, _ in self.m.command(LC_DYLD_EXPORTS_TRIE):
            dataoff, datasize = self.m.u32s(at + 8, 2)
            if datasize:
                self.export_trie(self.m.data[dataoff:dataoff + datasize])

    def export_trie(self, trie):
        defined = {}
        for symbol in self.symbols:
            if symbol["type"] & (N_STAB | N_TYPE) == N_SECT and symbol["type"] & N_EXT:
                defined[symbol["name"]] = symbol["value"]
        seen = set()
        stack = [(0, b"")]
        while stack:
            node, prefix = stack.pop()
            if node in seen:
                self.bad("export-trie", f"export trie node {node:#x} is reached twice")
                continue
            seen.add(node)
            if node >= len(trie):
                self.bad("export-trie", f"export trie node {node:#x} is past the trie")
                continue
            terminal, at = uleb(trie, node)
            children_at = at + terminal
            if terminal:
                flags, at = uleb(trie, at)
                label = prefix.decode("latin-1")
                if flags & 0x08:
                    ordinal, at = uleb(trie, at)
                    if not 0 < ordinal <= self.m.dylibs:
                        self.bad("export-reexport", f"re-export {label} names dylib {ordinal} of {self.m.dylibs}")
                else:
                    address, at = uleb(trie, at)
                    kind = flags & 3
                    if kind == 2:
                        pass  # absolute
                    elif kind == 3:
                        self.bad("export-kind", f"export {label} has kind 3")
                    else:
                        section = self.section_at(self.base + address, end_ok=True)
                        if section is None and address == 0:
                            pass  # __mh_execute_header and the like: the header itself
                        elif section is None:
                            self.bad("export-address", f"export {label} at {self.base + address:#x} is in no section")
                        elif kind == 1 and section["type"] not in (S_THREAD_LOCAL_REGULAR, S_THREAD_LOCAL_ZEROFILL,
                                                                    0x13):
                            self.bad("export-thread-local", f"thread-local export {label} is in {section['name']}")
                        if prefix in defined and defined[prefix] != self.base + address and not flags & 0x10:
                            self.bad("export-symtab", f"export {label} at {self.base + address:#x}, its symbol "
                                     f"at {defined[prefix]:#x}")
                if at > children_at:
                    self.bad("export-trie", f"export {label} terminal info overruns its size")
            if children_at >= len(trie):
                self.bad("export-trie", f"export trie node {node:#x} has no child count")
                continue
            count, at = trie[children_at], children_at + 1
            for _ in range(count):
                edge = cstring(trie, at)
                at += len(edge) + 1
                child, at = uleb(trie, at)
                stack.append((child, prefix + edge))

    def function_starts(self):
        m = self.m
        for at, _ in m.command(LC_FUNCTION_STARTS):
            dataoff, datasize = m.u32s(at + 8, 2)
            blob = m.data[dataoff:dataoff + datasize]
            address, i = self.base, 0
            while i < len(blob):
                delta, i = uleb(blob, i)
                if delta == 0:
                    break
                address += delta
                # A partial link's empty-section labels put one at a section's end (ld64.lld too).
                code = [s for s in m.sections if s["flags"] & (S_ATTR_PURE_INSTRUCTIONS | S_ATTR_SOME_INSTRUCTIONS)]
                if not any(s["addr"] <= address <= s["addr"] + s["size"] for s in code):
                    self.bad("function-starts", f"function start {address:#x} is not in an instruction section")
                    return
        for at, _ in m.command(LC_DATA_IN_CODE):
            dataoff, datasize = m.u32s(at + 8, 2)
            if datasize % 8:
                self.bad("data-in-code", f"data-in-code size {datasize} is not a multiple of 8")
            last = -1
            for i in range(datasize // 8):
                offset, length, _ = struct.unpack_from("<IHH", m.data, dataoff + 8 * i)
                section = self.section_at_file(offset)
                if section is None or offset + length > section["offset"] + section["size"]:
                    self.bad("data-in-code", f"data-in-code entry {i} at {offset:#x}+{length} is not in a section")
                if offset < last:
                    self.bad("data-in-code", f"data-in-code entry {i} at {offset:#x} is out of order")
                last = offset

    def code_signature(self):
        m = self.m
        for at, _ in m.command(LC_CODE_SIGNATURE):
            dataoff, datasize = m.u32s(at + 8, 2)
            blob = m.data[dataoff:dataoff + datasize]
            if len(blob) < 12:
                self.bad("code-signature", "code signature is shorter than its superblob header")
                return
            magic, _, count = struct.unpack_from(">3I", blob)
            if magic != 0xFADE0CC0:
                self.bad("code-signature", f"code signature magic {magic:#x}")
                return
            for i in range(count):
                kind, offset = struct.unpack_from(">2I", blob, 12 + 8 * i)
                if kind == 0:
                    self.code_directory(blob, offset, dataoff)

    def code_directory(self, blob, at, signature_at):
        (magic, _, version, _, hash_offset, _, _, slots, limit, hash_size, hash_type,
         _, page_log) = struct.unpack_from(">9I4B", blob, at)
        if magic != 0xFADE0C02:
            self.bad("code-signature", f"code directory magic {magic:#x}")
            return
        if limit != signature_at:
            self.bad("code-signature", f"code limit {limit:#x} is not the signature offset {signature_at:#x}")
        page = 1 << page_log if page_log else limit or 1
        if slots != -(-limit // page):
            self.bad("code-signature", f"{slots} code slots for {limit:#x} bytes in {page:#x} pages")
        if version >= 0x20400 and len(blob) >= at + 0x50:
            base, end = struct.unpack_from(">2Q", blob, at + 0x40)
            text = next((s for s in self.m.segments if s["name"] == "__TEXT"), None)
            if text and (base != text["fileoff"] or end != text["filesize"]):
                self.bad("code-signature", f"executable segment {base:#x}+{end:#x} is not __TEXT")
        digest = {1: hashlib.sha1, 2: hashlib.sha256}.get(hash_type)
        if digest is None:
            return
        for slot in range(min(slots, (len(self.m.data) + page - 1) // page)):
            start = slot * page
            want = blob[at + hash_offset + slot * hash_size:at + hash_offset + (slot + 1) * hash_size]
            have = digest(self.m.data[start:min(start + page, limit)]).digest()[:hash_size]
            if want != have:
                self.bad("code-signature-hash", f"page {slot} at {start:#x} does not match its signed hash")
                return


def slices(data):
    """(label, bytes) of each architecture in a universal file, or the file itself."""
    magic = struct.unpack_from(">I", data)[0] if len(data) >= 8 else 0
    if magic not in (FAT_MAGIC, FAT_MAGIC_64):
        return None
    count = struct.unpack_from(">I", data, 4)[0]
    if count > 64:  # Java class files share the magic
        return None
    width = 32 if magic == FAT_MAGIC_64 else 20
    found = []
    for i in range(count):
        if magic == FAT_MAGIC_64:
            cpu, _, offset, size, align = struct.unpack_from(">IIQQI", data, 8 + width * i)
        else:
            cpu, _, offset, size, align = struct.unpack_from(">5I", data, 8 + width * i)
        found.append((f"slice {i} (cpu {cpu:#x}): ", offset, size, align))
    return found


def check_one(data, where=""):
    macho = MachO(data)
    c = Checker(macho, where)
    for step in (c.structure, c.symtab, c.segments, c.linkedit, c.dysymtab, c.dyld_info,
                 c.chained_fixups, c.exports, c.function_starts, c.code_signature):
        try:
            step()
        except (struct.error, IndexError, KeyError, ValueError, ZeroDivisionError) as e:
            c.bad("unreadable", f"{where}{step.__name__}: {type(e).__name__}: {e}")
    return c.problems


def check(path):
    with open(path, "rb") as f:
        data = f.read()
    fat = slices(data)
    if fat is not None:
        problems = []
        for where, offset, size, align in fat:
            if offset + size > len(data) or (align < 32 and offset % (1 << align)):
                problems.append(("fat-slice", f"{where}offset {offset:#x}+{size:#x} is outside the file "
                                 f"or not 2^{align}-aligned"))
                continue
            try:
                problems += check_one(data[offset:offset + size], where)
            except NotMachO:
                problems.append(("fat-slice", f"{where}is not Mach-O"))
        return problems
    try:
        return check_one(data)
    except NotMachO:
        return None
