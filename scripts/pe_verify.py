"""Reference-free consistency rules for PE images (verify-output.py).

`check(path)` returns None when the file is not a PE image, else a list of
(rule, message) pairs. The rules hold for every correct linker's output
(link.exe, lld-link, GNU ld for MinGW) and are what the Windows loader and
its tools rely on: headers and sections that fit and align, sections that
follow one another in memory, data directories inside the image, base
relocations at patchable file bytes, import and export
tables that index what exists (export names sorted for binary search),
exception tables sorted and inside executable sections, TLS, load
configuration and debug directories that point at what they describe, and
a checksum that matches when one is set.
"""

import struct

PE32, PE32_PLUS = 0x10B, 0x20B
I386, AMD64, ARMNT, ARM64 = 0x14C, 0x8664, 0x1C4, 0xAA64
DLL, RELOCS_STRIPPED = 0x2000, 0x0001
DYNAMIC_BASE = 0x40
CODE, EXECUTE, READ, WRITE = 0x20, 0x20000000, 0x40000000, 0x80000000
UNINITIALIZED = 0x80
DIRECTORIES = ("export", "import", "resource", "exception", "security", "base relocation", "debug",
               "architecture", "global pointer", "TLS", "load config", "bound import", "IAT",
               "delay import", "CLR")
EXPORT, IMPORT, RESOURCE, EXCEPTION, SECURITY, BASERELOC, DEBUG = 0, 1, 2, 3, 4, 5, 6
TLS, LOAD_CONFIG, BOUND_IMPORT, IAT, DELAY_IMPORT = 9, 10, 11, 12, 13
# Base relocation types and the width of what they patch.
REL_WIDTH = {3: 4, 10: 8}
REL_KNOWN = {0, 1, 2, 3, 4, 5, 7, 10}


class NotPE(Exception):
    pass


class Image:
    def __init__(self, data):
        if len(data) < 0x40 or data[:2] != b"MZ":
            raise NotPE()
        self.lfanew = struct.unpack_from("<I", data, 0x3C)[0]
        if self.lfanew + 24 > len(data) or data[self.lfanew:self.lfanew + 4] != b"PE\0\0":
            raise NotPE()
        self.data = data
        at = self.lfanew + 4
        (self.machine, self.nsections, _, self.symbol_table, self.nsymbols, self.optional_size,
         self.characteristics) = struct.unpack_from("<HHIIIHH", data, at)
        self.optional_at = at + 20
        self.magic = struct.unpack_from("<H", data, self.optional_at)[0]
        if self.magic not in (PE32, PE32_PLUS):
            raise NotPE()
        o = self.optional_at
        self.is64 = self.magic == PE32_PLUS
        self.ptr = 8 if self.is64 else 4
        self.entry = struct.unpack_from("<I", data, o + 16)[0]
        if self.is64:
            self.image_base = struct.unpack_from("<Q", data, o + 24)[0]
            fixed = 112
        else:
            self.image_base = struct.unpack_from("<I", data, o + 28)[0]
            fixed = 96
        (self.section_alignment, self.file_alignment) = struct.unpack_from("<II", data, o + 32)
        (self.size_of_image, self.size_of_headers, self.checksum, self.subsystem,
         self.dll_characteristics) = struct.unpack_from("<IIIHH", data, o + 56)
        self.checksum_at = o + 64
        self.ndirectories = struct.unpack_from("<I", data, o + fixed - 4)[0]
        self.directories = []
        for i in range(min(self.ndirectories, 16)):
            if o + fixed + 8 * i + 8 > o + self.optional_size:
                break
            self.directories.append(struct.unpack_from("<II", data, o + fixed + 8 * i))
        self.fixed_optional = fixed
        self.sections_at = o + self.optional_size
        self.sections = []
        for i in range(self.nsections):
            at = self.sections_at + 40 * i
            if at + 40 > len(data):
                break
            name, vsize, va, raw_size, raw_at, _, _, _, _, flags = struct.unpack_from("<8sIIIIIIHHI", data, at)
            self.sections.append({"name": self.section_name(name), "vsize": vsize, "va": va,
                                  "raw_size": raw_size, "raw_at": raw_at, "flags": flags, "index": i})

    def section_name(self, raw):
        name = raw.split(b"\0", 1)[0].decode("latin-1")
        if name.startswith("/") and name[1:].isdigit() and self.symbol_table:
            strings = self.symbol_table + 18 * self.nsymbols
            at = strings + int(name[1:])
            end = self.data.find(b"\0", at)
            if 0 <= at < len(self.data) and end > 0:
                return self.data[at:end].decode("latin-1")
        return name

    def directory(self, index):
        return self.directories[index] if index < len(self.directories) else (0, 0)


class Checker:
    def __init__(self, image):
        self.pe = image
        self.problems = []

    def bad(self, rule, message):
        self.problems.append((rule, message))

    def section_of(self, rva, size=1):
        for s in self.pe.sections:
            if s["va"] <= rva and rva + max(size, 1) <= s["va"] + max(s["vsize"], s["raw_size"]):
                return s
        return None

    def read(self, rva, size):
        """File bytes at an RVA; zero fill reads as zeros. None outside sections."""
        s = self.section_of(rva, size)
        if s is None:
            if rva + size <= self.pe.size_of_headers:
                return self.pe.data[rva:rva + size]
            return None
        offset = rva - s["va"]
        raw = self.pe.data[s["raw_at"] + offset:s["raw_at"] + min(offset + size, s["raw_size"])] \
            if offset < s["raw_size"] else b""
        return raw + b"\0" * (size - len(raw))

    def u32(self, rva):
        raw = self.read(rva, 4)
        return None if raw is None else struct.unpack("<I", raw)[0]

    def pointer(self, rva):
        raw = self.read(rva, self.pe.ptr)
        return None if raw is None else int.from_bytes(raw, "little")

    def cstring(self, rva, limit=4096):
        s = self.section_of(rva)
        if s is None:
            return None
        raw = self.read(rva, min(limit, s["va"] + max(s["vsize"], s["raw_size"]) - rva))
        end = raw.find(b"\0")
        return None if end < 0 else raw[:end]

    def va_in_image(self, va):
        return self.pe.image_base <= va < self.pe.image_base + self.pe.size_of_image

    def executable(self, rva):
        s = self.section_of(rva)
        return s is not None and s["flags"] & (EXECUTE | CODE)

    def headers(self):
        pe, size = self.pe, len(self.pe.data)
        if len(pe.sections) != pe.nsections:
            self.bad("section-table", f"{len(pe.sections)} of {pe.nsections} section headers are in the file")
        if pe.optional_size < pe.fixed_optional or pe.ndirectories > 16 or \
                pe.optional_size != pe.fixed_optional + 8 * pe.ndirectories:
            self.bad("optional-header", f"SizeOfOptionalHeader {pe.optional_size} does not hold "
                     f"{pe.ndirectories} data directories")
        fa, sa = pe.file_alignment, pe.section_alignment
        if fa & (fa - 1) or not 512 <= fa <= 0x10000:
            if not (fa == sa and fa & (fa - 1) == 0 and fa):
                self.bad("file-alignment", f"FileAlignment {fa:#x} is not a power of two in 512..64K")
        if sa & (sa - 1) or sa < fa:
            self.bad("section-alignment", f"SectionAlignment {sa:#x} is not a power of two >= FileAlignment")
        if sa < 0x1000 and fa != sa:
            self.bad("section-alignment", f"SectionAlignment {sa:#x} below a page needs FileAlignment equal to it")
        if pe.image_base % 0x10000:
            self.bad("image-base", f"ImageBase {pe.image_base:#x} is not 64K-aligned")
        headers_end = pe.sections_at + 40 * pe.nsections
        if pe.size_of_headers < headers_end or (fa and pe.size_of_headers % fa):
            self.bad("size-of-headers", f"SizeOfHeaders {pe.size_of_headers:#x} does not cover the headers "
                     f"({headers_end:#x}) in FileAlignment units")
        if pe.size_of_headers > size:
            self.bad("size-of-headers", "SizeOfHeaders runs past the end of the file")
        if pe.dll_characteristics & DYNAMIC_BASE and pe.characteristics & RELOCS_STRIPPED:
            self.bad("aslr-without-relocs", "DYNAMIC_BASE is set but relocations are stripped")
        if pe.symbol_table and pe.symbol_table + 18 * pe.nsymbols + 4 > size:
            self.bad("symbol-table", "the COFF symbol table runs past the end of the file")
        if pe.checksum:
            if self.compute_checksum() != pe.checksum:
                self.bad("checksum", f"CheckSum {pe.checksum:#x} does not match the file")

    def compute_checksum(self):
        data = bytearray(self.pe.data)
        data[self.pe.checksum_at:self.pe.checksum_at + 4] = b"\0\0\0\0"
        if len(data) % 2:
            data.append(0)
        total = sum(struct.unpack(f"<{len(data) // 2}H", data))
        while total >> 16:
            total = (total & 0xFFFF) + (total >> 16)
        return (total + len(self.pe.data)) & 0xFFFFFFFF

    def sections(self):
        pe, size = self.pe, len(self.pe.data)
        sa, fa = pe.section_alignment, pe.file_alignment

        def up(value, align):
            return -(-value // align) * align if align else value

        expected = up(pe.size_of_headers, sa)
        for s in pe.sections:
            name = s["name"]
            if s["va"] % sa:
                self.bad("section-va-align", f"{name} VirtualAddress {s['va']:#x} is not {sa:#x}-aligned")
            if s["va"] != expected:
                self.bad("section-gap", f"{name} starts at {s['va']:#x}, the previous section ends at "
                         f"{expected:#x}")
            expected = up(s["va"] + max(s["vsize"], s["raw_size"] if not s["vsize"] else 0), sa)
            if s["raw_size"]:
                if fa and (s["raw_at"] % fa or s["raw_size"] % fa) and not (sa < 0x1000):
                    self.bad("section-raw-align", f"{name} raw data {s['raw_at']:#x}+{s['raw_size']:#x} is not "
                             f"in FileAlignment units")
                if s["raw_at"] + s["raw_size"] > size:
                    self.bad("section-in-file", f"{name} raw data extends past the end of the file")
                if s["raw_at"] < pe.size_of_headers:
                    self.bad("section-in-file", f"{name} raw data overlaps the headers")
                if sa < 0x1000 and s["raw_at"] != s["va"]:
                    self.bad("section-alignment", f"{name} must sit at its RVA in a low-alignment image")
            if s["flags"] & UNINITIALIZED and not s["flags"] & 0x40 and s["raw_size"]:
                self.bad("bss-raw-data", f"uninitialized {name} has raw data")
        if pe.sections and pe.size_of_image != expected:
            self.bad("size-of-image", f"SizeOfImage {pe.size_of_image:#x}, the sections end at {expected:#x}")
        filed = sorted((s for s in pe.sections if s["raw_size"]), key=lambda s: s["raw_at"])
        for a, b in zip(filed, filed[1:]):
            if a["raw_at"] + a["raw_size"] > b["raw_at"]:
                self.bad("section-overlap", f"{a['name']} and {b['name']} overlap in the file")
        if pe.entry and not self.executable(pe.entry):
            self.bad("entry", f"AddressOfEntryPoint {pe.entry:#x} is not in an executable section")
        if not pe.entry and not pe.characteristics & DLL:
            self.bad("entry", "an executable image has no entry point")

    def directories(self):
        pe = self.pe
        for index, (rva, size) in enumerate(pe.directories):
            if not size and not rva:
                continue
            name = DIRECTORIES[index]
            if index == SECURITY:
                if rva + size > len(pe.data):
                    self.bad("directory-range", f"{name} directory at file offset {rva:#x} runs past the file")
                continue
            if index == BOUND_IMPORT:
                continue  # in the headers
            if rva + size > pe.size_of_image:
                self.bad("directory-range", f"{name} directory {rva:#x}+{size:#x} is outside the image")
            elif self.section_of(rva, size) is None and index not in (DEBUG, IAT):
                self.bad("directory-range", f"{name} directory {rva:#x}+{size:#x} is not inside one section")

    def base_relocations(self):
        pe = self.pe
        rva, size = pe.directory(BASERELOC)
        if not size:
            return
        blob = self.read(rva, size)
        if blob is None:
            return
        at, last_page, seen = 0, -1, set()
        while at + 8 <= len(blob):
            page, block = struct.unpack_from("<II", blob, at)
            if block == 0 and page == 0:
                break
            if block < 8 or block % 4 or at + block > len(blob):
                self.bad("base-reloc-block", f"base relocation block at +{at:#x} has size {block}")
                return
            if page % 0x1000:
                self.bad("base-reloc-block", f"base relocation page {page:#x} is not page-aligned")
            if page <= last_page:
                self.bad("base-reloc-order", f"base relocation page {page:#x} follows {last_page:#x}")
            last_page = page
            for i in range((block - 8) // 2):
                entry = struct.unpack_from("<H", blob, at + 8 + 2 * i)[0]
                kind, target = entry >> 12, page + (entry & 0xFFF)
                if kind == 0:
                    continue
                if kind not in REL_KNOWN:
                    self.bad("base-reloc-type", f"base relocation at {target:#x} has type {kind}")
                    continue
                if target in seen:
                    self.bad("base-reloc-duplicate", f"two base relocations at {target:#x}")
                seen.add(target)
                width = REL_WIDTH.get(kind)
                if width is None:
                    continue
                s = self.section_of(target, width)
                if s is None:
                    self.bad("base-reloc-target", f"base relocation at {target:#x} is not in a section")
                    continue
                # The patched value itself may lie outside the image (large addends).
                if target + width > s["va"] + s["raw_size"]:
                    self.bad("base-reloc-target", f"base relocation at {target:#x} is in {s['name']}'s zero fill")
            at += block

    def thunks(self, rva, label):
        """Pointer-sized entries from rva to the terminating zero."""
        entries = []
        while True:
            value = self.pointer(rva + self.pe.ptr * len(entries))
            if value is None:
                self.bad("import-thunks", f"{label} thunks at {rva:#x} are not terminated inside a section")
                return entries
            if value == 0:
                return entries
            entries.append(value)
            if len(entries) > 1 << 20:
                self.bad("import-thunks", f"{label} thunks at {rva:#x} do not end")
                return entries

    def import_name(self, entry, label):
        ordinal_flag = 1 << (self.pe.ptr * 8 - 1)
        if entry & ordinal_flag:
            if entry & ~ordinal_flag & ~0xFFFF:
                self.bad("import-name", f"{label} ordinal import {entry:#x} has bits above the ordinal")
            return
        if entry >> 31:
            self.bad("import-name", f"{label} hint/name RVA {entry:#x} is too large")
        elif self.cstring(entry + 2) is None:
            self.bad("import-name", f"{label} hint/name at {entry:#x} is not a string in a section")

    def imports(self):
        pe = self.pe
        rva, size = pe.directory(IMPORT)
        if not size:
            return
        iat_rva, iat_size = pe.directory(IAT)
        at = rva
        while True:
            raw = self.read(at, 20)
            if raw is None:
                self.bad("import-table", f"import descriptor at {at:#x} is not in a section")
                return
            ilt, _, _, name_rva, first = struct.unpack("<5I", raw)
            if not any((ilt, name_rva, first)):
                break
            dll = self.cstring(name_rva)
            label = dll.decode("latin-1") if dll else f"descriptor at {at:#x}"
            if dll is None:
                self.bad("import-table", f"import descriptor at {at:#x} has no DLL name")
            # The loader walks the lookup table and overwrites the IAT, so the IAT
            # needs room for as many slots, not a terminator or equal contents
            # (GNU ld's auto-import points one at the referencing slot itself).
            names = self.thunks(ilt or first, label)
            for entry in names:
                self.import_name(entry, label)
            iat = self.section_of(first, pe.ptr * max(len(names), 1))
            if iat is None:
                self.bad("import-iat", f"{label}: IAT {first:#x} has no room for {len(names)} slots in a section")
            elif iat_size and not iat["flags"] & WRITE and not (
                    iat_rva <= first and first + pe.ptr * len(names) <= iat_rva + iat_size):
                # The loader makes only the IAT directory writable while it binds.
                self.bad("import-iat", f"{label}: read-only IAT {first:#x} is outside the IAT directory")
            at += 20
        delay_rva, delay_size = pe.directory(DELAY_IMPORT)
        at = delay_rva
        while delay_size:
            raw = self.read(at, 32)
            if raw is None:
                self.bad("delay-import", f"delay import descriptor at {at:#x} is not in a section")
                return
            attributes, name_rva, handle, iat, names_rva, _, _, _ = struct.unpack("<8I", raw)
            if not any((name_rva, iat, names_rva)):
                break
            dll = self.cstring(name_rva)
            label = dll.decode("latin-1") if dll else f"delay descriptor at {at:#x}"
            if not attributes & 1:
                self.bad("delay-import", f"{label}: delay descriptor is not RVA-based")
            if self.section_of(handle, pe.ptr) is None:
                self.bad("delay-import", f"{label}: module handle {handle:#x} is not in a section")
            names = self.thunks(names_rva, label)
            addresses = self.thunks(iat, label)
            for entry in names:
                self.import_name(entry, label)
            if len(names) != len(addresses):
                self.bad("delay-import", f"{label}: {len(names)} names, {len(addresses)} IAT entries")
            for value in addresses:
                if not self.va_in_image(value) or not self.executable(value - pe.image_base):
                    self.bad("delay-import", f"{label}: IAT entry {value:#x} is not a load thunk in the image")
                    break
            at += 32

    def exports(self):
        pe = self.pe
        rva, size = pe.directory(EXPORT)
        if not size:
            return
        raw = self.read(rva, 40)
        if raw is None:
            return
        (_, _, _, _, name_rva, _, nfunctions, nnames, functions, names_at,
         ordinals_at) = struct.unpack("<IIHHIIIIIII", raw)
        if self.cstring(name_rva) is None:
            self.bad("export-table", f"export DLL name at {name_rva:#x} is not a string")
        if nnames > nfunctions:
            self.bad("export-table", f"{nnames} export names for {nfunctions} functions")
        addresses = self.read(functions, 4 * nfunctions)
        if addresses is None:
            self.bad("export-table", f"export address table at {functions:#x} is not in a section")
            return
        for i, target in enumerate(struct.unpack(f"<{nfunctions}I", addresses)):
            if not target:
                continue
            if rva <= target < rva + size:
                forward = self.cstring(target)
                if forward is None or b"." not in forward:
                    self.bad("export-forwarder", f"export {i} forwarder at {target:#x} is not DLL.name")
            # Other targets may lie anywhere: absolute symbols export as RVAs too.
        names_raw, ordinals_raw = self.read(names_at, 4 * nnames), self.read(ordinals_at, 2 * nnames)
        if names_raw is None or ordinals_raw is None:
            self.bad("export-table", "export name or ordinal table is not in a section")
            return
        previous = None
        for i, (name_ptr, ordinal) in enumerate(zip(struct.unpack(f"<{nnames}I", names_raw),
                                                     struct.unpack(f"<{nnames}H", ordinals_raw))):
            name = self.cstring(name_ptr)
            if name is None:
                self.bad("export-name", f"export name {i} at {name_ptr:#x} is not a string")
                continue
            if ordinal >= nfunctions:
                self.bad("export-ordinal", f"export {name.decode('latin-1')} has ordinal index {ordinal} "
                         f"of {nfunctions}")
            if previous is not None and name < previous:
                self.bad("export-sorted", f"export names are not sorted: {previous.decode('latin-1')} "
                         f"then {name.decode('latin-1')}")
            previous = name

    def chpe(self):
        """Hybrid (ARM64EC/ARM64X) images list x64 and ARM64 unwind data apart."""
        rva, size = self.pe.directory(LOAD_CONFIG)
        if not size or not self.pe.is64:
            return False
        length = self.u32(rva) or 0
        return length > 0xC8 + 8 and bool(self.pointer(rva + 0xC8))

    def exception(self):
        pe = self.pe
        rva, size = pe.directory(EXCEPTION)
        if not size or self.chpe():
            return
        width = {AMD64: 12, ARM64: 8, ARMNT: 8}.get(pe.machine)
        if width is None:
            return
        if size % width:
            self.bad("pdata-size", f"exception directory size {size:#x} is not a multiple of {width}")
        blob = self.read(rva, size - size % width) or b""
        previous_end = previous_begin = -1
        for i in range(len(blob) // width):
            if width == 12:
                begin, end, unwind = struct.unpack_from("<III", blob, 12 * i)
            else:
                begin, unwind = struct.unpack_from("<II", blob, 8 * i)
                begin &= ~1  # Thumb bit
                end = begin + (4 * (unwind >> 2 & 0x7FF) if unwind & 3 else 0)
            if begin < previous_begin:
                self.bad("pdata-sorted", f"exception entry {i} at {begin:#x} is below {previous_begin:#x}")
            if begin == previous_begin or width == 12 and begin < previous_end:
                self.bad("pdata-overlap", f"exception entry {i} at {begin:#x} starts inside the previous one")
            if not self.executable(begin) or (end > begin and not self.executable(end - 1)):
                self.bad("pdata-range", f"exception entry {i} {begin:#x}..{end:#x} is not in executable code")
            if width == 12 and end <= begin:
                self.bad("pdata-range", f"exception entry {i} ends at {end:#x}, not after {begin:#x}")
            if width == 12 or not unwind & 3:
                if unwind % 4 or self.section_of(unwind, 4) is None:
                    self.bad("pdata-unwind", f"exception entry {i} unwind data {unwind:#x} is not in a section")
                elif width == 12:
                    header = self.read(unwind, 4)
                    version, codes = header[0] & 7, header[2]
                    if version not in (1, 2):
                        self.bad("pdata-unwind", f"exception entry {i} unwind version {version}")
                    elif self.section_of(unwind, 4 + 2 * codes) is None:
                        self.bad("pdata-unwind", f"exception entry {i} unwind codes run past their section")
            previous_begin, previous_end = begin, end

    def tls(self):
        pe = self.pe
        rva, size = pe.directory(TLS)
        if not size:
            return
        fmt = "<4Q" if pe.is64 else "<4I"
        raw = self.read(rva, struct.calcsize(fmt))
        if raw is None:
            return
        start, end, index, callbacks = struct.unpack(fmt, raw)
        if start > end or (start and not (self.va_in_image(start) and end <= pe.image_base + pe.size_of_image)):
            self.bad("tls", f"TLS template {start:#x}..{end:#x} is not in the image")
        if index and not self.va_in_image(index):
            self.bad("tls", f"TLS index slot {index:#x} is not in the image")
        if callbacks:
            if not self.va_in_image(callbacks):
                self.bad("tls", f"TLS callback array {callbacks:#x} is not in the image")
                return
            for value in self.thunks(callbacks - pe.image_base, "TLS callbacks"):
                if not self.va_in_image(value) or not self.executable(value - pe.image_base):
                    self.bad("tls", f"TLS callback {value:#x} is not executable code in the image")

    def load_config(self):
        pe = self.pe
        rva, size = pe.directory(LOAD_CONFIG)
        if not size:
            return
        length = self.u32(rva)
        if length is None:
            return
        if pe.is64:
            fields = {"cookie": 0x58, "seh": None, "cf_table": 0x80, "cf_count": 0x88, "cf_flags": 0x90}
        else:
            fields = {"cookie": 0x3C, "seh": 0x40, "seh_count": 0x44, "cf_table": 0x50, "cf_count": 0x54,
                      "cf_flags": 0x58}

        def field(name, width):
            offset = fields[name]
            if offset is None or offset + width > length:
                return None
            raw = self.read(rva + offset, width)
            return None if raw is None else int.from_bytes(raw, "little")

        cookie = field("cookie", pe.ptr)
        if cookie:
            s = self.section_of(cookie - pe.image_base, pe.ptr) if self.va_in_image(cookie) else None
            if s is None or not s["flags"] & WRITE:
                self.bad("load-config", f"security cookie {cookie:#x} is not writable data in the image")
        if not pe.is64:
            table, count = field("seh", 4), field("seh_count", 4)
            if table and count:
                entries = self.read(table - pe.image_base, 4 * count) if self.va_in_image(table) else None
                if entries is None:
                    self.bad("safeseh", f"SafeSEH table {table:#x} is not in the image")
                else:
                    handlers = struct.unpack(f"<{count}I", entries)
                    if list(handlers) != sorted(set(handlers)):
                        self.bad("safeseh", "SafeSEH handlers are not sorted and unique")
                    if any(not self.executable(h) for h in handlers):
                        self.bad("safeseh", "a SafeSEH handler is not in executable code")
        table, count, flags = field("cf_table", pe.ptr), field("cf_count", pe.ptr), field("cf_flags", 4)
        if table and count and flags is not None:
            stride = 4 + (flags >> 28 & 0xF)
            entries = self.read(table - pe.image_base, stride * count) if self.va_in_image(table) else None
            if entries is None:
                self.bad("guard-cf", f"CFG function table {table:#x} is not in the image")
                return
            targets = [struct.unpack_from("<I", entries, stride * i)[0] for i in range(count)]
            if targets != sorted(set(targets)):
                self.bad("guard-cf", "CFG function table is not sorted and unique")
            if any(not self.section_of(t) for t in targets):
                self.bad("guard-cf", "a CFG function table entry is not in a section")

    def debug(self):
        pe = self.pe
        rva, size = pe.directory(DEBUG)
        if not size:
            return
        if size % 28:
            self.bad("debug-directory", f"debug directory size {size} is not a multiple of 28")
        blob = self.read(rva, size - size % 28) or b""
        for i in range(len(blob) // 28):
            _, _, _, _, kind, length, address, pointer = struct.unpack_from("<IIHHIIII", blob, 28 * i)
            if pointer + length > len(pe.data):
                self.bad("debug-directory", f"debug entry {i} data runs past the end of the file")
                continue
            if address:
                s = self.section_of(address, length)
                if s is None or pointer != s["raw_at"] + address - s["va"]:
                    self.bad("debug-directory", f"debug entry {i} RVA {address:#x} and file offset {pointer:#x} "
                             "disagree")
            if kind == 2 and length >= 24:
                body = pe.data[pointer:pointer + length]
                if body[:4] == b"RSDS" and body.find(b"\0", 24) < 0:
                    self.bad("debug-directory", f"CodeView entry {i} PDB path is not terminated")

    def resources(self):
        rva, size = self.pe.directory(RESOURCE)
        if not size:
            return
        seen = set()

        def walk(offset, depth):
            if offset in seen or depth > 8:
                self.bad("resource-tree", f"resource directory at +{offset:#x} repeats or nests too deep")
                return
            seen.add(offset)
            header = self.read(rva + offset, 16)
            if header is None or offset + 16 > size:
                self.bad("resource-tree", f"resource directory at +{offset:#x} is outside the resources")
                return
            named, numbered = struct.unpack_from("<HH", header, 12)
            entries = self.read(rva + offset + 16, 8 * (named + numbered)) or b""
            for i in range(len(entries) // 8):
                name, target = struct.unpack_from("<II", entries, 8 * i)
                if name >> 31 and (name & 0x7FFFFFFF) + 2 > size:
                    self.bad("resource-tree", f"resource name at +{name & 0x7FFFFFFF:#x} is outside the resources")
                if target >> 31:
                    walk(target & 0x7FFFFFFF, depth + 1)
                elif target + 16 > size:
                    self.bad("resource-tree", f"resource data entry at +{target:#x} is outside the resources")
                else:
                    data_rva, data_size = struct.unpack("<II", self.read(rva + target, 8))
                    if data_size and self.section_of(data_rva, data_size) is None:
                        self.bad("resource-data", f"resource data {data_rva:#x}+{data_size:#x} is not in a section")

        walk(0, 0)


def check(path):
    with open(path, "rb") as f:
        data = f.read()
    try:
        image = Image(data)
    except (NotPE, struct.error):
        return None
    c = Checker(image)
    for step in (c.headers, c.sections, c.directories, c.base_relocations, c.imports, c.exports,
                 c.exception, c.tls, c.load_config, c.debug, c.resources):
        try:
            step()
        except (struct.error, IndexError, KeyError, ValueError, TypeError, ZeroDivisionError) as e:
            c.bad("unreadable", f"{step.__name__}: {type(e).__name__}: {e}")
    return c.problems
