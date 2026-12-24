"""What a PE image promises, in terms that do not depend on where a patch put things.

`views(data)` gives comparable facts of an image: the header fields the loader obeys, the
imports and exports by name, the symbols without their places, the size and callbacks of
the TLS template, and the entries of `__CTOR_LIST__` and `__DTOR_LIST__`, by the names of
the functions they call, in order.
"""

from collections import Counter
import re
import struct

from pe_verify import DLL, EXPORT, IMPORT, TLS, Checker, Image


class Facts:
    def __init__(self, data):
        self.pe = Image(data)
        self.at = Checker(self.pe)

    def symbols(self):
        """(name, RVA or None, type, storage class) of each COFF symbol, without auxiliary records."""
        pe, i = self.pe, 0
        strings = pe.symbol_table+18*pe.nsymbols
        while i < pe.nsymbols:
            name, value, section, kind, storage, more = struct.unpack_from("<8sIhHBB", pe.data, pe.symbol_table+18*i)
            if name.startswith(b"\0\0\0\0"):
                start = strings+struct.unpack("<I", name[4:])[0]
                name = pe.data[start:pe.data.index(b"\0", start)]
            place = pe.sections[section-1]["va"]+value if 0 < section <= len(pe.sections) else None
            yield name.rstrip(b"\0").decode("latin-1"), place, kind, storage
            i += 1+more

    def named(self):
        """The symbols without places, sections and labels that the compiler numbers.

        Nor those that a patch gives the jumps to the functions it moved (`bald_dwarf_retire::jumps`)."""
        return Counter((name, place is None, kind, storage) for name, place, kind, storage in self.symbols()
                       if name and not name.startswith(".") and not re.match(r"L\w*\d+$|_?_ZThn0_\d", name))

    def functions(self):
        names = {}
        for name, place, _, _ in self.symbols():
            if place is not None and not name.startswith("."):
                names.setdefault(place, set()).add(name)
        return names

    def target(self, rva):
        """Where a function's code is: past the jump that a patch left at its old place."""
        for _ in range(4):
            code = self.at.read(rva, 5)
            if not code or code[0] != 0xE9:
                break
            rva = (rva+5+struct.unpack("<i", code[1:])[0]) & 0xFFFFFFFF
        return rva

    def runtime_lists(self):
        """The two lists' entries. A list ends at its first zero, as the runtime reads it."""
        width, names, found = self.pe.ptr, self.functions(), {}
        for rva, known in names.items():
            for kind in ("CTOR", "DTOR"):
                if known & {f"__{kind}_LIST__", f"___{kind}_LIST__"}:
                    entries, at = [], rva+width
                    while entry := self.at.pointer(at):
                        place = self.target(entry-self.pe.image_base)
                        entries.append(sorted(names.get(place, ["?"])))
                        at += width
                    found[kind] = (self.at.pointer(rva), entries)
        return found

    def imports(self):
        rva, size = self.pe.directory(IMPORT)
        found = Counter()
        while size and (row := struct.unpack("<5I", self.at.read(rva, 20)))[3]:
            at, library = row[0] or row[4], self.at.cstring(row[3]).lower()
            while thunk := self.at.pointer(at):
                ordinal = thunk >> (8*self.pe.ptr-1)
                found[library, thunk & 0xFFFF if ordinal else self.at.cstring(thunk+2)] += 1
                at += self.pe.ptr
            rva += 20
        return found

    def exports(self):
        rva, size = self.pe.directory(EXPORT)
        if not size:
            return None
        base, _, count, _, names, ordinals = struct.unpack("<6I", self.at.read(rva+16, 24))
        return [(self.at.cstring(self.at.u32(names+4*i)), base+struct.unpack("<H", self.at.read(ordinals+2*i, 2))[0])
                for i in range(count)]

    def tls(self):
        rva, size = self.pe.directory(TLS)
        if not size:
            return None
        start, end, _, callbacks = (self.at.pointer(rva+i*self.pe.ptr) for i in range(4))
        names, found, at = self.functions(), [], callbacks-self.pe.image_base
        while entry := self.at.pointer(at):
            found.append(sorted(names.get(self.target(entry-self.pe.image_base), ["?"])))
            at += self.pe.ptr
        return end-start, found

    def header(self):
        pe, names = self.pe, self.functions()
        return (pe.machine, pe.image_base, pe.subsystem, pe.dll_characteristics, pe.characteristics & DLL,
                sorted(names.get(self.target(pe.entry), ["?"])))


def views(data):
    facts = Facts(data)
    return {"header": facts.header(), "imports": facts.imports(), "exports": facts.exports(), "symbols": facts.named(),
            "thread-local storage": facts.tls(), "constructors": facts.runtime_lists()}
