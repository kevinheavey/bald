"""Reference semantics for ordered direct ELF64 objects with ordinary allocated sections."""

from collections import Counter, defaultdict
import struct

from elf_facts import Elf
from static_elf_verification import require, section, static_image


# Section type, section flags, load permissions.
SECTIONS = {".text": (1, 6, 5), ".rodata": (1, 2, 4), ".data": (1, 3, 6), ".bss": (8, 3, 6)}
WIDTH = {1: 8, 2: 4, 4: 4, 10: 4, 11: 4, 24: 8}
MASK = (1 << 64) - 1


class Rejected(Exception):
    """A link error required by the reference semantics."""


def extent(name, size, reserved):
    if not size or not reserved or name != ".text":
        return size
    need = size + size // 2 + 48
    return min(rung for power in range(5, 64) for rung in (1 << power, 3 << (power - 1)) if rung >= need)


def field(kind, address, addend, place):
    relative = kind in (2, 4, 24)
    bits = (address + addend - (place if relative else 0)) & MASK
    if kind in (2, 4, 11):
        signed = bits if bits < (1 << 63) else bits - (1 << 64)
        if not -(1 << 31) <= signed < (1 << 31):
            raise Rejected("out of range")
    if kind == 10 and bits >= 1 << 32:
        raise Rejected("out of range")
    width = WIDTH[kind]
    return bits.to_bytes(8, "little")[:width]


class StaticLink:
    def __init__(self, objects, reserved):
        self.objects = [Elf(data) for data in objects]
        self.symbols = []
        self.placements = {}
        self.sizes = dict.fromkeys(SECTIONS, 0)
        self.definitions = {}
        demands = set()
        for file, obj in enumerate(self.objects):
            require((obj.is64, obj.e, obj.machine, obj.type) == (True, "<", 62, 1), "expected x86-64 ET_REL")
            symtab = section(obj, ".symtab")
            for sec in obj.sections:
                if sec["flags"] & 2:
                    require(sec["name"] in SECTIONS, f"unsupported allocated input {sec['name']}")
                elif sec["type"] == 4:
                    require(sec["link"] == symtab["idx"] and obj.sections[sec["info"]]["flags"] & 2,
                            "expected a relocation table for an allocated contribution")
                else:
                    require(sec["type"] in (0, 2, 3) or sec["name"] in (".note.GNU-stack", ".comment"),
                            f"unsupported input metadata {sec['name']}")
            for sec in (s for s in obj.sections if s["flags"] & 2):
                name = sec["name"]
                require((sec["type"], sec["flags"]) == SECTIONS[name][:2], f"unexpected section {sec}")
                align = max(sec["align"], 1)
                require(align & (align - 1) == 0, "invalid input alignment")
                start = (self.sizes[name] + align - 1) // align * align
                self.placements[file, sec["idx"]] = (name, start)
                self.sizes[name] = start + extent(name, sec["size"], reserved)
            symbols = obj.symbols(symtab)
            self.symbols.append(symbols)
            for index, sym in enumerate(symbols):
                require(sym["type"] in (0, 1, 2, 3, 4), "unsupported input symbol type")
                if sym["shndx"] and sym["shndx"] < len(obj.sections):
                    require(sym["value"] + sym["size"] <= obj.sections[sym["shndx"]]["size"],
                            "symbol extends beyond its contribution")
                if sym["bind"] == 0:
                    continue
                name = sym["name"]
                require(sym["bind"] in (1, 2) and sym["vis"] == 0, "unexpected binding")
                if sym["shndx"] == 0:
                    if sym["bind"] == 1:
                        demands.add(name)
                    continue
                require((file, sym["shndx"]) in self.placements, "expected a section definition")
                old = self.definitions.get(name)
                if old is None or old[0] == 2 and sym["bind"] == 1:
                    self.definitions[name] = (sym["bind"], file, index)
                elif old[0] == sym["bind"] == 1:
                    raise Rejected("duplicate symbol: " + name)
        missing = demands - self.definitions.keys()
        if missing:
            raise Rejected("undefined symbol: " + min(missing))

    def address(self, bases, file, index):
        symbol = self.symbols[file][index]
        if symbol["bind"]:
            definition = self.definitions.get(symbol["name"])
            if definition is None:
                require(symbol["bind"] == 2, "required reference escaped resolution")
                return 0
            _, file, index = definition
            symbol = self.symbols[file][index]
        name, start = self.placements[file, symbol["shndx"]]
        return bases[name] + start + symbol["value"]

    def contributions(self, bases):
        for file, obj in enumerate(self.objects):
            bodies = {s["idx"]: bytearray(obj.body(s)) for s in obj.sections if s["flags"] & 2 and s["type"] != 8}
            for table in (s for s in obj.sections if s["type"] == 4):
                dest = table["info"]
                name, start = self.placements[file, dest]
                require(table["link"] == section(obj, ".symtab")["idx"] and table["entsize"] == 24, "invalid RELA")
                for offset, info, addend in struct.iter_unpack("<QQq", obj.body(table)):
                    kind = info & 0xffffffff
                    require(kind in WIDTH, f"unsupported relocation {kind}")
                    address = self.address(bases, file, info >> 32)
                    value = field(kind, address, addend, bases[name] + start + offset)
                    require(offset + len(value) <= len(bodies[dest]), "invalid input relocation offset")
                    bodies[dest][offset:offset + len(value)] = value
            for idx, body in bodies.items():
                yield (*self.placements[file, idx], body)

    def check_image(self, path, fixed):
        elf, _, _ = static_image(path, None)
        sections = {name: section(elf, name) for name in SECTIONS}
        bases = {name: sec["addr"] for name, sec in sections.items()}
        require(all(bases[n] == v for n, v in fixed.items()), "output ignored requested address")
        spans = sorted((s["addr"], s["addr"] + s["size"]) for s in sections.values())
        require(all(end <= start for (_, end), (start, _) in zip(spans, spans[1:])), "sections overlap")
        for name, (kind, flags, permissions) in SECTIONS.items():
            sec = sections[name]
            start, end = sec["addr"], sec["addr"] + sec["size"]
            require((sec["type"], sec["flags"]) == (kind, flags), f"{name} flags/type")
            require(sec["size"] == self.sizes[name], f"{name} has the wrong extent")
            loads = [p for p in elf.segments if p["type"] == 1 and
                     p["vaddr"] <= start and end <= p["vaddr"] + p["memsz"] and p["flags"] == permissions]
            require(len(loads) == 1, f"{name} must be mapped exactly once with permissions {permissions}")
            load = loads[0]
            if kind == 8:
                require(start >= load["vaddr"] + load["filesz"], ".bss must be zero-filled by the loader")
            else:
                require(sec["offset"] == load["offset"] + start - load["vaddr"]
                        and end <= load["vaddr"] + load["filesz"], f"{name} file mapping")
        for (file, idx), (name, offset) in self.placements.items():
            align = max(1, self.objects[file].sections[idx]["align"])
            require((bases[name] + offset) % align == 0, "misaligned input contribution")
        image = memoryview(elf.data)
        for name, start, data in self.contributions(bases):
            offset = sections[name]["offset"] + start
            require(image[offset:offset + len(data)] == data, f"wrong bytes at {name}+{start:#x}")
        # Unstripped ordinary locals may share the same name across objects.
        # Compare their records as a multiset so one cannot stand in for two.
        def retained_local(sym):
            return (sym["bind"] == 0 and sym["type"] in (0, 1, 2) and sym["name"]
                    and not sym["name"].startswith(".L"))
        def local_key(sym, value, section_index):
            return sym["name"], sym["type"], sym["size"], value, section_index
        wanted_locals = Counter()
        for file, symbols in enumerate(self.symbols):
            for index, sym in enumerate(symbols):
                placed = self.placements.get((file, sym["shndx"]))
                if placed is not None and retained_local(sym):
                    wanted_locals[local_key(sym, self.address(bases, file, index), sections[placed[0]]["idx"])] += 1
        reported_locals = Counter()
        reported = defaultdict(list)
        for sym in elf.symbols(section(elf, ".symtab")):
            if sym["bind"]:
                reported[sym["name"]].append(sym)
            elif retained_local(sym):
                reported_locals[local_key(sym, sym["value"], sym["shndx"])] += 1
        missing_locals = wanted_locals - reported_locals
        require(not missing_locals, f"missing local symbols {missing_locals}")
        for name, (binding, file, index) in self.definitions.items():
            actual = reported[name]
            origin = self.symbols[file][index]
            out_name, _ = self.placements[file, origin["shndx"]]
            require(len(actual) == 1 and actual[0]["value"] == self.address(bases, file, index)
                    and actual[0]["shndx"] == sections[out_name]["idx"] and actual[0]["bind"] == binding
                    and (actual[0]["type"], actual[0]["size"]) == (origin["type"], origin["size"]),
                    f"wrong output symbol {name}")
        _, file, index = self.definitions["_start"]
        require(elf.entry == self.address(bases, file, index), "wrong entry")
        return {name: self.address(bases, file, index) for name, (_, file, index) in self.definitions.items()}
