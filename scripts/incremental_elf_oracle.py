"""Compare ELF relinks without confusing owned patch reserves with corruption.

In-place patches and full links retain their byte oracle. Re-placing patches
may change layout; compare their
loader-facing facts and global names, independently validate both images, and
compare their execution separately. This follows the Rust loader_view oracle.
"""

from bisect import bisect_right
from collections import Counter
from pathlib import Path
import struct

from elf_facts import DT_STRING, DT_VALUE, Elf, NotElf
from elf_verify import check


# Per machine: the relocation that fills a word with a symbol's address, those
# that fill a slot (at startup or at the first call), and COPY.
WORD = {62: 1, 183: 257, 243: 2, 3: 1}
SLOTS = {62: (6, 7), 183: (1025, 1026), 243: (5,), 3: (6, 7)}
COPY = {62: 5, 183: 1024, 243: 4, 3: 5}
# A module's number, and what else tells of a thread-local block.
MODULE = {62: 16, 183: 1028, 243: 7, 3: 35}
THREAD = {62: (16, 17, 18, 36), 183: (1028, 1029, 1030, 1031), 243: (7, 9, 11, 12), 3: (14, 35, 36, 37, 41)}


# What the loader writes when it relocates the image, and nothing after.
LOADED_ONCE = {".dynamic", ".got", ".data.rel.ro", ".tdata", ".init_array", ".fini_array", ".preinit_array"}


class Mismatch(Exception):
    pass


def _symbols(elf, dynamic=False):
    kind = 11 if dynamic else 2
    table = next((s for s in elf.sections if s["type"] == kind), None)
    return elf.symbols(table)[1:] if table else []


def global_symbols(elf):
    # A re-place may retain collected definitions and old visibility marks.
    # Every name a scratch link keeps must still have its type and binding.
    return {(s["name"], s["type"], s["bind"], s["shndx"] != 0)
            for s in _symbols(elf) if s["name"] and s["bind"] in (1, 2, 10)}


def _export_size(elf, symbol, bodies):
    if not symbol["shndx"] or (elf.machine == 243 and symbol["type"] == 2):
        return None
    body = bodies.get(symbol["name"]) if symbol["type"] == 2 else None
    entry, size = symbol["value"], symbol["size"]
    if not body or body["value"] == entry:
        return size
    # As in the Rust loader_view, a forwarded x86-64 export's dynamic size
    # covers only its jump. Verify the whole entry before comparing body sizes.
    if size in (5, 9) and symbol["shndx"] < len(elf.sections):
        code = _symbol_bytes(elf, symbol)
        jump = code.removeprefix(b"\xf3\x0f\x1e\xfa")
        if len(code) == size and len(jump) == 5 and jump[0] == 0xe9:
            if entry + size + struct.unpack_from("<i", jump, 1)[0] == body["value"]:
                return body["size"]
    raise Mismatch(f"invalid forwarding entry for {symbol['name']} at {entry:#x}")


def _named(elf):
    """The functions and variables by address: the first global name each
    has, and its size."""
    named = {}
    for s in _symbols(elf):
        if s["type"] in (1, 2) and s["size"] and 0 < s["shndx"] < 0xFF00:
            key = (s["bind"] == 0, s["name"])
            if s["value"] not in named or key < named[s["value"]][0]:
                named[s["value"]] = key, s["size"]
    return named


def memory_facts(elf):
    """Where a segment lets the program do more or less with a section than
    the section says, which variables the loader write-protects once it has
    relocated the image, and which sections it should but does not. That a
    section which is only read lies in a segment with code is layout."""
    facts = set()
    # Thread-local zeros take no memory of the image.
    sections = [s for s in elf.sections if s["flags"] & 2 and s["size"]
                and not (s["flags"] & 0x400 and s["type"] == 8)]
    for p in elf.segments:
        if p["type"] not in (1, 0x6474E552):
            continue
        held = [s for s in sections if p["vaddr"] <= s["addr"]
                and s["addr"] + s["size"] <= p["vaddr"] + p["memsz"]]
        if p["type"] != 1:
            # Which section a patch puts a constant table in is layout, but
            # not that nothing writes it.
            facts |= {("left out of relro", s["name"]) for s in sections
                      if s["flags"] & 1 and s["name"] in LOADED_ONCE and s not in held}
            end = p["vaddr"] + p["memsz"]
            facts |= {("relro", name) for start, ((_, name), size) in _named(elf).items()
                      if p["vaddr"] <= start and start + size <= end}
            continue
        writes, runs = bool(p["flags"] & 2), bool(p["flags"] & 1)
        code = any(s["flags"] & 4 for s in held)
        for s in held:
            if writes != bool(s["flags"] & 1):
                facts.add(("written", s["name"], writes))
            if runs != bool(s["flags"] & 4) and (not runs or writes or not code):
                facts.add(("run", s["name"], runs))
    return facts


def _places(elf):
    """Names an address by the variable or function that holds it, or else
    by its section: where either is, is layout."""
    named = _named(elf)
    starts = sorted(named)

    def place(address):
        i = bisect_right(starts, address) - 1
        if i >= 0:
            (_, name), size = named[starts[i]]
            if address < starts[i] + size:
                return f"{name}+{address - starts[i]:#x}"
        # Thread-local zeros take no memory: another section has their addresses.
        return next((s["name"] for s in elf.sections if s["flags"] & 2 and
                     not (s["flags"] & 0x400 and s["type"] == 8) and
                     s["addr"] <= address < s["addr"] + s["size"]), "nowhere")
    return place


def _word(elf, address):
    for s in elf.sections:
        if s["flags"] & 2 and s["type"] != 8 and s["addr"] <= address < s["addr"] + s["size"]:
            return elf.u("q" if elf.is64 else "i", s["offset"] + address - s["addr"])[0]
    raise Mismatch(f"a relocation at {address:#x} has no contents")


def relocation_facts(elf):
    """The loader's instructions which name a symbol or a thread-local, each
    as often as the image has it. How many slots an import has, and whether
    it is bound lazily, is layout: a slot is only (binds, name)."""
    place, rows = _places(elf), Counter()
    slots, word = SLOTS.get(elf.machine, ()), WORD.get(elf.machine)
    for section in elf.sections:
        if section["type"] not in (4, 9) or not section["flags"] & 2:
            continue
        symbols = elf.symbols(elf.sections[section["link"]])
        for offset, kind, symbol, addend in elf.relocations(section):
            name = symbols[symbol]["name"] if symbol < len(symbols) else ""
            where = place(offset)
            if name:
                rows["binds", name, kind == COPY.get(elf.machine)] = 1
                if kind in slots:
                    continue
                if addend is None:
                    addend = _word(elf, offset)
                # RISC-V has no other relocation for a slot of `.got`.
                if kind == word and addend == 0 and where == ".got":
                    continue
                rows["names", kind, name, addend, where] += 1
            elif kind in THREAD.get(elf.machine, ()):
                # A module's slot has the offset in the word after it.
                if kind == MODULE[elf.machine]:
                    addend = _word(elf, offset + (8 if elf.is64 else 4))
                elif addend is None:
                    addend = _word(elf, offset)
                rows["thread-local", kind, addend] += 1
    return {("relocation", *row, count) for row, count in rows.items()}


def loader_view(elf):
    facts = {("header", elf.is64, elf.e, elf.type, elf.machine,
              elf.flags, elf.osabi, bool(elf.entry))}
    facts |= memory_facts(elf) | relocation_facts(elf)
    versions = elf.versions()
    versym = next((s for s in elf.sections if s["type"] == 0x6FFFFFFF), None)
    dynamic = _symbols(elf, True)
    bodies = {}
    if elf.machine == 62 and dynamic:
        bodies = {s["name"]: s for s in _symbols(elf)
                  if s["type"] == 2 and s["bind"] in (1, 2) and 0 < s["shndx"] < len(elf.sections)}
    for i, symbol in enumerate(dynamic, 1):
        version = elf.u("H", versym["offset"] + 2 * i)[0] if versym else 0
        version_name = versions.get(version & 0x7FFF, "")
        size = _export_size(elf, symbol, bodies)
        facts.add(("dynamic symbol", symbol["name"], symbol["type"],
                   symbol["bind"], symbol["vis"], symbol["shndx"] != 0,
                   size, version_name, bool(version & 0x8000)))
    # Table addresses/sizes and whether an import is bound lazily are layout.
    layout_tags = {2, 3, 20, 23, 0x6FFFFFF9, 0x6FFFFFFA}
    valued_tags = set(DT_VALUE) | {27, 28, 33}  # constructor array lengths
    for section in elf.sections:
        if section["type"] == 6:
            strings = elf.sections[section["link"]]
            size, fmt = (16, "qQ") if elf.is64 else (8, "iI")
            for offset in range(section["offset"], section["offset"] + section["size"], size):
                tag, value = elf.u(fmt, offset)
                if tag == 0:
                    break
                if tag in DT_STRING:
                    facts.add(("dynamic", tag, elf.cstr(strings["offset"] + value)))
                elif tag in valued_tags:
                    facts.add(("dynamic", tag, value))
                elif tag not in layout_tags:
                    facts.add(("dynamic", tag))
        elif section["type"] == 0x6FFFFFFE:
            strings = elf.sections[section["link"]]
            offset = section["offset"]
            for _ in range(section["info"]):
                _, count, name, aux, next_record = elf.u("HHIII", offset)
                library = elf.cstr(strings["offset"] + name)
                entry = offset + aux
                for _ in range(count):
                    _, flags, _, name, next_aux = elf.u("IHHII", entry)
                    facts.add(("version", library, elf.cstr(strings["offset"] + name), flags))
                    if not next_aux:
                        break
                    entry += next_aux
                if not next_record:
                    break
                offset += next_record
        elif section["type"] in (4, 9) and section["flags"] & 2:
            if any(kind == {62: 37, 183: 1032, 243: 58, 3: 42}.get(elf.machine)
                   for _, kind, _, _ in elf.relocations(section)):
                facts.add(("indirect function",))
        elif section["type"] == 7 and section["flags"] & 2:
            offset, end = section["offset"], section["offset"] + section["size"]
            alignment = max(4, section["align"])
            while offset + 12 <= end:
                namesize, size, kind = elf.u("III", offset)
                name_start = offset + 12
                body = (name_start + namesize + alignment - 1) & -alignment
                # Build IDs describe the different bytes of each valid layout.
                name = elf.data[name_start:name_start + namesize]
                value = b"" if name.startswith(b"GNU") and kind == 3 else elf.data[body:body + size]
                facts.add(("note", name, kind, value))
                offset = (body + size + alignment - 1) & -alignment
    for segment in elf.segments:
        kind = segment["type"]
        if kind == 7:
            facts.add(("TLS", segment["memsz"], segment["align"]))
        elif kind == 0x6474E551:
            facts.add(("stack", segment["flags"]))
        elif kind in {2, 3, 0x6474E550, 0x6474E552, 0x6474E553}:
            facts.add(("segment", kind))
            if kind == 3:
                facts.add(("interpreter", elf.data[segment["offset"]:
                           segment["offset"] + segment["filesz"]]))
    return facts


def _symbol_bytes(elf, symbol):
    section = elf.sections[symbol["shndx"]]
    if section["type"] == 8:
        return bytes(symbol["size"])
    start = section["offset"] + symbol["value"] - section["addr"]
    return elf.data[start:start + symbol["size"]]


def compare_images(patched, fresh, *, byte_identity, data_symbols=None):
    patched, fresh = Path(patched), Path(fresh)
    contents = [path.read_bytes() for path in (patched, fresh)]
    if byte_identity and contents[0] != contents[1]:
        raise Mismatch("byte-preserving relink differs from its scratch link")
    images = []
    for path, data in zip((patched, fresh), contents):
        try:
            images.append(Elf(data))
            problems = check(path)
        except (NotElf, struct.error, IndexError, KeyError, ZeroDivisionError) as error:
            raise Mismatch(f"invalid ELF {path.name}: {type(error).__name__}: {error}") from error
        if problems is None or problems:
            raise Mismatch(f"invalid ELF {path.name}: {problems!r}")
    actual, expected = map(loader_view, images)
    missing = expected - actual
    extra = actual - expected
    if missing or extra:
        raise Mismatch(f"loader facts differ: missing {sorted(missing, key=repr)!r}; extra {sorted(extra, key=repr)!r}")
    missing = global_symbols(images[1]) - global_symbols(images[0])
    if missing:
        raise Mismatch(f"scratch global symbols missing or changed: {sorted(missing)!r}")
    for name, alignment in (data_symbols or {}).items():
        symbols = [{s["name"]: s for s in _symbols(elf)} for elf in images]
        if name not in symbols[1]:  # A scratch GC link may collect unused data.
            continue
        if name not in symbols[0]:
            raise Mismatch(f"missing data symbol {name}")
        for elf, table in zip(images, symbols):
            if table[name]["value"] % alignment:
                raise Mismatch(f"data symbol {name} lost alignment {alignment}")
        if _symbol_bytes(images[0], symbols[0][name]) != _symbol_bytes(images[1], symbols[1][name]):
            raise Mismatch(f"data symbol {name} differs from the scratch link")


def compare_execution(actual, expected):
    for label, result in (("cached", actual), ("scratch", expected)):
        if result.returncode < 0:
            raise Mismatch(f"{label} program died with signal {-result.returncode}")
    def outcome(result):
        return result.returncode, result.stdout, result.stderr
    if outcome(actual) != outcome(expected):
        raise Mismatch(f"execution differs: cached {outcome(actual)!r}; scratch {outcome(expected)!r}")
