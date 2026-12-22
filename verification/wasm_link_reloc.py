"""Compare every WebAssembly relocation type with its formula in Lean.

The objects here have each type in the places that can hold it, with
several addends. LLD and Bald link them. Symbol values are read from the
finished module's exports, tables and contents, not from the linker, and
WasmLinkRelocReplay says whether each field holds the number it should."""

import argparse
from dataclasses import dataclass, field
import os
from pathlib import Path
import subprocess
import tempfile

FUNC, DATA, GLOBAL, SECTION, TAG, TABLE = range(6)
KINDS = ("func", "data", "global", "section", "tag", "table")
WEAK, HIDDEN, UNDEFINED, TLS, NAMED = 1, 4, 0x10, 0x100, 0x40
ADDS = {3, 4, 5, 8, 9, 11, 14, 15, 16, 17, 21, 22, 23, 25, 27}
WIDTHS = {**dict.fromkeys((2, 5, 8, 9, 13, 23, 26), 4), **dict.fromkeys((16, 19, 22, 27), 8),
          **dict.fromkeys((14, 15, 17, 18, 24, 25), 10)}
END = b"\x0b"
# LLD asks for these before it accepts thread-local segments.
THREADS = ("atomics", "bulk-memory")


def require(ok, reason):
    if not ok:
        raise AssertionError(reason)


def uleb(n, width=0):
    out = bytearray()
    while True:
        n, low = n >> 7, n & 127
        more = n or len(out)+1 < width
        out.append(low | (128 if more else 0))
        if not more:
            return bytes(out)


def sleb(n):
    out = bytearray()
    while True:
        low, n = n & 127, n >> 7
        if n == -(low >> 6):
            return bytes(out) + bytes([low])
        out.append(low | 128)


def vector(items):
    return uleb(len(items)) + b"".join(items)


def text(s):
    return uleb(len(s)) + s.encode()


def section(number, payload):
    return bytes([number]) + uleb(len(payload)) + payload


def custom(name, payload):
    return section(0, text(name) + payload)


@dataclass
class Use:
    """A relocated field: its type, symbol or type index, and addend."""
    kind: int
    target: object
    addend: int = 0
    offset: int = 0
    found: str = "defined"

    def width(self):
        return WIDTHS.get(self.kind, 5)

    def blank(self):
        return uleb(0, self.width()) if self.width() in (5, 10) else bytes(self.width())


@dataclass
class Contents:
    data: bytearray = field(default_factory=bytearray)
    uses: list = field(default_factory=list)

    def add(self, *parts):
        for part in parts:
            if isinstance(part, Use):
                part.offset = len(self.data)
                self.uses.append(part)
                part = part.blank()
            self.data += part


@dataclass
class Object:
    """Definitions in the order given. Function bodies have no locals."""
    wide: bool
    types: list
    functions: dict           # name: (type, Contents)
    data: dict                # name: (segment name, flags, Contents)
    globals: dict = field(default_factory=dict)   # name: value
    tags: dict = field(default_factory=dict)      # name: type
    tables: dict = field(default_factory=dict)    # name: minimum size
    customs: dict = field(default_factory=dict)   # name: Contents
    missing: dict = field(default_factory=dict)   # name: FUNC or DATA, weak
    features: tuple = ()

    def write(self, path):
        limit = 4 if self.wide else 0
        absent = [name for name, kind in self.missing.items() if kind == FUNC]
        imports = [text("env") + text("__linear_memory") + b"\x02" + bytes([limit]) + uleb(0),
                   text("env") + text("__indirect_function_table") + b"\x01\x70" + bytes([limit]) + uleb(0)]
        imports += [text("env") + text(name) + b"\x00" + uleb(0) for name in absent]
        bodies = [body for _, body in self.functions.values()]
        code, starts = b"", []
        for body in bodies:
            data = b"\0" + bytes(body.data)
            code += uleb(len(data))
            starts.append(len(uleb(len(bodies))) + len(code) + 1)
            code += data
        segments, positions = b"", []
        for _, _, contents in self.data.values():
            segments += b"\0" + (b"\x42" if self.wide else b"\x41") + b"\0" + END + uleb(len(contents.data))
            positions.append(len(uleb(len(self.data))) + len(segments))
            segments += contents.data
        parts = [(1, vector([b"\x60" + uleb(len(p)) + p + uleb(len(r)) + r for p, r in self.types])),
                 (2, vector(imports)),
                 (3, vector([uleb(t) for t, _ in self.functions.values()]))]
        if self.tables:
            parts.append((4, vector([b"\x70\0" + uleb(n) for n in self.tables.values()])))
        if self.tags:
            parts.append((13, vector([b"\0" + uleb(t) for t in self.tags.values()])))
        if self.globals:
            parts.append((6, vector([b"\x7f\x01\x41" + sleb(v) + END for v in self.globals.values()])))
        parts += [(12, uleb(len(self.data))), (10, uleb(len(bodies)) + code),
                  (11, uleb(len(self.data)) + segments)]
        numbers = {number: i for i, (number, _) in enumerate(parts)}

        names, table = {}, []

        def symbol(name, kind, flags, rest):
            names[name] = len(table)
            table.append(bytes([kind]) + uleb(flags) + rest)

        for i, name in enumerate(self.functions):
            symbol(name, FUNC, HIDDEN, uleb(len(absent)+i) + text(name))
        for i, (name, (_, flags, contents)) in enumerate(self.data.items()):
            symbol(name, DATA, HIDDEN | (TLS if flags & 2 else 0),
                   text(name) + uleb(i) + uleb(0) + uleb(len(contents.data)))
        for kind, group in ((GLOBAL, self.globals), (TAG, self.tags)):
            for i, name in enumerate(group):
                symbol(name, kind, HIDDEN, uleb(i) + text(name))
        symbol("__indirect_function_table", TABLE, UNDEFINED, uleb(0))
        for i, name in enumerate(self.tables):
            symbol(name, TABLE, HIDDEN, uleb(i+1) + text(name))
        for name, kind in self.missing.items():
            symbol(name, kind, WEAK | UNDEFINED, uleb(absent.index(name)) if kind == FUNC else text(name))
        for i, name in enumerate(self.customs):
            symbol(name, SECTION, 2, uleb(len(parts)+i))

        def relocations(name, target, uses):
            rows = [bytes([u.kind]) + uleb(base+u.offset) +
                    uleb(u.target if u.kind == 6 else names[u.target]) +
                    (sleb(u.addend) if u.kind in ADDS else b"") for base, u in uses]
            return custom("reloc." + name, uleb(target) + vector(rows)) if rows else b""

        info = vector([text(name) + uleb(3) + uleb(flags) for name, flags, _ in self.data.values()])
        linking = b"\x02" + section(5, info) + section(8, vector(table))
        out = b"\0asm\1\0\0\0" + b"".join(section(*p) for p in parts)
        out += b"".join(custom(name, bytes(c.data)) for name, c in self.customs.items())
        out += custom("linking", linking)
        out += relocations("CODE", numbers[10], [(s, u) for s, b in zip(starts, bodies) for u in b.uses])
        out += relocations("DATA", numbers[11],
                           [(p, u) for p, d in zip(positions, self.data.values()) for u in d[2].uses])
        for i, (name, contents) in enumerate(self.customs.items()):
            out += relocations(name, len(parts)+i, [(0, u) for u in contents.uses])
        if self.features:
            out += custom("target_features", vector([b"+" + text(f) for f in self.features]))
        Path(path).write_bytes(out)


class Reader:
    def __init__(self, data, at=0):
        self.data, self.at = data, at

    def byte(self):
        self.at += 1
        return self.data[self.at-1]

    def u(self):
        value = shift = 0
        while True:
            b = self.byte()
            value |= (b & 127) << shift
            shift += 7
            if b < 128:
                return value

    def s(self):
        start = self.at
        value = self.u()
        bits = 7*(self.at-start)
        return value - (1 << bits) if value >> (bits-1) else value

    def take(self, n):
        self.at += n
        return self.data[self.at-n:self.at]

    def text(self):
        return self.take(self.u()).decode()

    def limits(self):
        flags = self.byte()
        return self.u(), self.u() if flags & 1 else None

    def constant(self):
        """A constant expression. Its bases are zero in a shared module."""
        value = 0
        while (op := self.byte()) != 0x0b:
            if op in (0x41, 0x42):
                value += self.s()
            elif op == 0x23:
                self.u()
            else:
                require(op in (0x6a, 0x7c), ("constant expression", hex(op)))
        return value


class Module:
    """What the test needs from a finished module."""

    def __init__(self, path):
        r = Reader(Path(path).read_bytes(), 8)
        self.types, self.tags, self.tables, self.globals = [], [], [], []
        self.bodies, self.exports, self.slots, self.customs = [], {}, {}, {}
        self.active, self.passive, self.imported = [], [], 0
        while r.at < len(r.data):
            number, size = r.byte(), r.u()
            end = r.at + size
            self.section(number, r, end)
            r.at = end

    def section(self, number, r, end):
        if number == 0:
            name = r.text()
            self.customs[name] = r.take(end-r.at)
            return
        start, count = r.at, r.u()
        for _ in range(count if number not in (8, 12) else 0):
            if number == 1:
                require(r.byte() == 0x60, "function type")
                self.types.append((r.take(r.u()), r.take(r.u())))
            elif number == 2:
                r.text(), r.text()
                kind = r.byte()
                if kind == 0:
                    r.u()
                    self.imported += 1
                elif kind == 1:
                    r.byte()
                    self.tables.append(r.limits())
                elif kind == 2:
                    r.limits()
                elif kind == 3:
                    r.take(2)
                    self.globals.append(None)
                else:
                    r.byte()
                    self.tags.append(r.u())
            elif number == 4:
                r.byte()
                self.tables.append(r.limits())
            elif number == 13:
                r.byte()
                self.tags.append(r.u())
            elif number == 6:
                r.take(2)
                self.globals.append(r.constant())
            elif number == 7:
                name = r.text()
                self.exports[name] = (r.byte(), r.u())
            elif number == 9:
                flags = r.u()
                require(flags in (0, 2), ("element segment", flags))
                if flags:
                    r.u()
                slot = r.constant()
                if flags:
                    r.byte()
                for _ in range(r.u()):
                    self.slots[r.u()] = slot
                    slot += 1
            elif number == 10:
                size = r.u()
                self.bodies.append((r.at-start, r.take(size)))
            elif number == 11:
                flags = r.u()
                address = r.constant() if flags == 0 else None
                contents = r.take(r.u())
                if flags == 0:
                    self.active.append((address, contents))
                else:
                    self.passive.append(contents)

    def value(self, name):
        """An exported data symbol's address."""
        kind, index = self.exports[name]
        require(kind == 3, (name, "is not a global"))
        return self.globals[index]

    def body(self, name):
        kind, index = self.exports[name]
        require(kind == 0, (name, "is not a function"))
        return self.bodies[index-self.imported]

    def bytes_at(self, address, size):
        for start, contents in self.active:
            if start <= address and address+size <= start+len(contents):
                return contents[address-start:address-start+size]
        raise AssertionError(f"address {address:#x} has no contents")


# Marks thread-local contents, so that they can be found in the output.
MARK = b"thread!!"
FIRST = b"first object's part"
CUSTOMS = (".debug_x", ".debug_ranges", ".debug_loc", "notes")


def filled(data):
    return Contents(bytearray(data))


def padding(path, wide, shared, features):
    """Something of every kind, so that no index or offset stays the same.
    The links export `first`, which reaches the rest."""
    body = Contents()
    const = b"\x42" if wide else b"\x41"
    kinds = ((24 if wide else 12), (17 if wide else 11)) if shared else ((18 if wide else 1), (15 if wide else 4))
    body.add(const, Use(kinds[0], "other"), b"\x1a", const, Use(kinds[1], "early"), b"\x1a",
             b"\x23", Use(7, "early_global"), b"\x1a", b"\xfc\x10", Use(20, "early_table"), b"\x1a",
             b"\x43\0\0\0\0", b"\x08", Use(10, "early_tag"), END)
    Object(wide, [(b"\x7d", b""), (b"", b"")],
           {"other": (0, filled(b"\x01"*300 + END)), "first": (1, body)},
           {"early": (".data.early", 0, filled(bytes(24)))},
           globals={"early_global": 1}, tags={"early_tag": 0}, tables={"early_table": 30},
           customs={name: filled(FIRST) for name in CUSTOMS}, features=features).write(path)


def addends(kind, wide):
    if kind not in ADDS:
        return (0,)
    # Pointers may wrap below zero when the field is as wide as an address.
    return (0, 8, -8, -100000) if kind in ((15, 16, 17) if wide else (4, 5, 11)) else (0, 8, -8)


def fields(path, wide, threads, shared, features):
    """An object that uses every type which fits the kind of link."""
    code = Contents()
    const, zero = (b"\x42", b"\x42\0") if wide else (b"\x41", b"\x41\0")

    def constants(kinds, target, found="defined"):
        for kind in kinds:
            for addend in addends(kind, wide) if found == "defined" else (0, 8) if kind in ADDS else (0,):
                op = b"\x42" if kind in (15, 17, 18, 24, 25) else b"\x41"
                code.add(op, Use(kind, target, addend, found=found), b"\x1a")

    def loads(kinds, target, found="defined"):
        for kind in kinds:
            for addend in (0, 8, -8) if found == "defined" else (0, 8):
                code.add(zero, b"\x28\x02", Use(kind, target, addend, found=found), b"\x1a")

    code.add(b"\x10", Use(0, "work"))
    code.add(zero, b"\x11", Use(6, 2), Use(20, "__indirect_function_table"))
    code.add(b"\xfc\x10", Use(20, "own_table"), b"\x1a")
    code.add(b"\x23", Use(7, "own_global"), b"\x1a")
    constants((11, 17) if wide else (11,), "value")
    constants((12, 24) if wide else (12,), "work")
    if not shared:
        constants((1, 18) if wide else (1,), "work")
        constants((4, 15) if wide else (4,), "value")
        loads((3, 14) if wide else (3,), "value")
        constants((1, 18) if wide else (1,), "no_function", "absent")
        constants((4, 15) if wide else (4,), "no_data", "absent")
        loads((3, 14) if wide else (3,), "no_data", "absent")
        code.add(b"\x23", Use(7, "work"), b"\x1a", b"\x23", Use(7, "value"), b"\x1a")
    if not shared:
        constants((21, 25) if wide else (21,), "mine")
        code.add(const, Use(25 if wide else 21, "spare"), b"\x1a")
    if threads:
        constants((4, 15) if wide else (4,), "mine")
        loads((3, 14) if wide else (3,), "mine")
    code.add(b"\x41\0\x08", Use(10, "own_tag"), END)

    data = Contents()
    names = ((2, "work"), (19, "work"), (5, "value"), (16, "value"), (23, "value"), (27, "value"), (26, "work"))
    if not shared:
        for kind, target in names:
            for addend in addends(kind, wide):
                data.add(Use(kind, target, addend), bytes(8-WIDTHS[kind]))
        for kind, target in ((2, "no_function"), (5, "no_data"), (23, "no_data")):
            data.add(Use(kind, target, found="absent"), bytes(4))
    data.add(b"filler.")

    customs = {}
    for name in CUSTOMS:
        c = customs[name] = Contents()
        for kind, target in ((8, "work"), (22, "work"), (26, "work"), (9, ".debug_x"), (13, "own_global"),
                             (5, "value"), (16, "value"), (2, "work"), (19, "work")):
            for addend in (0, 8) if kind in ADDS else (0,):
                c.add(Use(kind, target, addend))
        for kind, target in ((8, "unused"), (22, "unused"), (5, "unused_data"), (16, "unused_data"), (2, "unused")):
            for addend in (0, 8) if kind in ADDS else (0,):
                c.add(Use(kind, target, addend, found="dropped"))
        if threads:
            c.add(Use(5, "mine", 8), Use(16, "mine", 8))
    variables = {"value": (".data.value", 0, filled(b"value of 16 byte")), "table": (".data.table", 0, data),
                 "unused_data": (".data.unused", 0, filled(b"unused"))}
    if not shared:
        variables["spare"] = (".tdata.spare", 2, filled(b"spare variable.."))
        variables["mine"] = (".tdata.mine", 2, filled(MARK))
    result = Object(
        wide, [(b"", b""), (b"\x7f", b""), (b"", b""), (b"\x7e", b"\x7c")],
        {"unused": (0, filled(END)), "work": (0, filled(b"\x01"*5 + END)), "fields": (0, code)}, variables,
        globals={"own_global": 12345}, tags={"own_tag": 1}, tables={"own_table": 70},
        customs=customs, missing={"no_function": FUNC, "no_data": DATA} if not shared else {}, features=features)
    result.write(path)
    return result


def written(body, contents):
    """The uses of a function and their fields in its finished body.
    Compressed fields are shorter and move what follows."""
    at, end = 1, 0
    for use in contents.uses:
        same = contents.data[end:use.offset]
        require(body[at:at+len(same)] == same, ("changed instruction", use))
        at += len(same)
        size = 1
        while body[at+size-1] & 128:
            size += 1
        yield use, body[at:at+size]
        at, end = at+size, use.offset+use.width()
    require(body[at:] == contents.data[end:], "changed instructions at the end")


def rows(obj, path, wide, mode):
    """Every field of the object as it stands in the linked module."""
    m = Module(path)
    shared = mode == "shared"
    flags = ",".join(["-"] + ["wide"]*wide + ["shared"]*(mode == "threads") + ["movable"]*shared)
    work = m.exports["work"][1]
    slot = m.slots[work]
    kinds = {name: FUNC for name in obj.functions} | {name: DATA for name in obj.data} | obj.missing
    kinds |= {name: k for k, group in ((GLOBAL, obj.globals), (TAG, obj.tags), (TABLE, obj.tables),
                                       (SECTION, obj.customs)) for name in group}
    kinds["__indirect_function_table"] = TABLE
    # Executables start the table at 1, which --table-base can change.
    table_base = min(m.slots.values()) if not shared else 0
    [own_table] = [i for i, (low, _) in enumerate(m.tables) if low == 70]
    [main_table] = [i for i, (low, _) in enumerate(m.tables) if low not in (30, 70)]
    own_tag = [i for i, t in enumerate(m.tags) if m.types[t] == (b"\x7f", b"")]
    [own_global] = [i for i, v in enumerate(m.globals) if v == 12345]
    # The start of the thread-local block, and the variable's address. The
    # position of a passive segment is not needed, as only offsets are used.
    thread = [(0, s.index(MARK)) for s in m.passive if MARK in s]
    thread += [(a, a+s.index(MARK)) for a, s in m.active if MARK in s]

    def row(use, found, place, where):
        target, kind = use.target, None if use.kind == 6 else kinds[use.target]
        v = dict(index=0, slot=0, address=0, position=0, table=table_base, memory=0, thread=0, place=place)
        # -s drops debug sections, which other custom sections can refer to.
        state = "dropped" if kind == SECTION and target not in m.customs else use.found
        if use.kind == 6:
            v["index"] = m.types.index((b"", b""))
        elif use.kind in (0, 26):
            v["index"] = work
        elif use.kind in (7, 13) and target != "own_global":
            # Any global that holds the address will do.
            wanted = slot if target == "work" else m.value(target)
            v["index"] = Reader(found).u()
            require(m.globals[v["index"]] == wanted, (path, where, use, "address in a global"))
        elif use.kind in (7, 13):
            v["index"] = own_global
        elif use.kind == 10:
            [v["index"]] = own_tag
        elif use.kind == 20:
            v["index"] = own_table if target == "own_table" else main_table
        elif state != "defined":
            pass
        elif target in ("mine", "spare"):
            [(v["thread"], v["address"])] = thread
            if target == "spare":
                v["address"] = v["thread"]
        elif kind == DATA:
            v["address"] = m.value(target)
        elif use.kind in (8, 22):
            v["position"] = m.body(target)[0]
        elif kind == SECTION:
            v["position"] = len(FIRST)
        else:
            v["slot"] = slot
        section_ = where if where in CUSTOMS else "-"
        name = "type" if kind is None else KINDS[kind]
        local = flags + ",thread"*(target in ("mine", "spare"))
        words = [use.kind, name, use.addend, state, section_, local, *v.values(),
                 ",".join(map(str, found))]
        return (path, where, use), " ".join(map(str, words))

    result = []
    _, body = m.body("fields")
    for use, found in written(body, obj.functions["fields"][1]):
        result.append(row(use, found, 0, "code"))
    if m.active and not shared:
        base = m.value("table")
        for use in obj.data["table"][2].uses:
            at = base+use.offset
            result.append(row(use, m.bytes_at(at, use.width()), at, "data"))
    for name, contents in obj.customs.items():
        if name not in m.customs:
            continue  # stripped
        part = m.customs[name][len(FIRST):]
        for use in contents.uses:
            result.append(row(use, part[use.offset:use.offset+use.width()], 0, name))
    return result


def small(path, wide, threads, use, place):
    """An object with one field, in code, data or debug information."""
    code, data, debug = Contents(), Contents(), Contents()
    if place == "code":
        signed = b"\x42" if use.kind in (15, 17, 18, 24, 25) else b"\x41"
        code.add(*((b"\x42\0" if wide else b"\x41\0", b"\x28\x02") if use.kind in (3, 14) else (signed,)),
                 use, b"\x1a")
    else:
        (data if place == "data" else debug).add(use)
    code.add(END)
    data.add(b"filler.")
    obj = Object(wide, [(b"", b"")], {"work": (0, filled(END)), "fields": (0, code)},
                 {"value": (".data.value", 0, filled(b"value")), "table": (".data.table", 0, data)},
                 customs={".debug_x": debug}, missing={"no_function": FUNC, "no_data": DATA},
                 features=THREADS if threads else ())
    obj.write(path)


# What the formulas refuse: the field, where it is, how it is linked, the
# reason, and whether LLD refuses it too. Where it does not, it drops the high
# bits of a number that the field cannot hold. An engine would then read or
# trap at another address.
REFUSED = [
    (Use(28, "work"), "data", "wasm32-plain", "unsupported", True),
    (Use(5, "work"), "data", "wasm32-plain", "cannot name", True),
    (Use(21, "no_data", found="absent"), "code", "wasm32-threads", "needs a definition", True),
    (Use(21, "value"), "code", "wasm32-threads", "needs a thread-local", True),
    (Use(11, "no_data", found="absent"), "code", "wasm32-shared", "needs a definition", True),
    (Use(12, "no_function", found="absent"), "code", "wasm32-shared", "needs a definition", True),
    (Use(3, "value", -100000), "code", "wasm32-plain", "out of range", False),
    (Use(14, "value", -100000), "code", "wasm64-plain", "out of range", False),
    (Use(5, "value", -100000), "data", "wasm64-plain", "out of range", False),
]


def options(stem):
    width, mode = stem.split("-")
    return (["-mwasm64"] if width == "wasm64" else []) + ["--no-entry", *(
        f"--export-if-defined={n}" for n in ("first", "work", "fields", "value", "table"))] + {
        "plain": [], "compressed": ["-s", "--compress-relocations"],
        "threads": ["--shared-memory", "--max-memory=1048576"],
        "shared": ["-shared", "--experimental-pic"]}[mode]


def link(linker, stem, inputs, path):
    return subprocess.run([*linker, *options(stem), *inputs, "-o", path],
                          text=True, capture_output=True, timeout=60)


def refused(linkers, command, out):
    lines = []
    for i, (use, place, stem, _, lld) in enumerate(REFUSED):
        source = out / f"refused-{i}.o"
        small(source, "64" in stem, "threads" in stem, use, place)
        for label, linker in linkers.items():
            done = link(linker, stem, [source], out / "refused.wasm")
            # A signal is a crash, not an answer.
            want = label != "lld" or lld
            require(done.returncode >= 0 and (done.returncode > 0) == want, (label, use, stem, done.stderr))
            require(not want or "reloc" in done.stderr, (label, use, "another error", done.stderr))
        flags = ",".join(["-"] + ["wide"]*("64" in stem) + ["shared"]*("threads" in stem) +
                         ["movable"]*("shared" in stem))
        kind = "data" if use.target in ("value", "no_data") else "func"
        lines.append(f"{use.kind} {kind} {use.addend} {use.found} - {flags} 0 1 65536 0 1 0 0 65552 0")
    for (use, *_, reason, _), answer in zip(REFUSED, replay(command, lines)):
        require(answer.startswith("rejected") and reason in answer, (use, answer))


def null_functions(linkers, command, out):
    """Code adds __table_base to a relative index, so a missing function's
    must be minus that. LLD stores 0, which names the first function in the table."""
    for wide, kind in ((False, 12), (True, 24)):
        use = Use(kind, "no_function", found="absent")
        stem = f"wasm{64 if wide else 32}-plain"
        source = out / "null.o"
        small(source, wide, False, use, "code")
        obj_code = Contents()
        obj_code.add(b"\x42" if wide else b"\x41", use, b"\x1a", END)
        for label, linker in linkers.items():
            path = out / f"null-{label}.wasm"
            done = link(linker, stem, [source], path)
            require(done.returncode == 0, (label, done.stderr))
            [(_, found)] = written(Module(path).body("fields")[1], obj_code)
            [answer] = replay(command, [f"{kind} func 0 absent - {'wide' if wide else '-'} 0 0 0 0 1 0 0 0 " +
                                        ",".join(map(str, found))])
            require(answer == "same" if label == "bald" else not any(b & 127 for b in found), (label, answer))


def damaged(command, lines):
    """Change one bit of the number in each field."""
    changed = []
    for i, line in enumerate(lines):
        *words, found = line.split()
        found = found.split(",")
        at = i % len(found)
        found[at] = str(int(found[at]) ^ 1 << i % 7)
        changed.append(" ".join([*words, ",".join(found)]))
    for line, answer in zip(changed, replay(command, changed)):
        require(answer.startswith("different"), ("damage passed", line, answer))


def replay(command, lines):
    done = subprocess.run([command], input="\n".join(lines) + "\n", text=True, capture_output=True, timeout=60)
    require(done.returncode == 0, done.stderr)
    answers = done.stdout.splitlines()
    require(len(answers) == len(lines), "one answer for each line")
    return answers


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--keep", help="write files here")
    args = parser.parse_args()
    # scripts/check-lean-formats.py describes these directories.
    command = Path(os.environ["LEAN_PATH"], "WasmLinkRelocReplay")
    linkers = {"lld": [Path(os.environ["LLD_DIR"], "wasm-ld")], "bald": [Path(os.environ["BALD_DIR"], "wasm-ld")]}
    covered, everything = set(), []
    with tempfile.TemporaryDirectory() as temporary:
        out = Path(args.keep or temporary)
        for wide in (False, True):
            for mode in ("plain", "compressed", "threads", "shared"):
                features = THREADS if mode != "shared" else ()
                stem = f"{'wasm64' if wide else 'wasm32'}-{mode}"
                first, second = out / f"{stem}-first.o", out / f"{stem}-second.o"
                padding(first, wide, mode == "shared", features)
                obj = fields(second, wide, mode == "threads", mode == "shared", features)
                for label, linker in linkers.items():
                    path = out / f"{stem}-{label}.wasm"
                    done = link(linker, stem, [first, second], path)
                    require(done.returncode == 0, (stem, label, done.stderr))
                    found = rows(obj, path, wide, mode)
                    covered |= {(label, use.kind) for (_, _, use), _ in found}
                    everything += found
        lines = [line for _, line in everything]
        answers = replay(command, lines)
        wrong = [f"{where} {' '.join(line.split()[5:14])}: {a}" for (where, line), a in zip(everything, answers)
                 if a != "same" and not (a == "equal" and "compressed" in str(where[0]))]
        require(not wrong, f"{len(wrong)} of {len(answers)} differ\n" + "\n".join(wrong[:40]))
        require("equal" in answers, "no field was compressed")
        damaged(command, lines)
        refused(linkers, command, out)
        null_functions(linkers, command, out)
    missing = [(label, k) for label in linkers for k in range(28) if (label, k) not in covered]
    require(not missing, ("untested", missing))
    print(f"PASS: {len(everything)} fields of 28 WebAssembly relocation types")


if __name__ == "__main__":
    main()
