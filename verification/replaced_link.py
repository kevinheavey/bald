"""Edit programs so that Bald moves or adds sections, and check each re-placed file byte by byte.

ReplacedLink.lean says what such a patch leaves. A link from scratch would choose other places, so its file can't
be compared as it is. This finds where the patched file has each section of the current objects, from the symbol
table and from what relocations store, and checks there what the statement says:

- `Free`: each section has room of its own, with its alignment, in a segment with the right permissions.
- `Follows`: every relocation, unwind record, pointer and row of a table names the places where things are now.
- `Did`: a section has the bytes of its input. Nothing changed outside of what went, what came and the tables.

The names and the relocations by name are compared with a link from scratch. The programs also run.
A static PIE with --no-relax also gets a separate, executable replay with relaxation.
"""
import argparse
import bisect
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor
from copy import copy
import os
from pathlib import Path
import random
import re
import shutil
import signal
import subprocess
import tempfile
import traceback

from patched_link import Object, Session, half, word

ALLOC, WRITE, EXEC, MERGE, STRINGS, TLS = 2, 1, 4, 0x10, 0x20, 0x400
THREAD = {19, 20, 21, 22, 23, 34, 35, 36, 44}


class Wrong(AssertionError):
    pass


def need(good, *message):
    if not good:
        raise Wrong(" ".join(f"{m:#x}" if isinstance(m, int) else str(m) for m in message))


def text(data, at):
    return bytes(data[at:data.index(b"\0", at)])


def signed(data, at, size):
    return int.from_bytes(data[at:at+size], "little", signed=True)


class Row:
    """A row of a symbol table."""

    def __init__(self, data, at, strings):
        self.name = text(strings, half(data, at))
        self.info, self.other = data[at+4], data[at+5]
        self.section = int.from_bytes(data[at+6:at+8], "little")
        self.value, self.size = word(data, at+8), word(data, at+16)
        self.bind, self.kind = self.info >> 4, self.info & 15


class Image:
    """A linked file as a loader and a debugger read it."""

    def __init__(self, data):
        self.data = data
        self.phoff, self.shoff = word(data, 32), word(data, 40)
        phnum, self.shnum = int.from_bytes(data[56:58], "little"), int.from_bytes(data[60:62], "little")
        self.phnum = phnum
        self.segments = []
        for i in range(phnum):
            p = self.phoff+56*i
            self.segments.append((half(data, p), half(data, p+4), *(word(data, p+8*k) for k in (1, 2, 4, 5, 6))))
        self.loads = [s for s in self.segments if s[0] == 1]
        heads = [self.shoff+64*i for i in range(self.shnum)]
        strings = word(data, heads[int.from_bytes(data[62:64], "little")]+24)
        self.sections = [(text(data, strings+half(data, h)).decode(), half(data, h+4), *(word(data, h+k) for k in (8, 16, 24, 32)),
                          half(data, h+40), half(data, h+44), word(data, h+48)) for h in heads]
        self.symbols = self.rows(".symtab")
        self.dynsym = self.rows(".dynsym")
        self.at = defaultdict(list)
        for s in self.symbols:
            if s.section and s.kind not in (3, 4):
                self.at[s.name].append(s)
        self.dynamic = {}
        self.relas = []
        for name, kind, flags, _, offset, size, *_ in self.sections:
            if kind == 4 and flags & ALLOC:
                for r in range(offset, offset+size, 24):
                    row = (word(data, r), half(data, r+8), half(data, r+12), signed(data, r+16, 8))
                    self.relas.append(row)
                    need(row[0] not in self.dynamic, "two dynamic relocations of", row[0])
                    self.dynamic[row[0]] = row
        self.leading = []
        for row in self.relas:
            if row[1] != 8:
                break
            self.leading.append(row)
        for a in self.packed():
            need(a not in self.dynamic, "two dynamic relocations of", a)
            self.dynamic[a] = (a, 8, 0, self.word(a))

    def section(self, name):
        return next((s for s in self.sections if s[0] == name), None)

    def rows(self, name):
        s = self.section(name)
        if s is None:
            return []
        strings = self.sections[s[6]]
        names = self.data[strings[4]:strings[4]+strings[5]]
        return [Row(self.data, r, names) for r in range(s[4], s[4]+s[5], 24)]

    def packed(self):
        s = self.section(".relr.dyn")
        base = 0
        for r in range(s[4], s[4]+s[5], 8) if s else ():
            entry = word(self.data, r)
            if entry & 1 == 0:
                yield entry
                base = entry+8
            else:
                yield from (base+8*i for i in range(63) if entry >> i+1 & 1)
                base += 63*8

    def offset(self, address, size=1):
        for _, _, offset, start, filesz, _, _ in self.loads:
            if start <= address and address+size <= start+filesz:
                return address-start+offset
        raise Wrong(f"{address:#x} is not in the file")

    def bytes(self, address, size):
        at = self.offset(address, size)
        return self.data[at:at+size]

    def word(self, address):
        return word(self.bytes(address, 8), 0)

    def pointer(self, address):
        """What a loader leaves at an address: an address, or a name for it to find with an addend."""
        row = self.dynamic.get(address)
        if row is None:
            return self.word(address)
        _, kind, symbol, addend = row
        if kind == 8:
            return addend % 2**64
        if kind == 37:
            return b"resolver", addend
        need(kind in (1, 6, 7), "unexpected dynamic relocation", kind, "at", address)
        return self.dynsym[symbol].name, addend if kind == 1 else 0

    def tags(self):
        s = self.section(".dynamic")
        for r in range(s[4], s[4]+s[5], 16) if s else ():
            if word(self.data, r) == 0:
                break
            yield word(self.data, r), word(self.data, r+8)

    def named(self, index):
        """The name of a dynamic symbol. A static program has a relocation without one."""
        return self.dynsym[index].name if index else b""

    def string(self, at):
        return text(self.data, self.section(".dynstr")[4]+at)

    def jump_to(self, slot, edited):
        """Whether a slot holds the address of something edited."""
        try:
            return edited(self.word(slot))
        except Wrong:
            return False

    def jump(self, address):
        """Where a jump at an address goes, through a slot or not."""
        try:
            code = self.bytes(address, 11)
        except Wrong:
            return None
        if code[:4] == b"\xf3\x0f\x1e\xfa":
            code, address = code[4:], address+4
        if code[:1] == b"\xf2":
            code, address = code[1:], address+1
        if code[:1] == b"\xe9":
            return address+5+signed(code, 1, 4)
        if code[:2] == b"\xff\x25":
            return self.pointer(address+6+signed(code, 2, 4))
        return None


class Part:
    """A section of a current object, at its place once that is known."""

    def __init__(self, file, o, i):
        self.file, self.o, self.i = file, o, i
        h = o.headers[i]
        self.name, self.kind, self.flags = o.names[i], half(h, 4), word(h, 8)
        self.size, self.align = word(h, 32) if self.kind == 8 else len(o.bodies[i]), max(1, word(h, 48))
        self.place = None

    def entry(self, at):
        """The size of the constant at an offset."""
        body = self.o.bodies[self.i]
        return len(text(body, at))+1 if self.flags & STRINGS else half(self.o.headers[self.i], 56)

    def __str__(self):
        return f"{self.file}({self.name})"


class Check:
    def __init__(self, old, new, objects, cold, options):
        self.old, self.new, self.cold, self.folded = Image(old), Image(new), Image(cold), "--icf=all" in options
        self.collects = "--gc-sections" in options
        self.nameless = "--discard-all" in options and not {"--gc-sections", "--icf=all"} & {*options}
        self.parts, self.symbols, self.slots = [], {}, set()
        # Copied data has an address here, and so has a function whose address a program without PIC takes.
        self.imported = {s.name for s in self.new.dynsym if s.section == 0 and s.value == 0}
        self.thread = next((s[3] for s in self.new.segments if s[0] == 7), 0)
        self.defined = {}
        for file, raw in objects.items():
            o = Object(raw)
            parts = {i: Part(file, o, i) for i in range(1, len(o.headers)) if word(o.headers[i], 8) & ALLOC}
            table = next(j for j in range(len(o.headers)) if o.kind(j) == 2)
            strings = o.bodies[half(o.headers[table], 40)]
            rows = [Row(o.bodies[table], 24*k, strings) for k in range(len(o.bodies[table])//24)]
            self.parts += parts.values()
            for r in rows:
                part = parts.get(r.section)
                if part and r.bind and r.kind != 6:
                    self.defined.setdefault(r.name, (part, r))
            self.symbols[file] = rows, parts

    def run(self, was):
        self.shape()
        self.places()
        self.contents()
        self.before, self.old_slots = was.found, was.slots
        moved = self.short_moves(was) if self.nameless else {}
        self.rooms(moved.values())
        self.frames()
        self.names()
        self.kept()
        self.changes(moved)

    def shape(self):
        """The headers agree with each other."""
        new = self.new
        for a, b in zip(new.loads, new.loads[1:]):
            need(a[3]+a[5] <= b[3], "segments overlap or are not in order at", b[3])
        for s in new.loads:
            need(s[2]+s[4] <= len(new.data) and s[4] <= s[5] and (s[3]-s[2]) % s[6] == 0, "bad segment at", s[3])
        spans = sorted((a, a+n, name) for name, kind, flags, a, _, n, *_ in new.sections if flags & ALLOC and n and not (kind == 8 and flags & TLS))
        for a, b in zip(spans, spans[1:]):
            need(a[1] <= b[0], a[2], "overlaps", b[2])
        for name, kind, flags, address, offset, size, *_ in new.sections:
            if flags & ALLOC and size and kind != 8:
                need(new.offset(address, size) == offset, name, "is elsewhere in the file")
        files = sorted((o, o+n, name) for name, kind, _, _, o, n, *_ in new.sections if n and kind not in (0, 8))
        for a, b in zip(files, files[1:]):
            need(a[1] <= b[0], a[2], "overlaps", b[2], "in the file")

    def put(self, part, base, why):
        if part.place is None:
            part.place = base
        need(part.place == base, part, "is at", part.place, "and at", base, "by", why)

    def places(self):
        for file, (rows, parts) in self.symbols.items():
            for r in rows:
                part = parts.get(r.section)
                # The name of an indirect function can be at its stub.
                if part is None or r.kind in (3, 4, 10) or not r.name or r.name.startswith(b".L"):
                    continue
                if r.bind and r.kind != 6 and self.defined[r.name][0] is not part:
                    continue
                there = self.new.at.get(r.name, [])
                if len(there) == 1:
                    self.put(part, there[0].value-r.value+(self.thread if r.kind == 6 else 0), r.name.decode())

    def reached(self, symbol, file, seen, offset, why):
        """`seen` is what the file has for `symbol`: an address, or a name for the loader."""
        rows, parts = self.symbols[file]
        r = rows[symbol]
        part, home = parts.get(r.section), r
        if r.bind and r.name in self.defined:
            part, home = self.defined[r.name]
        if isinstance(seen, tuple):
            if seen[0] == b"resolver":
                need(home.kind == 10, why, "reads the slot of another function")
                seen = seen[1]
            else:
                need(seen[0].split(b"@")[0] == r.name, why, "names", seen[0].decode(), "for", r.name.decode())
                return
        if part is None:
            if r.section == 0:
                self.outside(r, seen, why)
            return
        if part.flags & MERGE and part.place is None:
            body = part.o.bodies[part.i]
            # A patch does not merge. It lays such a section out whole.
            whole = seen-home.value
            if part.size and whole % part.align == 0 and self.holds(whole, body):
                part.place = whole
                return
            at = home.value+offset
            if not 0 <= at < len(body):
                return
            want = body[at:at+part.entry(at)]
            need(self.new.bytes(seen+offset, len(want)) == want, why, "reads another constant at", seen+offset)
            return
        base = seen-home.value
        if home.kind == 10:
            return self.stub(home, part, seen, why)
        if part.place is not None and base != part.place:
            if part.flags & MERGE and self.holds(seen+offset, part.o.bodies[part.i][home.value+offset:][:part.entry(home.value+offset)]):
                return
            to = self.new.jump(seen)
            if isinstance(to, tuple):
                need(to[0].split(b"@")[0] == r.name, why, "jumps to", to[0].decode(), "for", r.name.decode())
                return
            need(to == part.place+home.value, why, "finds", r.name.decode() or part, "at", seen, "but it is at", part.place+home.value)
            return
        self.put(part, base, why)

    def holds(self, address, body):
        try:
            return self.new.bytes(address, len(body)) == body
        except Wrong:
            return False

    def stub(self, home, part, seen, why):
        """An indirect function is reached through a stub, or its resolver is named."""
        if part.place is None or seen == part.place+home.value:
            return
        to = self.new.jump(seen)
        need(isinstance(to, tuple) and (to[0] == b"resolver" and to[1] == part.place+home.value or to[0] == home.name), why, "misses the stub of",
             home.name.decode())

    def outside(self, r, seen, why):
        # Relaxation leaves another instruction where the call was.
        if r.name == b"__tls_get_addr":
            return
        there = self.new.at.get(r.name, [])
        if any(s.value == seen for s in there) or r.bind == 2 and seen == 0 and not there:
            return
        to = self.new.jump(seen)
        if isinstance(to, tuple):
            name = to[0].split(b"@")[0]
            need(name == b"resolver" or name == r.name, why, "jumps to", name.decode(), "for", r.name.decode())
        elif r.name in self.imported:
            need(False, why, "does not go through the slot of", r.name.decode())
        elif not there:
            # Not defined at all: zero, or a name that the link makes and keeps to itself.
            need(seen == 0 or r.name.startswith((b"__", b"_")) or to is not None, why, "finds", r.name.decode(), "at", seen)
        else:
            need(any(s.kind == 10 or to == s.value for s in there), why, "finds", r.name.decode(), "at", seen, "but it is at", there[0].value)

    def exceptions(self):
        """Only an unwind record names a function's table of exceptions."""
        records = {r[0]: r for r in self.records(self.new) if r[1] > r[0]}
        for file, (rows, parts) in self.symbols.items():
            for e in parts.values():
                if e.name != ".eh_frame" or e.o.table(e.i) is None:
                    continue
                body, relocations = e.o.bodies[e.i], e.o.bodies[e.o.table(e.i)]
                function = None
                for k in range(len(relocations)//24):
                    at, r, addend = word(relocations, 24*k), rows[half(relocations, 24*k+12)], signed(relocations, 24*k+16, 8)
                    part = parts.get(r.section)
                    if self.start(body, at) is not None:
                        function = records.get(part.place+r.value+addend) if part and part.place is not None else None
                    elif function and part and part.name.startswith(".gcc_except_table"):
                        seen = half(function[3], 17) if half(relocations, 24*k+8) == 10 else function[2]+17+signed(function[3], 17, 4)
                        self.put(part, seen-r.value-addend, "an unwind record")
                        function = None

    def contents(self):
        """Each section has its input's bytes and every relocation leads to the right place."""
        self.exceptions()
        done, more = set(), True
        while more:
            more = False
            for p in self.parts:
                if id(p) in done or p.place is None or p.name == ".eh_frame":
                    continue
                done.add(id(p))
                more = True
                self.content(p)
            if not more and self.nameless:
                more = self.search()
        self.found = [p for p in self.parts if p.place is not None]

    def search(self):
        """Without names of locals nothing may lead to a function. Find the only place that has its code."""
        found = False
        for p in self.parts:
            if p.place is not None or not p.flags & EXEC or p.size < 16:
                continue
            table, fields = p.o.table(p.i), [-8, p.size+3]
            if table:
                fields += [word(p.o.bodies[table], 24*k) for k in range(len(p.o.bodies[table])//24)]
            fields.sort()
            size, at = max((b-3-(a+8), a+8) for a, b in zip(fields, fields[1:]))
            some, code = p.o.bodies[p.i][at:at+size], [s for s in self.new.loads if s[1] & 1]
            if size < 12:
                continue
            places = [s[3]+m.start()-at for s in code for m in re.finditer(re.escape(some), self.new.data[s[2]:s[2]+s[4]])]
            if len(places) == 1 and places[0] % p.align == 0:
                p.place, found = places[0], True
        self.exceptions()
        return found

    def short_locals(self):
        """Whole local functions too short for search, with only an unwind reference."""
        candidates = defaultdict(list)
        for file, (rows, parts) in self.symbols.items():
            refs = defaultdict(list)
            for source in parts.values():
                table = source.o.table(source.i)
                if table is None:
                    continue
                relas = source.o.bodies[table]
                for k in range(0, len(relas), 24):
                    r = rows[half(relas, k+12)]
                    refs[r.section].append((source, word(relas, k), half(relas, k+8), r.value+signed(relas, k+16, 8)))
            for r in rows:
                p = parts.get(r.section)
                if not (p and p.place is None and p.kind == 1 and p.flags == (ALLOC | EXEC) and 0 < p.size < 16
                        and p.o.table(p.i) is None and r.bind == 0 and r.kind == 2 and r.name and not r.value
                        and r.size == p.size and len(refs[p.i]) == 1):
                    continue
                frame, at, kind, offset = refs[p.i][0]
                body = frame.o.bodies[frame.i]
                if (frame.name == ".eh_frame" and kind == 2 and offset == 0
                        and self.start(body, at) is not None and half(body, at+4) == p.size):
                    candidates[file, p.name, r.name, bytes(p.o.bodies[p.i])].append(p)
        return {key: ps[0] for key, ps in candidates.items() if len(ps) == 1}

    def short_moves(self, was):
        """Pair unchanged inputs across edits, even when section indices shift.
        A short byte string alone is not an identity. Require an exact live
        unwind range in both images, then check ownership and unwind instructions.
        """
        previous, current = was.short_locals(), self.short_locals()
        pairs = {p: current[key] for key, p in previous.items() if key in current}
        if not pairs:
            return pairs

        def locate(check, parts):
            live = [(a, b) for a, b, *_ in check.records(check.new) if a < b]
            for p in parts:
                code = p.o.bodies[p.i]
                starts = [a for a, b in live if b-a == p.size and check.holds(a, code)]
                need(len(starts) == 1, p, "has no unique body with its unwind record")
                p.place = starts[0]
            return live

        locate(was, pairs)
        was.rooms(pairs)
        was.frames()
        live = locate(self, pairs.values())
        for old, new in pairs.items():
            if old.place != new.place:
                need(self.new.bytes(old.place, old.size) == b"\xcc"*old.size, old, "left other bytes at", old.place)
                need(not any(a < old.place+old.size and old.place < b for a, b in live),
                     old, "still has live unwind coverage at", old.place)
        return pairs

    def content(self, p):
        if p.kind == 8 or not p.size:
            return
        body, out, new = p.o.bodies[p.i], self.new.bytes(p.place, p.size), self.new
        table, windows = p.o.table(p.i), [False]*p.size
        for k in range(len(p.o.bodies[table])//24 if table else 0):
            rows = p.o.bodies[table]
            at, kind, symbol, addend = word(rows, 24*k), half(rows, 24*k+8), half(rows, 24*k+12), signed(rows, 24*k+16, 8)
            why, here = f"{p}+{at:#x}", p.place+at
            low, high = at, at+(8 if kind in (1, 24, 25) else 0 if kind == 0 else 4)
            if kind in THREAD:
                low, high = at-4, at+12
            elif kind in (2, 4):
                self.reached(symbol, p.file, signed(out, at, 4)+here-addend, addend+4, why)
            elif kind in (10, 11):
                self.reached(symbol, p.file, signed(out, at, 4)-addend if kind == 11 else half(out, at)-addend, addend, why)
            elif kind == 24:
                self.reached(symbol, p.file, signed(out, at, 8)+here-addend, addend, why)
            elif kind == 1:
                seen = new.pointer(here)
                if isinstance(seen, tuple):
                    if seen[0] != b"resolver":
                        need(seen[1] == addend, why, "has another addend")
                    seen = seen if seen[0] == b"resolver" else (seen[0], 0)
                    self.reached(symbol, p.file, seen, addend, why)
                else:
                    self.reached(symbol, p.file, (seen-addend) % 2**64, addend, why)
            elif kind in (9, 41, 42):
                low = at-3
                same = out[max(0, at-2):at] == body[max(0, at-2):at]
                field = signed(out, at, 4)
                if kind == 9 or same:
                    self.slots.add(field+here-addend)
                    self.reached(symbol, p.file, new.pointer(field+here-addend), 0, why)
                elif out[at-2] == 0x8d:
                    self.reached(symbol, p.file, field+here+4, 0, why)
                elif out[at-2:at] == b"\x67\xe8":
                    self.reached(symbol, p.file, field+here+4, 0, why)
                elif out[at-2] == 0xe9:
                    self.reached(symbol, p.file, signed(out, at-1, 4)+here+3, 0, why)
                else:
                    self.reached(symbol, p.file, field, 0, why)
            for b in range(max(0, low), min(p.size, high)):
                windows[b] = True
        for b in range(p.size):
            if out[b] != body[b] and not windows[b]:
                need(self.pads(p, out, body, b), p, "has another byte at", b)

    @staticmethod
    def pads(p, out, body, b):
        """`-z rewrite-endbr` turns a landing pad into no-ops."""
        at = next((k for k in range(max(0, b-3), b+1) if body[k:k+4] == b"\xf3\x0f\x1e\xfa"), None)
        return p.flags & EXEC and at is not None

    def rooms(self, extra=()):
        """`Free`: no byte has two owners, and each place suits its section."""
        owners = []
        for p in [*self.found, *extra]:
            if p.flags & TLS and p.kind == 8 or p.name == ".eh_frame" or not p.size:
                continue
            need(p.place % p.align == 0, p, "is at", p.place, "with alignment", p.align)
            holds = [s for s in self.new.loads if s[3] <= p.place and p.place+p.size <= s[3]+s[5]]
            need(len(holds) == 1, p, "is in", len(holds), "segments")
            flags = holds[0][1]
            need(flags & 4 and (flags & 2 or not p.flags & WRITE) and (flags & 1 or not p.flags & EXEC), p, "has the wrong permissions")
            need(not flags & 1 or p.flags & EXEC or p.place < self.last_code(), p, "can be run")
            owners.append((p.place, p.place+p.size, str(p), p))
        mine = {s.name for _, _, _, p in owners for s in self.symbols[p.file][0] if s.section == p.i}
        for s in self.new.symbols:
            if s.section and s.section < 0xff00 and s.size and s.kind in (1, 2, 10) and s.name not in mine and not s.name.startswith(b"_ZThn0_"):
                owners.append((s.value, s.value+s.size, s.name.decode(), None))
        # The link left room at the end of .got, and slots are added to it.
        owners += [(a, a+8, "a slot", None) for a in self.slots]
        for name in (".got.plt", ".plt", ".plt.got", ".plt.sec", ".iplt", ".dynamic", ".rela.dyn", ".relr.dyn", ".dynsym", ".dynstr",
                     ".gnu.hash", ".gnu.version", ".gnu.version_r", ".eh_frame", ".eh_frame_hdr", ".note.gnu.build-id", ".interp"):
            s = self.new.section(name)
            if s and s[5]:
                owners.append((s[3], s[3]+s[5], name, None))
        owners.sort(key=lambda o: o[:3])
        end, last = 0, None
        for o in owners:
            if o[0] < end and (o[3] or last[3]):
                same = self.folded and o[0] == last[0]
                need(same, o[2], "at", o[0], "overlaps", last[2], "up to", end)
            if o[1] > end:
                end, last = o[1], o

    def last_code(self):
        return max(s[3]+s[5] for s in self.new.loads if s[1] & 1)

    def records(self, image):
        """The unwind records: start, end, the place of the record and its bytes from the length on."""
        s = image.section(".eh_frame")
        if s is None:
            return
        at, stop = s[3], s[3]+s[5]
        while at < stop:
            size = half(image.bytes(at, 4), 0)
            if size == 0:
                break
            body = image.bytes(at, size+4)
            back = half(body, 4)
            if back:
                cie = image.bytes(at+4-back, half(image.bytes(at+4-back, 4), 0)+4)
                need(half(cie, 4) == 0, "the unwind record at", at, "has no CIE")
                start = at+8+signed(body, 8, 4)
                yield start, start+half(body, 12), at, body, cie
            at += size+4

    def frames(self):
        """Every row of the search table is a record, the other way round too, and no two cover one address."""
        records = [r for r in self.records(self.new) if r[1] > r[0]]
        table = self.new.section(".eh_frame_hdr")
        if table:
            base = table[3]
            data = self.new.bytes(base, table[5])
            need(data[:4] == b"\x01\x1b\x03\x3b", "unknown search table")
            need(base+4+signed(data, 4, 4) == self.new.section(".eh_frame")[3], "the search table names another .eh_frame")
            rows = [(base+signed(data, 12+8*i, 4), base+signed(data, 16+8*i, 4)) for i in range(half(data, 8))]
            need(rows == sorted((r[0], r[2]) for r in records), "the search table does not have the records' rows")
            header = next(s for s in self.new.segments if s[0] == 0x6474e550)
            need(header[2:5] == (table[4], table[3], table[5]), "PT_GNU_EH_FRAME names another table")
        by_start = {r[0]: r for r in records}
        # ld.lld links records that overlap in the input.
        fresh = sorted(r[:2] for r in self.records(self.cold) if r[1] > r[0])
        loose = any(a[1] > b[0] for a, b in zip(fresh, fresh[1:]))
        for a, b in zip(sorted(records), sorted(records)[1:]):
            need(a[1] <= b[0] or self.folded or loose, "unwind records of", a[0], "and", b[0], "overlap")
        for file, (rows, parts) in self.symbols.items():
            for e in parts.values():
                if e.name != ".eh_frame" or e.o.table(e.i) is None:
                    continue
                body, relocations = e.o.bodies[e.i], e.o.bodies[e.o.table(e.i)]
                for k in range(len(relocations)//24):
                    at, r, addend = word(relocations, 24*k), rows[half(relocations, 24*k+12)], signed(relocations, 24*k+16, 8)
                    part = parts.get(r.section)
                    start = self.start(body, at)
                    if part is None or part.place is None or not part.flags & EXEC or start is None or not half(body, at+4):
                        continue
                    now = by_start.get(part.place+r.value+addend)
                    need(now, part, "has no unwind record")
                    old = body[start:start+half(body, start)+4]
                    need(now[1]-now[0] == half(body, at+4), part, "has an unwind record of another length")
                    need(len(now[3]) >= len(old) and now[3][16] == old[16], part, "has another unwind record")
                    skip = 17+old[16]
                    need(bytes(now[3][skip:]).rstrip(b"\0") == bytes(old[skip:]).rstrip(b"\0"), part, "has other unwind instructions")

    @staticmethod
    def start(body, field):
        """The record whose first pointer is at `field`."""
        at = 0
        while at+8 <= len(body) and half(body, at):
            if at+8 == field:
                return at if half(body, at+4) else None
            at += half(body, at)+4
        return None

    def names(self):
        """The symbol tables have the rows of a link from scratch, but for places and the names of jumps."""
        def rows(image, table):
            out = Counter()
            for s in table:
                if s.kind in (3, 4) or s.name.startswith((b"_ZThn0_", b".bald")) or s.name.endswith((b".moved", b"@plt")):
                    continue
                size = 0 if s.name in self.cold_sizes else s.size
                out[s.name, s.kind, s.bind, s.other, size, s.section == 0, s.section == 0xfff1] += 1
            return out
        # A folded function or a stub has the size of whichever definition the link kept.
        self.cold_sizes = {b"ifn"}
        for table in ("symbols", "dynsym"):
            now, want = rows(self.new, getattr(self.new, table)), rows(self.cold, getattr(self.cold, table))
            # An object that did not change keeps a section that nothing uses any more (bald-elf-replace-drops).
            unused = Counter({row: n for row, n in (now-want).items() if self.collects and not row[5]})
            need(now == want+unused, table, "differs:", sorted((now-want).items())[:4], "for", sorted((want-now).items())[:4])
        locals_ = self.new.section(".symtab")[7]
        for i, s in enumerate(self.new.symbols):
            need((s.bind == 0) == (i < locals_), "a local after a global in .symtab at", i)
            if s.section and s.section < 0xff00 and s.kind != 6 and s.size:
                home = self.new.sections[s.section]
                need(home[3] <= s.value and s.value+s.size <= home[3]+home[5], s.name.decode(), "is outside of", home[0])
        exported = {}
        for s in self.new.symbols:
            if s.bind and s.section:
                exported[s.name] = s
        for s in self.new.dynsym:
            other = exported.get(s.name)
            if s.section and other and s.kind != 6:
                need(s.value == other.value or self.new.jump(s.value) == other.value, s.name.decode(), "is exported at", s.value)

        def relocations(image):
            return {(k, image.dynsym[s].name) for _, k, s, _ in image.relas if s}
        need(relocations(self.new) == relocations(self.cold), "other dynamic relocations by name:",
             sorted(relocations(self.new) ^ relocations(self.cold))[:4])

    def kept(self):
        """The rows of tables that tell of nothing edited are the old ones."""
        old, new = self.old, self.new
        spans = sorted((p.place, p.place+max(p.size, 1)) for p in [*self.found, *self.before] if p.name != ".eh_frame")
        starts = [a for a, _ in spans]

        # A patch can also load a member of an archive that nothing used before.
        added_code = new.section(".bald.text")

        def edited(address):
            if added_code and added_code[3] <= address < added_code[3]+added_code[5]:
                return True
            i = bisect.bisect_right(starts, address)
            return i and address < max(b for _, b in spans[max(0, i-8):i]) or address in self.slots or address in self.old_slots

        def moved(row):
            return edited(row[0]) or row[1] == 8 and edited(row[3]) or old.jump_to(row[0], edited) or new.jump_to(row[0], edited)
        for image, other in ((old, new), (new, old)):
            for a, row in image.dynamic.items():
                there = other.dynamic.get(a)
                same = there and there[:2] == row[:2] and there[3] == row[3] and other.named(there[2]) == image.named(row[2])
                need(same or moved(row) or there and moved(there), "the dynamic relocation of", a, "changed")
        # A full link leaves either nothing or the address where the loader writes one.
        words = defaultdict(set)
        for a, row in self.cold.dynamic.items():
            if row[1] in (1, 6) or row[1] == 8 and row[3]:
                words[row[1]].add(self.cold.word(a) == 0)
        for a, row in new.dynamic.items():
            if (words[row[1]] == {True} or row[1] == 8 and row[3] and words[8] == {False}) and new.section(".relr.dyn") is None:
                need(new.word(a) == (0 if words[row[1]] == {True} else row[3]), "a loaded word holds", new.word(a), "at", a)
        # Unwind records of what stays.
        records = [{(r[0], r[1], bytes(r[3][16:17])+bytes(r[3][17+r[3][16]:]).rstrip(b"\0")) for r in self.records(i) if not edited(r[0]) and r[1] > r[0]}
                   for i in (old, new)]
        need(records[0] == records[1] or self.nameless, "other unwind records of what stays:", sorted(records[0] ^ records[1])[:2])
        kept_headers(old.sections, new.sections)
        for i, (a, b) in enumerate(zip(old.segments, new.segments)):
            need(a == b or a[0] == 0 and b[0] == 1 or a[0] == b[0] and a[0] in (7, 0x6474e550), "program header", i, "changed")
        # The dynamic table names the tables where they are now.
        tables = [dict(i.tags()) for i in (old, new)]
        need(list(dict(old.tags())) == list(dict(new.tags())), "other dynamic tags")
        homes = {5: (".dynstr", 3), 6: (".dynsym", 3), 7: (".rela.dyn", 3), 8: (".rela.dyn", 5), 10: (".dynstr", 5), 0x6ffffef5: (".gnu.hash", 3),
                 0x6ffffff0: (".gnu.version", 3), 0x6ffffffe: (".gnu.version_r", 3), 0x6fffffff: (".gnu.version_r", 7), 36: (".relr.dyn", 3),
                 35: (".relr.dyn", 5)}
        for tag, value in tables[1].items():
            home, field = homes.get(tag, (None, None))
            if home and new.section(home):
                need(value == new.section(home)[field], "dynamic tag", tag, "is", value, "but", home, "is at", new.section(home)[field])
            elif tag == 0x6ffffff9:
                need(value == sum(1 for r in new.relas if r[1] == 8 and r in new.leading), "DT_RELACOUNT is", value)
            elif tag in (1, 14, 15, 29):
                need(new.string(value) == old.string(tables[0][tag]), "dynamic tag", tag, "names something else")
            elif tag not in (25, 26, 27, 28, 12, 13):
                need(value == tables[0][tag], "dynamic tag", tag, "changed")

    def changes(self, moved):
        """`Did`: what changed is in what went, what came or a table."""
        old, new = self.old.data, self.new.data
        allowed = [(0, 64), (self.new.phoff, self.new.phoff+56*self.new.phnum)]
        for image in (self.old, self.new):
            allowed.append((image.shoff, image.shoff+64*image.shnum))
            for name, kind, flags, _, offset, size, *_ in image.sections:
                if name in (".eh_frame", ".eh_frame_hdr", ".rela.dyn", ".relr.dyn", ".dynsym", ".dynstr", ".gnu.hash", ".hash", ".gnu.version", ".dynamic",
                            ".gnu.version_r", ".init_array", ".fini_array", ".note.gnu.build-id", ".symtab", ".strtab", ".shstrtab",
                            ".bald.text", ".bald.rodata", ".bald.data", ".bald.eh_frame.orig") or name.startswith(".debug"):
                    allowed.append((offset, offset+size))
        # The recovered locals do not license jumps or edits to other tables.
        # Only their exact former spans need adding here. The new bytes were
        # checked against the input in short_moves.
        for p, current in moved.items():
            if p.place != current.place:
                at = self.old.offset(p.place, p.size)
                need(at == self.new.offset(p.place, p.size), p, "changed file mapping")
                allowed.append((at, at+p.size))
        for p in [*self.found, *self.before]:
            if p.kind != 8 and p.size:
                at = self.new.offset(p.place, p.size)
                allowed.append((at, at+p.size))
        for image in (self.old, self.new):
            for s in image.symbols:
                if s.name.startswith(b"_ZThn0_") and image.sections[s.section][0] != ".symtab":
                    at = image.offset(s.value, s.size)
                    allowed.append((at, at+s.size))
        rows = self.new.dynamic, self.old.dynamic
        for r in {r for r in rows[0].keys() | rows[1].keys() if rows[0].get(r) != rows[1].get(r)} | self.slots | self.old_slots:
            try:
                at = self.new.offset(r, 8)
            except Wrong:
                continue
            allowed.append((at, at+8))
        allowed.sort()
        n, at, spans = min(len(old), len(new)), 0, iter(allowed)
        for a, b in [*spans, (n, n)]:
            a = min(a, n)
            while at < a and old[at:a] != new[at:a]:
                j = next(j for j in range(at, a) if old[j] != new[j])
                # `--discard-all` leaves out the names of jumps.
                at = max(self.left(j), at)
                need(at > j, "file offset", j, "changed, which belongs to", self.owner(j))
            at = max(at, b)

    def left(self, offset):
        """The end of the jump at a file offset, which a moved function left now or before."""
        load = next((s for s in self.new.loads if s[1] & 1 and s[2] <= offset < s[2]+s[4]), None)
        for image, parts in ((self.new, self.found), (self.old, self.before)):
            # A jump can start with an `endbr64`.
            marked = load and image.bytes(offset-load[2]+load[3], 4) == b"\xf3\x0f\x1e\xfa"
            for at in range(offset-8, offset+5 if marked else offset+1) if load else ():
                code = image.bytes(at-load[2]+load[3], 5)
                to = image.jump(at-load[2]+load[3]) if code[:1] == b"\xe9" else None
                if to and any(p.place <= to < p.place+p.size for p in parts if p.flags & EXEC and p.size):
                    return at+5
        return 0

    def owner(self, offset):
        home = next((s for s in self.new.sections if s[1] not in (0, 8) and s[4] <= offset < s[4]+s[5]), None)
        if home is None:
            return "nothing"
        at = offset-home[4]+home[3]
        near = [max((s for s in image.symbols if s.section and s.value <= at and s.kind in (1, 2, 10)), key=lambda s: s.value, default=None)
                for image in (self.old, self.new)]
        return f"{home[0]} at {at:#x}, by " + " and ".join(f"{s.name.decode()}+{at-s.value:#x} of {s.size:#x}" if s else "nothing" for s in near)


ADDED = {".bald.text", ".bald.rodata", ".bald.data", ".bald.eh_frame.orig"}


def kept_headers(old, new):
    """The old sections have their headers in the old order. New ones directly follow the last loaded section, and what names a section by its number counts them."""
    names = {s[0] for s in old}
    added = [i for i, s in enumerate(new) if s[0] in ADDED-names]
    start = max(i for i, s in enumerate(old) if s[2] & ALLOC)+1 if added else len(old)
    need(added == list(range(start, start+len(added))) and len({new[i][0] for i in added}) == len(added), "new sections are not after the last loaded one:", added)
    need(len(new) == len(old)+len(added), "sections went or came:", sorted({s[0] for s in new} ^ names))
    # Numbers from 0xff00 on are no sections.
    number = lambda i: i+len(added) if start <= i < 0xff00 else i
    for a, b in zip(old, new[:start]+new[start+len(added):]):
        need(a[:3] == b[:3], "the header of", a[0], "changed")
        need(b[6] == number(a[6]), a[0], "has a link to section", b[6], "but not to", number(a[6]))
        if a[0] not in (".symtab", ".gnu.version_r", ".dynsym"):
            # The section that relocations are for.
            info = number(a[7]) if a[1] in (4, 9) or a[2] & 0x40 else a[7]
            need(b[7] == info, a[0], "has the information", b[7], "but not", info)
        need(a[8] == b[8] or a[2] & TLS, a[0], "has another alignment")


def refused_headers(old, new):
    """`kept_headers` refuses each header of `new` with one field changed, and other places for the new sections. Returns the number of tries."""
    tries = []
    for i, s in enumerate(new):
        if s[0] in ADDED:
            continue
        for field in (0, 1, 2, 6, 7, 8):
            if field == 7 and s[0] in (".symtab", ".gnu.version_r", ".dynsym") or field == 8 and s[2] & TLS:
                continue
            value = s[field]+"x" if field == 0 else s[field]+1
            tries.append(new[:i]+[(*s[:field], value, *s[field+1:])]+new[i+1:])
        tries.append(new[:i]+new[i+1:])
    if len(new) > len(old):
        at = [i for i, s in enumerate(new) if s[0] in ADDED]
        fresh, rest = [new[i] for i in at], [s for s in new if s[0] not in ADDED]
        # The numbers in the other headers are those of the right place.
        tries += [rest+fresh, rest[:at[0]-1]+fresh+rest[at[0]-1:], new[:at[0]]+[new[at[0]]]+new[at[0]:]]
    for changed in tries:
        try:
            kept_headers(old, changed)
        except Wrong:
            continue
        raise AssertionError(f"accepted {changed} after {old}")
    return len(tries)


def check(old, new, before, objects, cold, options):
    was = Check(old, old, before, old, options)
    was.places()
    was.contents()
    now = Check(old, new, objects, cold, options)
    now.run(was)
    return now


FLAGS = {"static": ["-fno-pie", "-fPIC"], "nopie": ["-fno-pie", "-fPIC"], "pie": ["-fPIE", "-fPIC"], "static-pie": ["-fPIE", "-fPIC"], "shared": ["-fPIC"]}
OPTIONS = ["--gc-sections", "--build-id=sha1", "--emit-relocs", "--icf=all", "--strip-debug", "-z now", "-z separate-code", "-z noseparate-code",
           "--export-dynamic", "-Bsymbolic", "-z pack-relative-relocs", "--no-relax", "--discard-all", "--sort-section=alignment", "-z rewrite-endbr"]


class Source:
    """A program of three files that edits change a function or a variable at a time."""

    def __init__(self, r, hidden):
        """`hidden` is the share of the variables that are static."""
        self.r, self.next, self.hidden = r, 0, hidden
        self.files = {"a": {}, "b": {}, "c": {}}
        for name in self.files:
            for _ in range(r.randint(2, 5)):
                self.function(name)
            for _ in range(r.randint(1, 4)):
                self.variable(name)

    def number(self):
        self.next += 1
        return self.next

    def items(self, file, kind):
        return [i for i in self.files[file].values() if i["kind"] == kind]

    def every(self, kind):
        return [(file, i) for file in self.files for i in self.items(file, kind)]

    def function(self, file):
        n, r = self.number(), self.r
        item = {"kind": "function", "n": n, "size": r.randint(1, 12), "static": r.random() < .25, "calls": [], "reads": [],
                "string": r.random() < .3, "switch": r.random() < .2, "throws": r.random() < .3, "weak": r.random() < .1}
        self.files[file][n] = item
        self.join(file, item)
        return item

    def variable(self, file):
        n, r = self.number(), self.r
        what = r.choice(["data", "data", "const", "bss", "thread", "thread-bss", "pointer", "names", "relro"])
        item = {"kind": "variable", "n": n, "what": what, "size": r.randint(1, 20), "static": r.random() < self.hidden, "align": r.choice([0, 0, 0, 16, 64])}
        self.files[file][n] = item
        return item

    def join(self, file, item):
        """Let a function use others that are older, and an older one of its file use it."""
        seen = [i["n"] for f, i in self.every("function") if i["n"] < item["n"] and (f == file or not i["static"])]
        item["calls"] = self.r.sample(seen, min(len(seen), self.r.randint(0, 2)))
        seen = [i["n"] for f, i in self.every("variable") if f == file or not i["static"]]
        item["reads"] = self.r.sample(seen, min(len(seen), self.r.randint(0, 3)))

    def edit(self):
        r, file = self.r, self.r.choice(list(self.files))
        functions, variables = self.items(file, "function"), self.items(file, "variable")
        what = r.choice(["grow"]*4+["shrink"]*2+["add"]*3+["data"]*2+["move"]*3+["remove", "resize", "resize", "use"])
        if what in ("grow", "shrink") and functions:
            item = r.choice(functions)
            item["size"] = item["size"]+r.randint(1, 40) if what == "grow" else max(0, item["size"]-r.randint(1, 20))
        elif what == "add":
            item = self.function(file)
        elif what == "data":
            item = self.variable(file)
        elif what == "resize" and variables:
            item = r.choice(variables)
            item["size"] = max(1, item["size"]+r.choice([-4, -1, 1, 3, 30, 300]))
        elif what == "use" and functions:
            item = r.choice(functions)
            self.join(file, item)
        elif what == "move" and len(functions) > 1:
            item = r.choice(functions+variables)
            del self.files[file][item["n"]]
            item["static"] = False
            for uses in ("calls", "reads"):
                item[uses] = [n for f, i in self.every("function")+self.every("variable") for n in [i["n"]] if n in item.get(uses, ()) and not i["static"]]
            to = r.choice([f for f in self.files if f != file])
            self.files[to] = dict(sorted({**self.files[to], item["n"]: item}.items()))
        elif what == "remove" and len(functions) > 1:
            item = r.choice(functions+variables)
            del self.files[file][item["n"]]
            for _, i in self.every("function"):
                for uses in ("calls", "reads"):
                    i[uses] = [n for n in i[uses] if n != item["n"]]
        else:
            return None
        return f"{what} {item['n']} in {file}"

    def write(self, file):
        here, out = self.files[file], []
        cxx = file == "c"
        names = {i["n"]: i for _, i in self.every("function")+self.every("variable")}
        out.append("#include <stdio.h>\n#include <string.h>")
        if cxx:
            out.append("#include <stdexcept>\nstruct V { virtual ~V() {} virtual int f(int x) { return x+1; } };\nstruct W : V { int f(int x) override; };\n"
                       "template<class T> T twice(T x) { static T n = 4; return x+n; }\n")
        if cxx:
            out.append('extern "C" {')
        thread = "__thread"
        for n, i in names.items():
            static = "static " if n in here and i["static"] else "extern "
            if i["kind"] == "function":
                out.append(f"{'static' if n in here and i['static'] else ''} int f{n}(int);")
            elif not (n in here and i["static"]):
                const = "const " if i["what"] in ("const",) else ""
                kind = {"names": "const char *", "pointer": "int (*", "relro": "const char *const "}.get(i["what"], f"{thread} int " if "thread" in i["what"] else const+"int ")
                out.append(f"{static}{kind}v{n}[]{')(int)' if i['what'] == 'pointer' else ''};")
        out.append(f"static int zero_{file}(int x) {{ return x+{ord(file)}; }}")
        for n, i in here.items():
            if i["kind"] != "variable":
                continue
            size, what = i["size"], i["what"]
            static = "static " if i["static"] else ("extern " if cxx else "")
            align = f"__attribute__((aligned({i['align']})))" if i["align"] else ""
            numbers = ",".join(str((n*7+k*3) % 101) for k in range(size))
            targets = [m for m, j in names.items() if j["kind"] == "function" and m < n and not j["static"]]
            if what == "data":
                out.append(f"{static}int v{n}[{size}] {align} = {{{numbers}}};")
            elif what == "const":
                out.append(f"{static}const int v{n}[{size}] {align} = {{{numbers}}};")
            elif what == "bss":
                out.append(f"{static if static == 'static ' else ''}int v{n}[{size}] {align};")
            elif what == "thread":
                out.append(f"{static}{thread} int v{n}[{size}] = {{{numbers}}};")
            elif what == "thread-bss":
                out.append(f"{static if static == 'static ' else ''}{thread} int v{n}[{size}];")
            elif what == "pointer":
                out.append(f"{static}int (*v{n}[{size}])(int) = {{{','.join(f'f{targets[k%len(targets)]}' if targets else f'zero_{file}' for k in range(size))}}};")
            else:
                words = ",".join('"%s"' % (f"word {n} " + "x"*(k % 5)) for k in range(size))
                out.append(f"{static}const char *{'const ' if what == 'relro' else ''}v{n}[{size}] = {{{words}}};")
        for n, i in here.items():
            if i["kind"] != "function":
                continue
            body = ["unsigned s = x;"]
            body += [f"s = s*{k*2+3}u+{(n*13+k*17) % 251}u; s ^= s >> {k % 7+1};" for k in range(i["size"])]
            body += [f"if (x > 0) s += f{m}(x-1);" for m in i["calls"] if m in names]
            for m in i["reads"]:
                j = names.get(m)
                if j is None:
                    continue
                at = f"v{m}[s % {j['size']}]"
                body.append({"pointer": f"if (x > 0) s += {at}(0);", "names": f"s += strlen({at});", "relro": f"s += strlen({at});"}.get(j["what"], f"s += {at};"))
                if j["what"] in ("data", "bss", "thread", "thread-bss"):
                    body.append(f"{at.replace(f's % ', f'x % ').replace('x %', '(unsigned)x %')} += 1;")
            if i["string"]:
                body.append(f'char b[64]; snprintf(b, sizeof b, "function {n} %u", s); s += strlen(b);')
            if i["switch"]:
                body.append("switch (x) {"+"".join(f"case {k}: s ^= {k*n*31 % 977}; s = s*{k*2+3}; break;" for k in range(6))+"}")
            if cxx and i["throws"]:
                body.append(f'W w; V *v = &w; try {{ if (v->f(x) > 4) throw std::runtime_error("n{n}"); }} catch (std::exception &e) {{ s += strlen(e.what()); }} s += twice(x);')
            static = "static " if i["static"] else "__attribute__((weak)) " if i["weak"] else ""
            out.append(f"{static}__attribute__((noinline{',used' if i['static'] else ''})) int f{n}(int x) {{ {' '.join(body)} return s & 0xffff; }}")
        if file == "a":
            calls = " ".join(f'printf("{n} %d\\n", f{n}(3));' for f, i in self.every("function") for n in [i["n"]] if f == "a" or not i["static"])
            out.append(f"int main(void) {{ {calls} return 0; }}")
        if cxx:
            out.append("}\nint W::f(int x) { return x+2; }")
        return "\n".join(out)+"\n"


class Program(Session):
    """Random edits of a program's source. The first link after each is an incremental one."""

    def __init__(self, seed, linker, work):
        r = random.Random(seed)
        kind = r.choice(list(FLAGS))
        options = [w for o in r.sample(OPTIONS, r.choice([0, 1, 1, 2])) for w in o.split()]
        # Without names, nothing says where an unused variable is.
        self.source, self.folder = Source(r, 0 if "--discard-all" in options else .3), work
        self.flags = ["-O2" if r.random() < .7 else "-O0", r.choice(FLAGS[kind])]
        if r.random() < .85:
            self.flags += ["-ffunction-sections", "-fdata-sections"]
        if r.random() < .3:
            self.flags.append("-g")
        if r.random() < .2:
            self.flags.append("-fcf-protection=full")
        objects = {("", n): self.compile(n) for n in self.source.files}
        self.setup(r, kind, r.choice(["ld.bfd", "ld.lld"]), {f"{n}.o": objects["", n] for n in r.sample(["a", "b", "c"], 3)}, options, linker, work, True)

    def compile(self, name):
        # The assembler can't write to a pipe.
        path = self.folder/f"new-{name}.o"
        subprocess.run([*(["g++", "-x", "c++"] if name == "c" else ["gcc", "-x", "c"]), *self.flags, "-w", "-c", "-", "-o", path],
                       input=self.source.write(name).encode(), capture_output=True, check=True)
        return path.read_bytes()

    def output(self, side):
        if self.kind == "shared":
            return None
        result = subprocess.run([self.work/side/"x"], capture_output=True, timeout=20)
        return result.returncode, result.stdout

    def runtime(self, route, allow_startup_fault=False):
        warm, cold = self.output("warm"), self.output("cold")
        need(warm == cold, "different status or stdout after", route, warm, cold)
        if self.kind == "shared":
            return None
        if allow_startup_fault and warm == (-signal.SIGSEGV, b""):
            return None
        # Source.write's main always prints at least one result and returns zero.
        status, stdout = warm
        need(status == 0 and stdout, "no successful execution after", route, "status", str(status), "stdout", stdout)
        return stdout

    def initial_output(self, allow_startup_fault=False):
        route, image = self.link("cold")
        need(route == "full" and image is not None, "initial cold link failed:", route)
        return self.runtime("initial link", allow_startup_fault)

    def start(self):
        self.write(self.clean)
        route, image = self.link("warm")
        need(route == "full", "the program does not link:", route)
        return image

    def step(self, last, before, objects, starts, counts):
        self.write({n: d for n, d in objects.items() if d != before[n]})
        (route, warm), (_, cold) = self.link("warm"), self.link("cold")
        counts[route] += 1
        need((warm is None) == (cold is None), "only one link succeeds")
        need(warm is not None, "the edited program does not link")
        if route == "replace":
            (self.work/"before").mkdir(exist_ok=True)
            for name, data in {"x": last, **before}.items():
                (self.work/"before"/name).write_bytes(data)
            now = check(last, warm, {**before, **starts}, {**objects, **starts}, cold, self.command)
            counts["refused headers"] += refused_headers(now.old.sections, now.new.sections)
            counts[f"re-placed {self.kind}"] += 1
        return route, warm

    def run(self, steps, counts):
        objects = dict(self.clean)
        # The start files read `main`, which a patch can move.
        starts = {Path(w).name: Path(w).read_bytes() for w in self.command if w.endswith("crt1.o")}
        last = self.start()
        relaxed, startup_fault = None, False
        if self.kind == "static-pie" and "--no-relax" in self.command:
            # _start can call an unrelocated GOT entry before main. Establish
            # this symptom on the unedited pair. Keep checking that history,
            # and link the very same objects with relaxation in separate caches.
            initial = self.initial_output(allow_startup_fault=True)
            startup_fault = initial is None
            relaxed = copy(self)
            relaxed.command = [w for w in self.command if w != "--no-relax"]
            relaxed.work = self.work/"relaxed"
            for side in ("warm", "cold"):
                (relaxed.work/side).mkdir(parents=True)
            other = relaxed.start()
            live = relaxed.initial_output()
            need(startup_fault or initial == live, "relaxation changed initial output")
        for _ in range(steps):
            edits = [e for e in (self.source.edit() for _ in range(self.r.choice([1, 1, 1, 2, 3]))) if e]
            if not edits:
                continue
            self.log += edits
            before, objects = objects, {f"{n}.o": self.compile(n) for n in (f[0] for f in objects)}
            route, last = self.step(last, before, objects, starts, counts)
            output = self.runtime(route, startup_fault)
            if relaxed:
                replay, other = relaxed.step(other, before, objects, starts, Counter())
                need(route != "replace" or replay == "replace", "relaxed replacement took route", replay)
                live = relaxed.runtime("relaxed "+replay)
                need(output is None or output == live, "relaxation changed output after", route)
                counts["relaxed "+replay] += 1
        return relaxed


class Mangled(Session):
    """Random edits of the bytes of objects, as patched_link.py makes them."""

    def __init__(self, seed, linker, objects, work):
        super().__init__(seed, linker, objects, work)
        self.starts = {Path(w).name: Path(w).read_bytes() for w in self.command if w.endswith("crt1.o")}

    def replaced(self, old, new, before, objects, cold):
        if cold is not None and self.kind != "relocatable":
            check(old, new, {**before, **self.starts}, {**objects, **self.starts}, cold, self.command)


def one(seed, linker, folder, steps):
    work, counts = Path(folder)/str(seed), Counter()
    work.mkdir()
    program = None
    try:
        program = Program(seed, linker, work)
        program.run(steps, counts)
    except Exception as error:
        said = getattr(error, "stderr", b"") or b""
        log = ""
        if program and hasattr(program, "command"):
            options = [w for w in program.command[1:] if "/" not in w]
            log = f"\n  {program.kind} {Path(program.command[0]).name} {' '.join(options)}\n  {' '.join(program.flags)}\n  after {program.log}"
        where = "" if isinstance(error, Wrong) else traceback.format_exc(limit=-3)
        return counts, f"seed {seed}: {type(error).__name__} {error}{log}\n{where}{said[-600:].decode()}"
    shutil.rmtree(work)
    return counts, None


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linker", type=Path, required=True)
    parser.add_argument("--first", type=int, default=0, help="the first seed")
    parser.add_argument("--programs", type=int, default=40)
    parser.add_argument("--steps", type=int, default=8)
    parser.add_argument("--jobs", type=int, default=os.cpu_count())
    parser.add_argument("--keep", type=Path, help="leave the files of failures here")
    args = parser.parse_args()
    counts, failed = Counter(), []
    with tempfile.TemporaryDirectory(prefix="replaced-link-") as folder, ThreadPoolExecutor(args.jobs) as pool:
        if args.keep:
            args.keep.mkdir(parents=True, exist_ok=True)
        seeds = range(args.first, args.first+args.programs)
        for some, error in pool.map(lambda seed: one(seed, args.linker.resolve(), args.keep or folder, args.steps), seeds):
            counts += some
            if error:
                failed.append(error)
                print(error, flush=True)
    print(dict(counts))
    if failed:
        raise SystemExit(f"{len(failed)} programs failed")
    if counts["replace"] < args.programs:
        raise SystemExit("too few re-placed files")


if __name__ == "__main__":
    main()
