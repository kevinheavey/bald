"""Compare the code and data of two linkers' x86-64 files for the same inputs, function by function.

Two linkers place things at different addresses, so equal functions differ where they hold addresses. For each such place this
looks at what the two addresses lead to: the same symbol, import, thread-local or bytes. It thus finds a wrong address in code
that no test runs.
"""

import bisect
import functools
import gc
from pathlib import Path
import struct
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from elf_facts import Elf  # noqa: E402

RELATIVE, IRELATIVE = 8, 37

# musl's start files register the first unwind record here, of which GNU ld loses track as it merges records.
UNWINDING = {"__do_init", "__do_fini"}

# Raise this when a change here can change a verdict: earlier results then count as missing.
VERSION = 10


class Image:
    def __init__(self, path):
        self.elf = elf = Elf(Path(path).read_bytes())
        self.places = sorted((s["addr"], s["addr"]+s["size"], s) for s in elf.sections if s["flags"] & 2 and s["size"] and not (s["flags"] & 0x400 and s["type"] == 8))
        self.starts = [place[0] for place in self.places]
        self.tls = next((s for s in elf.segments if s["type"] == 7), None)
        self.block = -(-self.tls["memsz"]//self.tls["align"])*self.tls["align"] if self.tls else 0
        table = next((s for s in elf.sections if s["type"] == 2), None)
        rows = [s for s in elf.symbols(table) if s["shndx"] and s["shndx"] < 0xff00 and s["type"] in (0, 1, 2, 6, 10) and s["name"]] if table else []
        self.named = {}
        self.sized, self.thread, self.exact = [], [], {}
        for s in rows:
            if s["type"] == 6:
                self.thread.append((s["value"], s["size"], s["name"]))
            else:
                self.exact.setdefault(s["value"], set()).add(s["name"])
                if s["size"]:
                    self.sized.append((s["value"], s["size"], s["name"]))
                    self.named.setdefault((s["name"], s["size"], s["type"]), []).append(s["value"])
        self.sized.sort()
        self.symbol_starts = [s[0] for s in self.sized]
        # Caches of its own, so that the file goes when this object does.
        self.names, self.thread_names = functools.lru_cache(None)(self._names), functools.lru_cache(None)(self._thread_names)
        self.dynamic = {}
        for s in elf.sections:
            if s["type"] in (4, 9) and s["flags"] & 2:
                names = [one["name"] for one in elf.symbols(elf.sections[s["link"]])] if s["link"] else []
                for place, kind, symbol, addend in elf.relocations(s):
                    self.dynamic[place] = (kind, names[symbol] if symbol else "", addend or 0)
            elif s["type"] == 19:
                # Packed relocations: an even word is a place, and an odd one has a bit for each of the 63 words after the last.
                for word, in struct.iter_unpack("<Q", elf.data[s["offset"]:s["offset"]+s["size"]]):
                    places = [word] if not word & 1 else [after+8*i for i in range(63) if word >> i+1 & 1]
                    after = word+8 if not word & 1 else after+8*63
                    for place in places:
                        self.dynamic[place] = (RELATIVE, "", struct.unpack("<Q", self.read(place, 8))[0])

    def section(self, address):
        i = bisect.bisect_right(self.starts, address)-1
        return self.places[i][2] if i >= 0 and address < self.places[i][1] else None

    def read(self, address, count):
        s = self.section(address)
        if s is None or s["type"] == 8:
            return b""
        at = address-s["addr"]
        return self.elf.data[s["offset"]+at:s["offset"]+min(at+count, s["size"])]

    def _names(self, address):
        """The symbols that an address is in or at, with its distance from their start."""
        found = {(name, 0) for name in self.exact.get(address, ())}
        i = bisect.bisect_right(self.symbol_starts, address)-1
        while i >= 0 and i > bisect.bisect_right(self.symbol_starts, address)-12:
            start, size, name = self.sized[i]
            # The end of an object is an address in it too: loops compare with it.
            if address <= start+size:
                found.add((name, address-start))
            i -= 1
        return found

    def _thread_names(self, value):
        """The thread-locals at a distance from the thread pointer, or from the start of the file's block."""
        offsets = (value, value+self.block) if self.tls else ()
        return {(name, offset-start) for start, size, name in self.thread for offset in offsets if start <= offset <= start+size}

    def slot(self, address):
        """What a GOT entry holds, as a name or an address."""
        if address in self.dynamic:
            kind, name, addend = self.dynamic[address]
            return ("name", kind if kind not in (6, 7) else 6, name, addend) if kind not in (RELATIVE, IRELATIVE) else ("address", addend)
        s = self.section(address)
        if s is None or not s["name"].startswith((".got", ".data.rel.ro", ".relro")):
            return None
        data = self.read(address, 8)
        value = struct.unpack("<Q", data)[0] if len(data) == 8 else 0
        return ("address", value)

    def stub(self, address):
        """The GOT entry that a stub for an import jumps through."""
        s = self.section(address)
        if s is None or not s["name"].startswith((".plt", ".iplt")):
            return None
        data = self.read(address, 16)
        at = data.find(b"\xff\x25")
        return address+at+6+struct.unpack_from("<i", data, at+2)[0] if 0 <= at <= 6 and len(data) >= at+6 else None

    def missing(self, address):
        """Whether a call of this address is one of an undefined weak function, which has no address or a stub for none."""
        return address == 0 or bool(at := self.stub(address)) and self.slot(at) == ("address", 0)


    def uleb(self, address):
        value = shift = 0
        while True:
            byte = self.read(address, 1)[0]
            address, value, shift = address+1, value | (byte & 127) << shift, shift+7
            if byte < 128:
                return value, address

    def tables(self):
        """The place and length of the exception table of each function that has one, with its landing pads and caught types."""
        header = next((s for s in self.elf.sections if s["name"] == ".eh_frame_hdr"), None)
        found = {}
        for i in range(self.elf.u("I", header["offset"]+8)[0] if header else 0):
            start, record = (value+header["addr"] for value in self.elf.u("ii", header["offset"]+12+8*i))
            size, back = struct.unpack("<II", self.read(record, 8))
            cie = record+4-back
            letters = self.read(cie+9, 16).split(b"\0")[0]
            if not letters.startswith(b"z") or b"L" not in letters:
                continue
            _, at = self.uleb(cie+9+len(letters)+1)
            _, at = self.uleb(at)
            _, at = self.uleb(at)
            _, at = self.uleb(at)
            how = None
            for letter in letters[1:].decode():
                kind = self.read(at, 1)[0] if letter in "RLP" else None
                at += letter in "RLP"
                if letter == "L":
                    how = kind
                elif letter == "P":
                    at += {0: 8, 2: 2, 3: 4, 4: 8}[kind & 7]
            _, place = self.uleb(record+16)
            if how not in (0x1b, 0x0b, 0x03):
                continue
            value = struct.unpack("<i", self.read(place, 4))[0]
            if value == 0:
                continue
            table = value+(place if how & 0x10 else 0)
            at = table+1
            if self.read(table, 1) != b"\xff":
                continue
            types, at = self.read(at, 1)[0], at+1
            end = None
            if types != 0xff:
                length, at = self.uleb(at)
                end = at+length
            length, at = self.uleb(at+1)
            found[start] = (table, (end or at+length)-table)
        return found


class Pair:
    def __init__(self, ours, theirs):
        self.a, self.b = Image(ours), Image(theirs)
        self.tables = self.a.tables(), self.b.tables()
        self.same = functools.lru_cache(None)(self._same)

    def _same(self, a, b, depth=0):
        """Whether an address of one file leads to the same thing as one of the other file."""
        if 0 in (a, b) and self.a.missing(a) and self.b.missing(b):
            return True
        first, second = self.a.section(a), self.b.section(b)
        if first is None or second is None:
            return bool(self.a.names(a) & self.b.names(b))
        if self.a.names(a) & self.b.names(b):
            return True
        if depth > 3:
            return False
        one, other = self.a.stub(a), self.b.stub(b)
        if one and other:
            return self.same(one, other, depth+1)
        one, other = self.a.slot(a), self.b.slot(b)
        if one and other and (one[0] == "name" or other[0] == "name"):
            return one == other
        if one and other and self.same(one[1], other[1], depth+1):
            return True
        x, y = self.a.read(a, 16), self.b.read(b, 16)
        if first["type"] == 8 or second["type"] == 8:
            return first["type"] == second["type"] and first["name"] == second["name"] and not self.a.names(a) and not self.b.names(b)
        # The length of a constant without a symbol is not known, and another one follows it. So its first byte has to do, or
        # for the end of a constant the byte before it.
        if not (first["flags"] | second["flags"]) & 5 and (x[:1] == y[:1] or self.a.read(a-1, 1) == self.b.read(b-1, 1)):
            return True
        if first["name"] == second["name"] and self.same_data(a, b, x, y, depth):
            return True
        # The end of a table of pointers, which loops compare with.
        p, q = self.a.read(a-16, 16), self.b.read(b-16, 16)
        if first["name"] == second["name"] == ".data.rel.ro" and (any(p) or any(q)) and self.same_data(a-16, b-16, p, q, depth):
            return True
        if len(x) >= 8 and len(y) >= 8:
            p, q = struct.unpack_from("<Q", x)[0], struct.unpack_from("<Q", y)[0]
            if p and q and self.a.section(p) and self.b.section(q) and self.same(p, q, depth+1):
                return True
            return all(p == q or self.same(a+p, b+q, depth+1) for p, q in zip(struct.unpack_from("<2i", x), struct.unpack_from("<2i", y)))
        return False

    def same_data(self, a, b, x, y, depth):
        """Whether bytes are the same, or parts of pointers to the same things."""
        if len(x) != len(y):
            return False
        for i in range(len(x)):
            ours = next((at for at in range(a+i-7, a+i+1) if at in self.a.dynamic), None)
            theirs = next((at for at in range(b+i-7, b+i+1) if at in self.b.dynamic), None)
            if ours is None and theirs is None:
                if x[i] != y[i]:
                    return False
            elif ours is None or theirs is None or ours-a != theirs-b:
                return False
            else:
                one, other = self.a.slot(ours), self.b.slot(theirs)
                if one != other and not (one[0] == other[0] == "address" and self.same(one[1], other[1], depth+1)):
                    return False
        return True

    def relaxed(self, x, y, at, a, b):
        """The same for a use of a GOT entry that only one of the linkers made direct."""
        for p, q, one, other, start, end, flip in ((x, y, self.a, self.b, a, b, False), (y, x, self.b, self.a, b, a, True)):
            for direct, indirect, back in ((b"\x67\xe8", b"\xff\x15", 0), (b"\xe9", b"\xff\x25", 1), (b"\x8d", b"\x8b", 0), (b"\xc7", b"\x8b", 0)):
                if p[at:at+len(direct)] != direct or q[at:at+len(indirect)] != indirect:
                    continue
                far = at+(1 if direct == b"\xe9" else 2)
                if far+4+back > len(p):
                    continue
                target = struct.unpack_from("<i", p, far)[0]+(0 if direct == b"\xc7" else start+far+4)
                slot = other.slot(end+at+6+struct.unpack_from("<i", q, at+2)[0])
                # An undefined weak symbol is at 0 in both.
                if slot and slot[0] == "address" and (target == slot[1] == 0 or (self.same(slot[1], target) if flip else self.same(target, slot[1]))):
                    return at+6
        return None

    def block(self, x, y, at):
        """The end of the start of the thread-local block. LLD takes the thread pointer for it, and changes the distances from it."""
        for p, q, image in ((x, y, self.a), (y, x, self.b)):
            if p[at:at+8] == bytes.fromhex("31c064488b00482d") and q[at:at+12] == bytes.fromhex("66666664488b042500000000") and \
                    struct.unpack_from("<I", p, at+8)[0] == image.block:
                return at+12
        return None

    def filled(self, x, y, at, a, b):
        """The same for an address that the loader fills in, whatever the file has there."""
        for start in range(max(0, at-7), at+1):
            if a+start in self.a.dynamic and b+start in self.b.dynamic:
                one, other = self.a.slot(a+start), self.b.slot(b+start)
                if one == other or one[0] == other[0] == "address" and self.same(one[1], other[1]):
                    return start+8
        return None

    def field(self, x, y, at, a, b, bases):
        """The end of the address that starts at `at` in both functions if both addresses lead to the same thing."""
        if at+4 <= len(x):
            p, q = struct.unpack_from("<i", x, at)[0], struct.unpack_from("<i", y, at)[0]
            for after in bases:
                if self.same(a+at+after+p, b+at+after+q):
                    return at+4
            if self.a.thread_names(p) & self.b.thread_names(q) or p > 0 and q > 0 and self.same(p, q):
                return at+4
        if at+8 <= len(x):
            p, q = struct.unpack_from("<Q", x, at)[0], struct.unpack_from("<Q", y, at)[0]
            if p and q and self.same(p, q):
                return at+8
        return None

    def unlike(self, name, a, b, size, bases=(4, 5, 6, 8)):
        """Yields how `size` bytes at two addresses differ, if they do in another way than by the addresses in them.

        These are relative to where they are plus one of `bases`: instructions have up to four bytes after them.
        """
        x, y = self.a.read(a, size), self.b.read(b, size)
        if x == y:
            return
        if len(x) != len(y):
            yield name, "one has no contents"
            return
        at = end = 0
        while at < len(x):
            if x[at:at+64] == y[at:at+64]:
                at += 64
                continue
            if x[at] == y[at]:
                at += 1
                continue
            done = self.relaxed(x, y, at, a, b) or self.block(x, y, at) or self.filled(x, y, at, a, b)
            for start in range(at, max(end, at-4)-1, -1):
                if done:
                    break
                done = self.field(x, y, start, a, b, bases)
                done = done if done and done > at else None
            if not done:
                yield name, f"at {at:#x} of {size:#x} ({a+at:#x} and {b+at:#x}): {x[max(0, at-6):at+10].hex()}, not {y[max(0, at-6):at+10].hex()}"
                break
            at = end = done

    def differences(self):
        """Yields each function or object whose bytes differ in another way, and last how many were compared."""
        compared = 0
        for key in sorted(self.a.named.keys() & self.b.named.keys()):
            ours, theirs = self.a.named[key], self.b.named[key]
            if len(set(ours)) != 1 or len(set(theirs)) != 1 or key[0] in UNWINDING:
                continue
            a, b, size = ours[0], theirs[0], key[1]
            compared += 1
            yield from self.unlike(key[0], a, b, size)
            ours, theirs = self.tables[0].get(a), self.tables[1].get(b)
            if key[2] == 2 and (ours or theirs):
                if not ours or not theirs or ours[1] != theirs[1]:
                    yield key[0], f"exception table: {ours}, not {theirs}"
                else:
                    yield from self.unlike(f"exception table of {key[0]}", ours[0], theirs[0], ours[1], (0,))
        self.compared = compared


def examine(ours, theirs):
    """The number of functions and objects compared, and those that differ, for a worker process."""
    pair = Pair(ours, theirs)
    wrong = list(pair.differences())
    found = dict(compared=pair.compared, differ=len(wrong), first=wrong[:5])
    # The caches refer back to their objects.
    del pair
    gc.collect()
    return found


def main():
    pair = Pair(*sys.argv[1:3])
    for name, text in pair.differences():
        print(name, text)
    print(pair.compared, "compared")


if __name__ == "__main__":
    main()
