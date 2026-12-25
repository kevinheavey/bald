"""What dbghelp.dll says of an image and its PDB, read from the files: facts.debugger() for systems other than Windows.

The rules are what dbghelp's answers for link.exe's and LLD's PDBs show:
- Functions are the procedures of the modules, by the name in the record. Thunks are none, nor are procedures
  without a section, which LLD leaves of dropped code, nor those whose record has a decorated name (`??@HASH@`,
  `__sse2_exp2@@16`): their public symbols count instead.
- A public symbol is hidden at the address of a function or of a global variable (not of a thread-local one),
  and if it has no address in a section.
- The lines of an address are those of the module that contributed it, even where equal functions of other
  modules were folded into it.
"""

from bisect import bisect_left, bisect_right
from pathlib import Path
import re
import struct
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
import facts
import pe_verify

MAGIC = b"Microsoft C/C++ MSF 7.00\r\n\x1aDS\0\0\0"
NONE = 0xFFFF
NAME_LIMIT = 2001  # of dbghelp's MAX_SYM_NAME
S_LDATA32, S_GDATA32, S_PUB32 = 0x110C, 0x110D, 0x110E
PROCEDURES = {0x110F, 0x1110, 0x1146, 0x1147}  # S_LPROC32, S_GPROC32 and their _ID forms
LINES, CHECKSUMS = 0xF2, 0xF4
FASTLINK = 0x494E494D
SECTION_HEADERS = 5
u16, u32 = struct.Struct("<H").unpack_from, struct.Struct("<I").unpack_from


class Broken(Exception):
    pass


def cstring(data, at):
    return data[at:data.index(b"\0", at)]


class Container:
    """The numbered streams of an MSF file."""

    def __init__(self, path):
        data = Path(path).read_bytes()
        if data[:32] != MAGIC:
            raise Broken("not an MSF 7.00 file")
        self.data, self.block = memoryview(data), u32(data, 32)[0]
        if self.block < 512:
            raise Broken(f"blocks of {self.block} bytes")
        size = u32(data, 44)[0]
        blocks = self.count(size)
        table = self.join(struct.unpack_from(f"<{self.count(4*blocks)}I", data, 52), 4*blocks)
        self.directory = self.join(struct.unpack(f"<{blocks}I", table), size)
        count, self.streams = u32(self.directory)[0], []
        at = 4+4*count
        for size in struct.unpack_from(f"<{count}I", self.directory, 4):
            size = 0 if size == 0xFFFFFFFF else size
            self.streams.append((at, size))
            at += 4*self.count(size)

    def count(self, size):
        return -(-size // self.block)

    def join(self, blocks, size):
        data, block = self.data, self.block
        found = b"".join([data[b*block:(b+1)*block] for b in blocks])
        if len(found) < size:
            raise Broken("a stream is cut off")
        return found[:size]

    def stream(self, number):
        if number == NONE:
            return b""
        at, size = self.streams[number]
        return self.join(struct.unpack_from(f"<{self.count(size)}I", self.directory, at), size)


class Module:
    """One module's symbols and, sorted by address, its line subsections."""

    def __init__(self, pdb, row):
        stream, symbols, old, lines = row
        self.data, self.checksums = pdb.file.stream(stream), 0
        self.symbols = min(symbols, len(self.data))
        found, at = [], symbols+old
        end = min(at+lines, len(self.data))
        while at+8 <= end:
            kind, size = struct.unpack_from("<II", self.data, at)
            if kind == LINES:
                offset, section, _, length = struct.unpack_from("<IHHI", self.data, at+8)
                if (start := pdb.rva(section, offset)) is not None:
                    found.append((start, length, at+20, at+8+size))
            elif kind == CHECKSUMS:
                self.checksums = at+8
            at += 8+size+3 & ~3
        found.sort(key=lambda row: row[0])
        self.lines, self.starts, self.blocks = found, [row[0] for row in found], {}

    def procedures(self):
        """(name, size, section, offset) of each. Their inner symbols are skipped."""
        data, at, end = self.data, 4, self.symbols
        head, body = struct.Struct("<HH").unpack_from, struct.Struct("<4xI4xI12xIH").unpack_from
        while at < end:
            size, kind = head(data, at)
            if kind in PROCEDURES:
                last, length, offset, section = body(data, at+4)
                yield cstring(data, at+39), length, section, offset
                if last <= at:
                    raise Broken("a procedure without an end")
                at = last
                size = u16(data, at)[0]
            at += size+2

    def line(self, rva):
        """(line, where its file's checksum is), or None."""
        i = bisect_right(self.starts, rva)-1
        if i < 0:
            return None
        # Of equal functions folded within a module, the first has the say.
        i = bisect_left(self.starts, self.starts[i])
        start, length, at, end = self.lines[i]
        if rva >= start+length:
            return None
        if i not in self.blocks:
            found = self.blocks[i] = []
            while at+20 <= end:
                file, count, size = struct.unpack_from("<III", self.data, at)
                if count:
                    found.append((u32(self.data, at+12)[0], at+12, count, file))
                if not size:
                    raise Broken("a line block without a size")
                at += size
            found.sort(key=lambda row: row[0])
        # Where two files have a line for one offset the last counts, but within a file the first.
        blocks, offset = self.blocks[i], rva-start
        j = bisect_right(blocks, offset, key=lambda row: row[0])-1
        if j < 0:
            return None
        first, at, count, file = blocks[j]
        if offset != first:
            rows, key = range(count), lambda k: u32(self.data, at+8*k)[0]
            at += 8*bisect_left(rows, key(bisect_right(rows, offset, key=key)-1), key=key)
        return u32(self.data, at+4)[0] & 0xFFFFFF, self.checksums+file


class Pdb:
    def __init__(self, path):
        self.file = Container(path)
        info = self.file.stream(1)
        self.guid, (named, features) = info[12:28], self.named(info)
        self.fastlink = FASTLINK in features
        dbi = self.file.stream(3)
        (_, _, self.age, self.globals, _, self.publics, _, self.records, _, modules, contributions, *others, _, headers,
         editor) = struct.unpack_from("<iIIHHHHHHiiiiiIii", dbi)
        self.rows, at, end = [], 64, 64+modules
        while at < end:
            self.rows.append(struct.unpack_from("<HIII", dbi, at+34))
            at = dbi.index(b"\0", dbi.index(b"\0", at+64)+1)+4 & ~3
        self.modules = {}
        debug = struct.unpack_from(f"<{headers//2}H", dbi, end+contributions+sum(others)+editor)
        raw = self.file.stream(debug[SECTION_HEADERS])
        self.sections = [None]+[u32(raw, at+12)[0] for at in range(0, len(raw)-39, 40)]
        self.contributions = self.contributed(dbi[end:end+contributions])
        self.starts = [row[0] for row in self.contributions]
        self.names, self.files = self.file.stream(named.get("/names", NONE))[12:], {}

    @staticmethod
    def named(info):
        """The streams that have names, in a serialized hash table, and the flags of the format's features."""
        size = u32(info, 28)[0]
        text, at = info[32:32+size], 32+size
        count, _, words = struct.unpack_from("<III", info, at)
        at += 12+4*words  # the bits of the rows in use
        at += 4+4*u32(info, at)[0]  # those of the deleted ones
        end = at+8*count
        found = {cstring(text, key).decode("latin-1"): value for key, value in struct.iter_unpack("<II", info[at:end])}
        return found, struct.unpack_from(f"<{(len(info)-end)//4}I", info, end)

    def contributed(self, raw):
        """(rva, end, module) of each piece of the image, sorted."""
        if not raw:
            return []
        row = struct.Struct("<HHIIIHHII" if u32(raw)[0] == 0xF12EBA2D else "<HHIIIHHIII")
        tops, count = self.sections, len(self.sections)
        return sorted((tops[section]+offset, tops[section]+offset+size, module) for section, _, offset, size, _, module, *_
                      in row.iter_unpack(raw[4:len(raw)-(len(raw)-4) % row.size]) if 0 < section < count and size)

    def rva(self, section, offset):
        return self.sections[section]+offset if 0 < section < len(self.sections) else None

    def module(self, number):
        if number not in self.modules:
            self.modules[number] = Module(self, self.rows[number])
        return self.modules[number]

    def line(self, rva):
        i = bisect_right(self.starts, rva)-1
        if i < 0 or rva >= self.contributions[i][1]:
            return "?"
        module = self.module(self.contributions[i][2])
        found = module.line(rva)
        if not found:
            return "?"
        name = u32(module.data, found[1])[0]
        if name not in self.files:
            self.files[name] = re.split(r"[/\\]", cstring(self.names, name).decode("latin-1"))[-1].lower()
        return f"{self.files[name]}:{found[0]}"

    def hashed(self, stream, at):
        """Where the symbol records are that a hash table names: the stream of records can have others too."""
        table = self.file.stream(stream)
        size = u32(table, at+8)[0] if len(table) >= at+16 else 0
        return [offset-1 for offset, _ in struct.iter_unpack("<II", table[at+16:at+16+size])]

    def symbols(self):
        """The names of the functions with size and line, and of the public symbols that are not hidden."""
        functions, taken = set(), set()
        for number in range(len(self.rows)):
            for name, size, section, offset in self.module(number).procedures():
                if b"@" not in name and (rva := self.rva(section, offset)) is not None:
                    functions.add(f"{name[:NAME_LIMIT].decode('latin-1')} {size} {self.line(rva)}")
                    taken.add(rva)
        records = self.file.stream(self.records)
        for at in self.hashed(self.globals, 0):
            if u16(records, at+2)[0] in (S_LDATA32, S_GDATA32):
                offset, section = struct.unpack_from("<IH", records, at+8)
                taken.add(self.rva(section, offset))
        taken.add(None)
        publics = set()
        for at in self.hashed(self.publics, 28):
            offset, section = struct.unpack_from("<IH", records, at+8)
            if u16(records, at+2)[0] == S_PUB32 and self.rva(section, offset) not in taken:
                publics.add(cstring(records, at+14)[:NAME_LIMIT].decode("latin-1"))
        return functions, publics


def identity(at):
    """The GUID and age by which an image names its PDB."""
    rva, size = at.pe.directory(pe_verify.DEBUG)
    for row in range(rva, rva+size-27, 28):
        kind, length, place = struct.unpack("<12xIII4x", at.read(row, 28))
        if kind == 2 and (data := at.read(place, length))[:4] == b"RSDS":
            return data[4:20], u32(data, 20)[0]
    return None


def debugger(path, pdb):
    """What facts.debugger() returns on Windows, or {"error": ...} if the PDB is not the image's or can't be read."""
    try:
        at = pe_verify.Checker(pe_verify.Image(Path(path).read_bytes()))
        read = Pdb(pdb)
        if identity(at) != (read.guid, read.age):
            return {"error": "the PDB is not the image's"}
        backtrace = {}
        for name, rva in facts.export_places(at).items():
            section = at.section_of(rva)
            if section and section["flags"] & pe_verify.EXECUTE:
                backtrace[name] = "?" if read.fastlink else read.line(rva)
        # The PDB of /DEBUG:FASTLINK only says where the objects are, and dbghelp nothing.
        functions, publics = ((), ()) if read.fastlink else read.symbols()
        return {"functions": sorted(functions), "publics": sorted(publics), "backtrace": backtrace}
    except (Broken, pe_verify.NotPE, OSError, struct.error, LookupError, ValueError, TypeError) as error:
        return {"error": f"{type(error).__name__}: {error}"}
