"""What an image, an import library or a PDB promises, without addresses.

Two linkers place things differently, so this reads only what must agree:
names, ordinals, flags, resources, the unwind and thread-local tables, and what a
debugger finds for each function.
"""

import ctypes
import hashlib
from pathlib import Path
import re
import struct
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
import pe_verify
from pe_verify import DEBUG, DELAY_IMPORT, DLL, EXCEPTION, EXECUTE, EXPORT, IMPORT, LOAD_CONFIG, RESOURCE, TLS

LARGE_ADDRESS_AWARE, RELOCS_STRIPPED = 0x20, 1
MANIFEST = 24


def text(raw):
    return None if raw is None else raw.decode("latin-1")


def digest(data):
    return hashlib.sha256(data).hexdigest()[:16]


def rich(data):
    """Whether the file has the Rich header, which every image from link.exe has and no other linker writes."""
    if len(data) < 0x40 or data[:2] != b"MZ":
        return False
    return b"Rich" in data[0x40:struct.unpack_from("<I", data, 0x3C)[0]]


def imports(at):
    pe, found = at.pe, []
    rva, size = pe.directory(IMPORT)
    while size and any(row := struct.unpack("<5I", at.read(rva, 20))):
        found += thunks(at, text(at.cstring(row[3])), row[0] or row[4])
        rva += 20
    return sorted(found)


def delayed(at):
    pe, found = at.pe, []
    rva, size = pe.directory(DELAY_IMPORT)
    while size and any(row := struct.unpack("<8I", at.read(rva, 32))):
        found += thunks(at, text(at.cstring(row[1])), row[4])
        rva += 32
    return sorted(found)


def thunks(at, library, rva):
    found, flag = [], 1 << 8*at.pe.ptr-1
    while entry := at.pointer(rva):
        name = f"#{entry & 0xFFFF}" if entry & flag else text(at.cstring(entry+2))
        found.append(f"{library.lower()}!{name}")
        rva += at.pe.ptr
    return found


def exports(at):
    rva, size = at.pe.directory(EXPORT)
    if not size:
        return {}
    row = struct.unpack("<IIHHIIIIIII", at.read(rva, 40))
    name, base, count, named, functions, names, ordinals = row[4:]
    found, known = {"(library)": text(at.cstring(name))}, {}
    for i in range(named):
        index = struct.unpack("<H", at.read(ordinals+2*i, 2))[0]
        known.setdefault(index, []).append(text(at.cstring(at.u32(names+4*i))))
    for i in range(count):
        if target := at.u32(functions+4*i):
            section = at.section_of(target)
            kind = ("to "+text(at.cstring(target)) if rva <= target < rva+size
                    else "code" if section and section["flags"] & EXECUTE else "data")
            for one in known.get(i, [f"#{base+i}"]):
                found[one] = f"{base+i} {kind}"
    return found


def export_places(at):
    rva, size = at.pe.directory(EXPORT)
    if not size:
        return {}
    named, functions, names, ordinals = struct.unpack("<4I", at.read(rva+24, 16))
    return {text(at.cstring(at.u32(names+4*i))): at.u32(functions+4*struct.unpack("<H", at.read(ordinals+2*i, 2))[0])
            for i in range(named)}


def resources(at):
    top, size = at.pe.directory(RESOURCE)
    found = {}

    def key(value):
        if value >> 31:
            start = top+(value & 0x7FFFFFFF)
            return at.read(start+2, 2*struct.unpack("<H", at.read(start, 2))[0]).decode("utf-16-le")
        return str(value)

    def walk(rva, path):
        named, numbered = struct.unpack("<HH", at.read(rva+12, 4))
        for i in range(named+numbered):
            name, child = struct.unpack("<II", at.read(rva+16+8*i, 8))
            if child >> 31:
                walk(top+(child & 0x7FFFFFFF), [*path, key(name)])
                continue
            where, length = struct.unpack("<II", at.read(top+child, 8))
            data = at.read(where, length) if length else b""
            if data is None:
                found["/".join([*path, key(name)])] = f"{length} bytes outside the image"
            elif path[0] == str(MANIFEST):
                found["/".join([*path, key(name)])] = manifest(data)
            else:
                found["/".join([*path, key(name)])] = f"{length} {digest(data)}"
    if size:
        walk(top, [])
    return found


def manifest(data):
    """The elements of a manifest: linkers and mt.exe differ in spaces, prefixes and quotes."""
    import xml.etree.ElementTree as tree
    if re.search(rb"<!(DOCTYPE|ENTITY)", data):
        return "not read: it has a document type"
    if not data:
        return "empty"
    try:
        root = tree.fromstring(data.rstrip(b"\0").lstrip(b"\xef\xbb\xbf"))
    except tree.ParseError as error:
        return f"broken: {error}"
    rows = []

    def walk(element, path):
        here = f"{path}/{element.tag.rsplit('}')[-1]}"
        inner = (element.text or "").strip()
        rows.append(f"{here} {sorted(element.attrib.items())} {inner}")
        for child in element:
            walk(child, here)
    walk(root, "")
    return sorted(rows)


def load_config(at):
    pe, (rva, size) = at.pe, at.pe.directory(LOAD_CONFIG)
    if not size:
        return None
    length, wide = at.u32(rva), pe.is64

    def field(offset, width):
        return int.from_bytes(at.read(rva+offset, width), "little") if offset+width <= length else 0
    names = ({"cookie": (0x58, 8), "guard functions": (0x88, 8), "guard flags": (0x90, 4)} if wide else
             {"cookie": (0x3C, 4), "safe handlers": (0x44, 4), "guard functions": (0x54, 4), "guard flags": (0x58, 4)})
    found = {name: field(*where) for name, where in names.items()}
    found["cookie"] = bool(found["cookie"])
    return {"size": length, **found}


def image(path):
    data = Path(path).read_bytes()
    pe = pe_verify.Image(data)
    at = pe_verify.Checker(pe)
    o = pe.optional_at
    found = {
        "machine": hex(pe.machine),
        "flags": hex(pe.characteristics & (DLL | LARGE_ADDRESS_AWARE | RELOCS_STRIPPED)),
        "loader flags": hex(pe.dll_characteristics),
        "subsystem": [pe.subsystem, *struct.unpack_from("<HH", data, o+48)],
        "system version": list(struct.unpack_from("<HH", data, o+40)),
        "image version": list(struct.unpack_from("<HH", data, o+44)),
        "base": hex(pe.image_base),
        "alignment": [pe.section_alignment, pe.file_alignment],
        "stack and heap": list(struct.unpack_from("<4Q" if pe.is64 else "<4I", data, o+72)),
        "entry": bool(pe.entry),
        "checksum": bool(pe.checksum),
        "imports": imports(at),
        "delayed imports": delayed(at),
        "exports": exports(at),
        "resources": resources(at),
        "load configuration": load_config(at),
        # .edata, .idata and others are parts of .rdata with some linkers.
        "sections": {s["name"]: hex(s["flags"] & 0xF2000000) for s in pe.sections},
    }
    rva, size = pe.directory(TLS)
    if size:
        start, end, _, callbacks = (at.pointer(rva+i*pe.ptr) for i in range(4))
        rows = at.thunks(callbacks-pe.image_base, "") if callbacks else []
        found["thread-local"] = [end-start, len(rows)]
    rva, size = pe.directory(EXCEPTION)
    found["unwind rows"] = size // (12 if pe.machine == pe_verify.AMD64 else 8)
    rva, size = pe.directory(DEBUG)
    kinds = [struct.unpack("<I", at.read(rva+28*i+12, 4))[0] for i in range(size//28)] if size else []
    found["debug"] = sorted(kinds)
    found["bytes"] = len(data)
    return found


def broken(path):
    """What the rules for every image say is wrong with this one."""
    return [": ".join(problem) for problem in pe_verify.check(path) or []]


def import_library(path):
    """The names that an import library offers, each with its DLL, kind and name type."""
    data = Path(path).read_bytes()
    if not data.startswith(b"!<arch>\n"):
        return None
    found, at = [], 8
    while at+60 <= len(data):
        size = int(data[at+48:at+58])
        member = data[at+60:at+60+size]
        if member[:4] == b"\0\0\xff\xff" and struct.unpack_from("<H", member, 4)[0] == 0:
            machine, _, _, hint, kind = struct.unpack_from("<HIIHH", member, 6)
            names = member[20:].split(b"\0")
            how = kind >> 2 & 7
            found.append(" ".join([text(names[0]), text(names[1]).lower(), hex(machine), ["code", "data", "const"][kind & 3],
                                   f"#{hint}" if how == 0 else ["", "name", "noprefix", "undecorate", "as"][how],
                                   text(names[2]) if how == 4 else ""]).strip())
        at += 60+size+size % 2
    return sorted(found) or None


class _Symbol(ctypes.Structure):
    _fields_ = [("SizeOfStruct", ctypes.c_uint32), ("TypeIndex", ctypes.c_uint32), ("Reserved", ctypes.c_uint64*2),
                ("Index", ctypes.c_uint32), ("Size", ctypes.c_uint32), ("ModBase", ctypes.c_uint64),
                ("Flags", ctypes.c_uint32), ("Value", ctypes.c_uint64), ("Address", ctypes.c_uint64),
                ("Register", ctypes.c_uint32), ("Scope", ctypes.c_uint32), ("Tag", ctypes.c_uint32),
                ("NameLen", ctypes.c_uint32), ("MaxNameLen", ctypes.c_uint32), ("Name", ctypes.c_char*1)]


class _Line(ctypes.Structure):
    _fields_ = [("SizeOfStruct", ctypes.c_uint32), ("Key", ctypes.c_void_p), ("LineNumber", ctypes.c_uint32),
                ("FileName", ctypes.c_char_p), ("Address", ctypes.c_uint64)]


class _Module(ctypes.Structure):
    """The start of IMAGEHLP_MODULEW64. dbghelp fills as much as SizeOfStruct says, if it is the size of some version."""
    _fields_ = [("SizeOfStruct", ctypes.c_uint32), ("BaseOfImage", ctypes.c_uint64), ("ImageSize", ctypes.c_uint32),
                ("TimeDateStamp", ctypes.c_uint32), ("CheckSum", ctypes.c_uint32), ("NumSyms", ctypes.c_uint32), ("SymType", ctypes.c_uint32),
                ("ModuleName", ctypes.c_uint16*32), ("ImageName", ctypes.c_uint16*256), ("LoadedImageName", ctypes.c_uint16*256),
                ("LoadedPdbName", ctypes.c_uint16*256), ("CVSig", ctypes.c_uint32), ("CVData", ctypes.c_uint16*780),
                ("PdbSig", ctypes.c_uint32), ("PdbSig70", ctypes.c_uint8*16), ("PdbAge", ctypes.c_uint32), ("PdbUnmatched", ctypes.c_int32),
                ("DbgUnmatched", ctypes.c_int32), ("LineNumbers", ctypes.c_int32), ("GlobalSymbols", ctypes.c_int32),
                ("TypeInfo", ctypes.c_int32), ("SourceIndexed", ctypes.c_int32), ("Publics", ctypes.c_int32),
                ("MachineType", ctypes.c_uint32), ("Reserved", ctypes.c_uint32)]


SYMBOL_TYPES = ["none", "COFF", "CodeView", "PDB", "exports", "deferred", "SYM", "DIA", "virtual"]


def _not_loaded(help_, process, base, code):
    """What dbghelp loaded for a module instead of its PDB, or None if it is a PDB. `code` is the error that loading it left."""
    info = _Module(SizeOfStruct=ctypes.sizeof(_Module))
    if not help_.SymGetModuleInfoW64(process, base, ctypes.byref(info)):
        return f"SymGetModuleInfo {ctypes.get_last_error()}, SymLoadModuleEx left {code}"
    kind, name = SYMBOL_TYPES[info.SymType] if info.SymType < len(SYMBOL_TYPES) else info.SymType, bytes(info.LoadedPdbName).decode("utf-16-le").split("\0")[0]
    if kind == "PDB" and not info.PdbUnmatched:
        return None
    return f"dbghelp did not load the PDB: symbols {kind}, PDB {name!r}, unmatched {info.PdbUnmatched}, SymLoadModuleEx left error {code}"


def debugger(path, pdb):
    """What dbghelp.dll, which Windows debuggers use, says of each function: its size, file and line.

    None off Windows, and an "error" if it did not load the PDB. Exports are looked up by address, as a backtrace is.
    """
    if sys.platform != "win32":
        return None
    path, pdb = Path(path).resolve(), Path(pdb).resolve()
    help_ = ctypes.WinDLL("dbghelp", use_last_error=True)
    u32, u64, handle = ctypes.c_uint32, ctypes.c_uint64, ctypes.c_void_p
    help_.SymSetOptions.argtypes = [u32]
    help_.SymInitializeW.argtypes = [handle, ctypes.c_wchar_p, ctypes.c_int]
    help_.SymCleanup.argtypes = [handle]
    help_.SymLoadModuleExW.argtypes = [handle, handle, ctypes.c_wchar_p, ctypes.c_wchar_p, u64, u32, handle, u32]
    help_.SymLoadModuleExW.restype = u64
    help_.SymGetModuleInfoW64.argtypes = [handle, u64, ctypes.POINTER(_Module)]
    help_.SymGetLineFromAddr64.argtypes = [handle, u64, ctypes.POINTER(u32), ctypes.POINTER(_Line)]
    help_.SymFromAddr.argtypes = [handle, u64, ctypes.POINTER(u64), handle]
    visit = ctypes.WINFUNCTYPE(ctypes.c_int, ctypes.POINTER(_Symbol), u32, handle)
    help_.SymEnumSymbols.argtypes = [handle, u64, ctypes.c_char_p, visit, handle]
    process = handle(0x1234)
    # Exact symbols (no fallback to exports), decorated names, lines.
    help_.SymSetOptions(0x10 | 0x400)
    if not help_.SymInitializeW(process, str(pdb.parent), 0):
        return {"error": f"SymInitialize {ctypes.get_last_error()}"}
    try:
        ctypes.set_last_error(0)
        base = help_.SymLoadModuleExW(process, None, str(path), None, 0x10000000, 0, None, 0)
        code = ctypes.get_last_error()
        if not base:
            return {"error": f"SymLoadModuleEx {code}"}
        # Without its PDB a module has no functions, whatever the reason.
        if problem := _not_loaded(help_, process, base, code):
            return {"error": problem}

        def line(address):
            row, off = _Line(SizeOfStruct=ctypes.sizeof(_Line)), u32()
            if not help_.SymGetLineFromAddr64(process, address, ctypes.byref(off), ctypes.byref(row)):
                return "?"
            return f"{re.split(rb'[/\\]', row.FileName)[-1].decode('latin-1').lower()}:{row.LineNumber}"
        functions, publics = set(), set()

        def one(symbol, _size, _context):
            s = symbol.contents
            name = ctypes.string_at(ctypes.addressof(s)+_Symbol.Name.offset).decode("latin-1")
            if s.Tag == 5 and s.Address > base:  # Else its code was discarded, which link.exe and LLD list at 0000:0000.
                functions.add(f"{name} {s.Size} {line(s.Address)}")
            elif s.Tag == 10:
                publics.add(name)
            return 1
        help_.SymEnumSymbols(process, base, b"*", visit(one), None)
        at = pe_verify.Checker(pe_verify.Image(path.read_bytes()))
        backtrace = {}
        for name, rva in export_places(at).items():
            section = at.section_of(rva)
            if section and section["flags"] & EXECUTE:
                backtrace[name] = line(base+rva)
        return {"functions": sorted(functions), "publics": sorted(publics), "backtrace": backtrace}
    finally:
        help_.SymCleanup(process)


# Differences that are choices, not promises: section names and the size of the
# load configuration follow each linker's layout, the debug entries its build id.
LAYOUT = {"bytes", "sections", "debug", "unwind rows", "checksum"}


def without_own_names(seen):
    """The facts without the names that each linker gives its own code and tables, such as __imp_load_f and __imp___load_f."""
    own = re.compile("IMPORT_DESCRIPTOR|NULL_THUNK_DATA|^__volatile_metadata$|^__(hmod__|imp_load_|imp___load_|sz_|tailMerge_)").search
    key = "debugger's publics"
    return {**seen, key: [name for name in seen[key] if not own(name)]} if seen.get(key) else seen


def settle(reference, other):
    """The reference without differences that are understood and harmless: see clanker-docs/vcpkg-corpus.md."""
    reference = dict(reference)
    # Only an incremental link of link.exe keeps the imports in a section of their own.
    incremental = ".idata" in reference.get("sections", {})
    if "thread-local" in reference and "thread-local" in other:
        # The order of thread-locals moves their padding, and an incremental link leaves room between them.
        size, callbacks = reference["thread-local"]
        if 0 < size-other["thread-local"][0] < (float("inf") if incremental else 64):
            reference["thread-local"] = [other["thread-local"][0], callbacks]
    if "import library" in reference:
        theirs = other.get("import library") or []
        named, exported = {row.rsplit(" ", 1)[0]: row for row in theirs}, other.get("exports")

        def same(row):
            what, how = row.rsplit(" ", 1)
            # Bald alone marks exported variables as such: naming one without dllimport would read its thunk.
            as_data = what.replace(" code", " data")
            if as_data in named and (exported is None or exported.get(row.split()[1], "").endswith(" data")):
                what = as_data
            # link.exe's library imports by number what a .def file numbers. By name is as good.
            return named.get(what, row) if how.startswith("#") or f"{what} {how}" in theirs else row
        rows = map(same, reference["import library"] or [])
        # A precompiled header's symbol, which nobody imports: Bald's library has only the exported name, `__`.
        reference["import library"] = sorted(re.sub(r"\b__@@_PchSym_\S+ (.*) undecorate$", r"__ \1 name", row) for row in rows)
    if "subsystem" in reference and int(reference["flags"], 16) & DLL and other.get("subsystem"):
        # link.exe calls a DLL with a function `main` a console program. Nothing reads that of a DLL.
        reference["subsystem"] = [other["subsystem"][0], *reference["subsystem"][1:]]
    if "imports" in reference and "imports" in other:
        # So an image that uses such a library has as many imports of that DLL, by name.
        dll = lambda rows: sorted(row.split("!")[0] for row in rows)
        numbered = [row for row in reference["imports"] if "!#" in row and row not in other["imports"]]
        named_there = [row for row in other["imports"] if row not in reference["imports"]]
        if numbered and dll(numbered) == dll(named_there):
            reference["imports"] = other["imports"]
    if reference.get("system version") == [6, 2] and other.get("system version") == [6, 0]:
        # The default of link.exe for ARM64. LLD's is that of the other machines, as is Bald's.
        reference["system version"] = [6, 0]
        reference["subsystem"] = [reference["subsystem"][0], 6, 0]
    ours, theirs = reference.get("load configuration") or {}, other.get("load configuration") or {}
    if theirs and not ours and ".text" not in reference.get("sections", {".text": 0}):
        # Bald and LLD take the C runtime's even for a DLL without code.
        reference["load configuration"] = ours = theirs
    if 0 < ours.get("safe handlers", 0) < theirs.get("safe handlers", 0):
        # The others fold more equal handlers of x86's C++ exceptions. Too few would be a fault.
        reference["load configuration"] = {**ours, "safe handlers": theirs["safe handlers"]}
    if "debugger's publics" in reference:
        # link.exe leaves out the C runtime's second names of a place: memcpy_$fo$, memcpy_avx_ermsb_Intel.
        have = set(reference["debugger's publics"])
        second = [n for n in other.get("debugger's publics") or [] if n not in have and re.search(r"_\$fo(_default)?\$$|^mem\w+_(Intel|amd)$", n)]
        reference["debugger's publics"] = sorted([*reference["debugger's publics"], *second])
    if "debugger's backtrace" in reference:
        # Exports of an incremental image are jumps, which have no lines.
        theirs = other.get("debugger's backtrace") or {}
        # And each linker keeps the lines of another of the equal functions that it folds together.
        sizes = {}
        for row in (*reference.get("debugger's functions", ()), *other.get("debugger's functions", ())):
            _, size, line = row.rsplit(" ", 2)
            sizes.setdefault(line, set()).add(size)
        reference["debugger's backtrace"] = {
            k: theirs.get(k, v) if v == "?" or sizes.get(v, set()) & sizes.get(theirs.get(k), set()) else v
            for k, v in reference["debugger's backtrace"].items()}
    if "debugger's functions" in reference and "debugger's functions" in other:
        # Of equal functions folded together, overloads say, each linker keeps the lines of another,
        # and of the C runtime's functions that do nothing another copy.
        def start(row):
            return row.rpartition(" ")[0]
        idle = re.compile(r"_guard_\w+_nop ").match
        ours, theirs = set(reference["debugger's functions"]), set(other["debugger's functions"])
        spare = {start(row): row for row in theirs-ours if not row.endswith("?")}
        reference["debugger's functions"] = sorted(
            {row if row in theirs or row.endswith("?") else spare.get(start(row), row) for row in ours if not idle(row)}
            | {row for row in theirs if idle(row)})
    if "resources" in reference:
        # CMake gives an incremental link an empty manifest and then links again. link.exe leaves the empty one out.
        reference["resources"] = {**{k: v for k, v in other["resources"].items() if v == "empty"}, **reference["resources"]}
    return reference


def rebuilt(seen):
    """Facts of a file for a comparison with another build's.

    The compiler names lambdas and unnamed namespaces after the source's path, which orders exports too."""
    def plain(name):
        return re.sub(r"<lambda_[0-9a-f]{32}>", "<lambda>", re.sub(r"\?A0x[0-9a-f]{8}@", "?A0x@", name))
    seen = dict(seen)
    for what in ("imports", "delayed imports", "import library"):
        if seen.get(what):
            seen[what] = sorted(map(plain, seen[what]))
    # Here LLD gives no third opinion, as it does on each link, so only whether there is a table counts.
    if load := seen.get("load configuration"):
        seen["load configuration"] = {k: bool(v) if k.startswith("guard ") else v for k, v in load.items()}
    if seen.get("resources"):
        # D-Bus writes the time of the build into its version resource, whose type is 16.
        seen["resources"] = {k: v.split()[0] if k.startswith("16/") else v for k, v in seen["resources"].items()}
    if any(plain(name) != name for name in seen.get("exports", {})):
        seen["exports"] = sorted(f"{plain(name)} {where.split(' ', 1)[-1]}" for name, where in seen["exports"].items())
    return seen


def difference(reference, other, limit=8):
    """Each fact that differs, as `name: ...` lines."""
    reference, other = without_own_names(reference), without_own_names(other)
    found, reference = [], settle(reference, other)
    for name in reference:
        a, b = reference[name], other.get(name)
        if a == b or a is None and b is None:
            continue
        if isinstance(a, dict) and isinstance(b, dict):
            rows = [f"{k}: {a.get(k)!r} -> {b.get(k)!r}" for k in sorted({*a, *b}) if a.get(k) != b.get(k)]
        elif isinstance(a, list) and isinstance(b, list) and all(isinstance(x, str) for x in [*a, *b]):
            rows = [f"- {x}" for x in sorted({*a}-{*b})]+[f"+ {x}" for x in sorted({*b}-{*a})]
            if not rows:
                rows = [f"{len(a)} -> {len(b)} rows, of the same names"]
        else:
            rows = [f"{a!r} -> {b!r}"]
        found.append({"what": name, "count": len(rows), "rows": [r[:300] for r in (rows if limit > len(rows) else rows[:limit])]})
    return found
