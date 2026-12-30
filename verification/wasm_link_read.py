#!/usr/bin/env python3
"""Compare the Lean reader of WebAssembly files with LLVM.

Every object in wasi-libc, Clang's runtime libraries and Rust's wasm32
libraries is compared with llvm-readobj, and generated objects and linked
modules in full with obj2yaml. Damaged files must be rejected, or read as
LLVM reads them.

Also, what the proofs about Bald's parser say of symbols and relocations has to
hold for the same objects (`WasmLinkParseMain`).
"""

import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import os
from pathlib import Path
import random
import re
import shutil
import subprocess
import sys
import tempfile

import yaml

ROOT = Path(__file__).resolve().parent.parent
KINDS = {name: i for i, name in enumerate("""FUNCTION_INDEX_LEB TABLE_INDEX_SLEB TABLE_INDEX_I32
    MEMORY_ADDR_LEB MEMORY_ADDR_SLEB MEMORY_ADDR_I32 TYPE_INDEX_LEB GLOBAL_INDEX_LEB FUNCTION_OFFSET_I32
    SECTION_OFFSET_I32 TAG_INDEX_LEB MEMORY_ADDR_REL_SLEB TABLE_INDEX_REL_SLEB GLOBAL_INDEX_I32
    MEMORY_ADDR_LEB64 MEMORY_ADDR_SLEB64 MEMORY_ADDR_I64 MEMORY_ADDR_REL_SLEB64 TABLE_INDEX_SLEB64
    TABLE_INDEX_I64 TABLE_NUMBER_LEB MEMORY_ADDR_TLS_SLEB FUNCTION_OFFSET_I64 MEMORY_ADDR_LOCREL_I32
    TABLE_INDEX_REL_SLEB64 MEMORY_ADDR_TLS_SLEB64 FUNCTION_INDEX_I32
    MEMORY_ADDR_LOCREL_I64""".split())}
SYMBOL_FLAGS = {"BINDING_WEAK": 1, "BINDING_LOCAL": 2, "VISIBILITY_HIDDEN": 4, "UNDEFINED": 0x10,
                "EXPORTED": 0x20, "EXPLICIT_NAME": 0x40, "NO_STRIP": 0x80, "TLS": 0x100, "ABSOLUTE": 0x200}
SEGMENT_FLAGS = {"STRINGS": 1, "TLS": 2, "RETAIN": 4}


def uleb(value):
    out = bytearray()
    while value >= 128:
        out.append(value % 128 + 128)
        value //= 128
    return bytes(out + bytes([value]))


def sleb(value):
    out = bytearray()
    while not -64 <= value < 64:
        out.append(value % 128 + 128)
        value >>= 7
    return bytes(out + bytes([value % 128]))


def read_uleb(data, at):
    value = shift = 0
    while True:
        byte = data[at]
        value |= (byte & 127) << shift
        shift += 7
        at += 1
        if byte < 128:
            return value, at


def run(command, **kwargs):
    result = subprocess.run([str(c) for c in command], capture_output=True, **kwargs)
    if result.returncode:
        raise RuntimeError(f"{' '.join(map(str, command[:6]))}: {result.stderr.decode(errors='replace')[-6000:]}")
    return result.stdout


def lean(reader, paths, *flags):
    """What the Lean reader says about each file, as rows."""
    result = dict(lean_list(reader, paths, *flags))
    assert len(result) == len(paths)
    return result


def lean_list(reader, paths, *flags):
    """The same in the order printed, with an archive before its members.
    Its names give one character for each byte."""
    result = []
    for line in run([reader, *flags, *paths]).decode().split("\n")[:-1]:
        parts = line.split("\t")
        if parts[0] == "file":
            rows = []
            result.append((parts[1], rows))
        else:
            rows.append(parts)
    return result


def differ(path, what, ours, theirs):
    if ours != theirs:
        for a, b in zip([*ours, None], [*theirs, None]):
            if a != b:
                raise AssertionError(f"{path}: {what}\n  Lean: {a}\n  Expected: {b}")


# Comparison with llvm-readobj.

def readobj(tool, paths):
    """The sections, symbols and relocations that llvm-readobj prints."""
    files, part = {}, None
    for line in run([tool, "--sections", "--symbols", "--relocations", *paths]).decode("latin-1").split("\n"):
        text = line.strip()
        depth = len(line) - len(line.lstrip())
        if line.startswith("File: "):
            sections, symbols, relocs = files[text[6:]] = [], [], []
        elif line in ("Sections [", "Relocations [", "Symbols ["):
            part = text[:-2]
        elif depth == 2 and text.endswith("{"):
            if part == "Relocations":
                number = int(re.match(r"Section \((\d+)\)", text)[1]) - 1  # Counted from one.
            else:
                item = {}
                (sections if part == "Sections" else symbols).append(item)
        elif part == "Relocations" and depth == 4:
            offset, kind, rest = text.split(" ", 2)
            relocs.append((number, int(offset, 16), KINDS[kind[7:]], rest))
        elif part != "Relocations" and depth == 4 and ":" in text:
            key, _, value = text.partition(":")
            item[key] = value[1:]
        elif part == "Symbols" and text.startswith("Flags [ ("):
            item["Flags"] = int(text[9:-1], 16)
    return files


def item_starts(data, section, active):
    """The start of each function body or data segment in its section."""
    at = base = int(section["Offset"])
    count, at = read_uleb(data, at)
    starts = []
    for _ in range(count):
        if active:
            mode, at = read_uleb(data, at)
            assert mode in (0, 1)
            if mode == 0:
                assert data[at] in (0x41, 0x42)
                _, at = read_uleb(data, at + 1)
                assert data[at] == 0x0b
                at += 1
        size, at = read_uleb(data, at)
        starts.append(at - base)
        at += size
    assert at == base + int(section["Size"])
    return starts


def check_readobj(path, rows, theirs, full=False):
    """`full` says that the rows give contents in hexadecimal, not sizes."""
    sections, symbols, relocs = theirs
    data = Path(path).read_bytes()
    kind = [s["Type"].split()[0] for s in sections]
    customs = [i for i, k in enumerate(kind) if k == "CUSTOM"]
    differ(path, "custom sections", [
        (r[1], len(r[2])//2 if full else int(r[2])) for r in rows if r[0] == "custom"],
           [(sections[i]["Name"], int(sections[i]["Size"])) for i in customs])

    imports = [r for r in rows if r[0] == "import"]
    ours = []
    for _, space, flags, name, definition, source in (r for r in rows if r[0] == "symbol"):
        shown = {"Name": name, "Type": space, "Flags": int(flags)}
        where, *numbers = definition.split()
        numbers = [int(n) for n in numbers]
        if where == "index":
            shown["ElementIndex"] = numbers[0]
        elif where == "custom":
            shown["ElementIndex"] = customs[numbers[0]]
        elif where == "data":
            shown["Segment"], shown["Offset"], shown["Size"] = numbers
        elif where == "undefined" and source != "-":
            entry = imports[int(source)]
            assert entry[3] == space
            shown["ImportModule"] = entry[1]
            shown["ElementIndex"] = sum(r[3] == space for r in imports[:int(source)])
            if int(flags) & 0x40:
                shown["ImportName"] = entry[2]
        ours.append(shown)
    differ(path, "symbols", ours, [
        {k: v.split()[0] if k == "Type" else v if k in ("Name", "Flags") or k.startswith("Import")
         else int(v, 16) for k, v in s.items()} for s in symbols])

    places = {"custom-field": [(i, 0) for i in customs]}
    for what, name in ("code-field", "CODE"), ("data-field", "DATA"):
        if name in kind:
            number = kind.index(name)
            places[what] = [(number, s) for s in item_starts(data, sections[number], name == "DATA")]
    names = [s["Name"] for s in ours]
    fields = []
    for what, item, offset, number, index, addend, _ in (r for r in rows if r[0].endswith("-field")):
        section, start = places[what][int(item)]
        # LLVM prints the number of a symbol without a name.
        target = index if number == "6" else names[int(index)] or index
        if int(number) in (3, 4, 5, 8, 9, 11, 14, 15, 16, 17, 21, 22, 23, 25):
            target += f" {addend}"
        fields.append((section, start + int(offset), int(number), target))
    differ(path, "relocations", fields, sorted(relocs, key=lambda r: (kind[r[0]] == "CUSTOM", r[0])))
    return len(symbols), len(relocs)


# Comparison with obj2yaml.

def expression(e):
    if e.get("Extended"):
        return str(e["Body"])
    opcode, value = e["Opcode"], e.get("Value", e.get("Index"))
    if opcode in ("I32_CONST", "I64_CONST"):
        return ({"I32_CONST": b"\x41", "I64_CONST": b"\x42"}[opcode] + sleb(int(value)) + b"\x0b").hex().upper()
    if opcode == "GLOBAL_GET":
        return (b"\x23" + uleb(int(value)) + b"\x0b").hex().upper()
    if opcode in ("F32_CONST", "F64_CONST"):
        size = 4 if opcode == "F32_CONST" else 8
        return (bytes([0x43 if size == 4 else 0x44]) + int(value).to_bytes(size, "little") + b"\x0b").hex().upper()
    raise AssertionError(e)


def limits(l):
    flags = l.get("Flags", [])
    return (f"{int(l['Minimum'], 0)} {int(l['Maximum'], 0) if 'HAS_MAX' in flags else '-'} "
            f"{str('IS_SHARED' in flags).lower()} {str('IS_64' in flags).lower()} -")


def table(t):
    return f"{t['ElemType']} {limits(t['Limits'])}"


def function(f):
    names = {"I32": 0x7f, "I64": 0x7e, "F32": 0x7d, "F64": 0x7c, "V128": 0x7b, "FUNCREF": 0x70,
             "EXTERNREF": 0x6f, "EXNREF": 0x69}
    local = uleb(len(f["Locals"])) + b"".join(
        uleb(int(l["Count"])) + bytes([names[l["Type"]]]) for l in f["Locals"])
    return local.hex().upper() + f["Body"]


def from_yaml(document):
    """The rows that the Lean reader should print."""
    sections = document["Sections"]
    by_type = {s["Type"]: s for s in sections if s["Type"] != "CUSTOM"}
    customs = [i for i, s in enumerate(sections) if s["Type"] == "CUSTOM"]
    rows = []
    items = lambda kind, key: by_type.get(kind, {}).get(key) or []
    flags = lambda names, known: str(sum(known[n] for n in names or []))
    for t in items("TYPE", "Signatures"):
        rows.append(["type", ",".join(t["ParamTypes"]), ",".join(t["ReturnTypes"])])
    imports = items("IMPORT", "Imports")
    for i in imports:
        kind = i["Kind"]
        rows.append(["import", i["Module"], i["Field"], kind,
                     str(int(i["SigIndex"])) if kind in ("FUNCTION", "TAG") else
                     table(i["Table"]) if kind == "TABLE" else limits(i["Memory"]) if kind == "MEMORY" else
                     f"{i['GlobalType']} {i['GlobalMutable']}"])
    rows += [["table", table(t)] for t in items("TABLE", "Tables")]
    rows += [["memory", limits(m)] for m in items("MEMORY", "Memories")]
    rows += [["tag", str(t)] for t in items("TAG", "TagTypes")]
    rows += [["global", f"{g['Type']} {g['Mutable']}", expression(g["InitExpr"])] for g in items("GLOBAL", "Globals")]
    rows += [["export", e["Name"], e["Kind"], e["Index"]] for e in items("EXPORT", "Exports")]
    if "START" in by_type:
        rows.append(["start", by_type["START"]["StartFunction"]])
    for e in items("ELEM", "Segments"):
        assert int(e.get("Flags", "0")) in (0, 2)
        rows.append(["element", f"active {e.get('TableNumber', 0)} {expression(e['Offset'])}", "(ref false -16)",
                     " ".join((b"\xd2" + uleb(int(f)) + b"\x0b").hex().upper() for f in e["Functions"])])
    for t, f in zip(items("FUNCTION", "FunctionTypes"), items("CODE", "Functions"), strict=True):
        rows.append(["function", t, function(f)])
    for d in items("DATA", "Segments"):
        rows.append(["data", "passive" if int(d["InitFlags"]) == 1 else
                     f"active {d.get('MemoryIndex', 0)} {expression(d['Offset'])}", d["Content"]])
    rows += [["custom", sections[i]["Name"]] for i in customs]

    linking = next((s for s in sections if s.get("Name") == "linking"), None)
    if linking is not None:
        segments = linking.get("SegmentInfo") or [
            {"Name": "", "Alignment": "0", "Flags": []} for _ in items("DATA", "Segments")]
        # LLD's `-r` leaves out the flag of `.tdata`, and LLVM 13 had none. The name tells as well.
        marks = [int(flags(s["Flags"], SEGMENT_FLAGS)) | 2 * s["Name"].startswith((".tdata", ".tbss")) for s in segments]
        for s in linking.get("SymbolTable", []):
            kind, mask = s["Kind"], int(flags(s["Flags"], SYMBOL_FLAGS))
            position = "-"
            name = s.get("Name", "")
            if kind == "SECTION":
                section = int(s["Section"])
                definition = f"custom {customs.index(section)}"
                name = sections[section]["Name"]
            elif kind == "DATA":
                size, offset = int(s.get("Size", 0)), int(s.get("Offset", 0))
                definition = ("undefined" if mask & 0x10 else f"absolute {offset} {size}" if mask & 0x200
                              else f"data {s.get('Segment', 0)} {offset} {size}")
                if definition.startswith("data") and marks[int(s.get("Segment", 0))] & 2:
                    mask |= 0x100
            elif mask & 0x10:
                definition = "undefined"
                index = int(s[kind.capitalize()])
                position = str([n for n, i in enumerate(imports) if i["Kind"] == kind][index])
            else:
                definition = f"index {s[kind.capitalize()]}"
            rows.append(["symbol", kind, str(mask), name, definition, position])
        rows += [["segment", s["Name"], s["Alignment"], str(m)] for s, m in zip(segments, marks)]
        for c in linking.get("Comdats", []):
            rows.append(["comdat", c["Name"], *(
                f"{e['Kind']} {customs.index(int(e['Index'])) if e['Kind'] == 'SECTION' else e['Index']}"
                for e in c["Entries"])])
        rows += [["init", i["Priority"], i["Symbol"]] for i in linking.get("InitFunctions", [])]
        for s in sections:
            if s.get("Name") == "target_features":
                rows += [["feature", {"USED": "+", "DISALLOWED": "-"}[f["Prefix"]] + f["Name"]] for f in s["Features"]]
    for s in sections:
        if s.get("Name") == "dylink.0":
            rows.append(["dylink", f"{s['MemorySize']} {s['MemoryAlignment']} {s['TableSize']} {s['TableAlignment']}"])
            rows += [["needed", n] for n in s["Needed"]]
            rows += [["dylink-export", e["Name"], flags(e["Flags"], SYMBOL_FLAGS)] for e in s.get("ExportInfo", [])]
            rows += [["dylink-import", i["Module"], i["Field"], flags(i["Flags"], SYMBOL_FLAGS)]
                     for i in s.get("ImportInfo", [])]
            rows += [["runpath", p] for p in s.get("RuntimePath", [])]
    return rows


def check_yaml(tool, path, rows):
    # Every scalar stays a string, so that names like `null` survive.
    document = yaml.load(run([tool, path]), yaml.CBaseLoader)
    theirs = from_yaml(document)
    # It shows relocations with the section that they apply to.
    ours = [r[:2] if r[0] == "custom" else r for r in rows
            if not r[0].endswith("-field") and not (r[0] == "custom" and r[1].startswith("reloc."))]
    differ(path, "contents", ours, theirs)


# The fields that Clang relocates already hold what they refer to.

def check_fields(path, rows):
    """A relocated index in Clang's output is the index of its symbol. This
    shows that offsets lead to the right field in the right item."""
    symbols = [r for r in rows if r[0] == "symbol"]
    imports = [r for r in rows if r[0] == "import"]
    checked = 0
    for r in rows:
        if not r[0].endswith("-field") or int(r[3]) not in (0, 6, 7, 10, 20):
            continue
        field = bytes.fromhex(r[6])
        value, end = read_uleb(field, 0)
        assert end == len(field) == 5, (path, r)
        if r[3] == "6":
            expected = int(r[4])
        else:
            _, kind, flags, _, definition, source = symbols[int(r[4])]
            if r[3] == "7" and kind != "GLOBAL":
                continue  # The field names the GOT import instead.
            if source == "-":
                expected = int(definition.split()[1])
            else:
                expected = sum(i[3] == kind for i in imports[:int(source)])
        assert value == expected, (path, r, value, expected)
        checked += 1
    return checked


def members(path):
    data = path.read_bytes()
    if data[:4] == b"\0asm":
        return [(path.name, data)]
    assert data[:8] == b"!<arch>\n", path
    found, at = [], 8
    while at < len(data):
        name, size = data[at:at + 16].decode().strip(), int(data[at + 48:at + 58])
        if name not in ("/", "//"):
            found.append((f"{path.name}({name})", data[at + 60:at + 60 + size]))
        at += 60 + size + size % 2
    return found


def libraries():
    sysroot = Path(run(["rustc", "--print", "sysroot"], cwd=ROOT).decode().strip())
    wanted = {
        "wasi-libc": [*Path("/usr/lib/wasm32-wasi").glob("*.[ao]")],
        "Clang runtime": [*Path("/usr/lib/llvm-18/lib").glob("clang/18/lib/wasi/*.a"),
                          *Path("/usr/lib/llvm-18/lib/wasm32-wasi").glob("*.a")],
    }
    for target in "wasm32-unknown-unknown", "wasm32-wasip1":
        lib = sysroot / "lib/rustlib" / target / "lib"
        wanted[f"Rust {target}"] = [*lib.glob("*.rlib"), *lib.glob("self-contained/*.[ao]")]
    return wanted


def check_parser(args, paths):
    """Read objects as Bald's parser does, in the words of the proofs about it."""
    result = subprocess.run([args.parser, *paths], capture_output=True, text=True)
    if result.returncode:
        raise AssertionError(f"Bald's parser reads something else:\n{result.stderr[-4000:]}")
    return [int(n) for n in re.findall(r"\d+", result.stdout)]


def check_libraries(args, work, pool):
    """Read each library as a linker does, and its members one by one with LLVM."""
    jobs, seen, small = [], set(), []
    for what, paths in libraries().items():
        if not paths:
            if os.environ.get("CI"):
                raise AssertionError(f"{what} is not installed")
            print(f"skipped {what}, which is not installed")
        for path in paths:
            found = []
            for name, data in members(path):
                file = work / hashlib.sha256(data).hexdigest()[:20]
                # Libraries share many members, which are compared once.
                if file not in seen:
                    seen.add(file)
                    file.write_bytes(data)
                    if len(data) < 20000:
                        small.append(file)
                    found.append((name, file))
                else:
                    found.append((name, None))
            if any(file for _, file in found):
                jobs.append((path, found))
    jobs.sort(key=lambda job: job[0].stat().st_size, reverse=True)

    def check(job):
        path, found = job
        (_, first), *rest = lean_list(args.reader, [path])
        if first and first[0][0] == "error":
            raise AssertionError(first[0][1])
        ours = [(path, first)] if len(found) == 1 and not rest else rest
        assert len(ours) == len(found), path
        theirs = readobj(args.readobj, [file for _, file in found if file])
        totals = [0, 0]
        for (name, rows), (_, file) in zip(ours, found):
            if file:
                symbols, relocs = check_readobj(file, rows, theirs[str(file)])
                totals[0] += symbols
                totals[1] += relocs
        return totals

    totals = list(pool.map(check, jobs))
    print(f"libraries: {len(jobs)} files with {len(seen)} different objects, {sum(t[0] for t in totals)} symbols, "
          f"{sum(t[1] for t in totals)} relocations")
    parsed = list(pool.map(lambda file: check_parser(args, [file]), [path for path, _ in jobs]))
    print("Bald's parser: {} objects, {} symbols, {} relocations".format(*map(sum, zip(*parsed))))
    # The smaller objects cover the same features and are quick to compare in full.
    return small[::12]


SOURCES = {
    "plain.c": """
        extern int outside; int imported(void) __attribute__((import_name("nn"), import_module("mm")));
        __attribute__((export_name("xx"))) int exported(int a) { return imported() + outside + a; }
        int zeros[1000]; static int hidden = 5; int *pointer = &hidden; const char *text = "text";
        __attribute__((weak)) int weak(void) { return 1; }
        extern int absent(void) __attribute__((weak));
        __attribute__((constructor(200))) static void early(void) { hidden++; }
        __attribute__((constructor)) static void late(void) { hidden--; }
        __attribute__((used, section("kept"))) static int kept = 7;
        int (*table[])(int) = {exported, (int (*)(int))weak};
        double many(long long a, float b, double c, int n) { return table[n](a) + b + c + (absent ? absent() : 0); }
        static int local(void) { return zeros[1]; } int (*take(void))(void) { return local; }
        float floats[] = {1.5f, -2}; void *middle = &zeros[500];
    """,
    "tls.c": """
        _Thread_local int mine = 3; extern _Thread_local int theirs; _Thread_local char empty[99];
        int all(int i) { return mine + theirs + empty[i]; }
        int add(int *p) { return __atomic_fetch_add(p, 1, __ATOMIC_SEQ_CST); }
    """,
    "comdat.cc": """
        template <class T> struct V { static int n; static T f(int x) { static const T t[] = {1, 2, 3}; return t[x] + n; } };
        template <class T> int V<T>::n = 4;
        inline int shared() { static int count = V<int>::f(1); return ++count; }
        struct Base { virtual ~Base() {} virtual int f() { return 1; } }; struct Derived : Base { int f() override; };
        int Derived::f() { return V<int>::f(2) + V<char>::f(0) + shared(); }
        Base *make() { return new Derived; }
        extern "C" { __thread int theirs = 4; }
    """,
    "throw.cc": """
        struct S { int n; ~S(); }; int risky(int);
        int catches(int n) { S s{n}; try { return risky(n); } catch (int e) { return e; } catch (...) { throw; } }
    """,
    "asm.s": """
            .globaltype __stack_pointer, i32
            .globaltype counter, i64
            .tabletype references, externref
            .tabletype __indirect_function_table, funcref
            .functype callee (i32, f64) -> (i32, i64)
            .functype refs (externref, funcref) -> (v128)
            .tagtype failure i32, f32
            .export_name refs, outer
            .globl counter
        counter:
            .globl references
        references:
            .globl failure
        failure:
            .globl refs
        refs:
            .functype refs (externref, funcref) -> (v128)
            .local i32, i32, v128, i64
            i32.const 0
            i32.const callee@TBREL
            drop
            local.get 0
            table.set references
            i32.const datum+7
            i32.load datum+4
            drop
            local.get 4
            end_function
            .section .data.datum,"",@
            .p2align 4
            .globl datum
        datum:
            .int32 datum+4
            .int32 refs
            .int32 other-datum
            .size datum, 12
            .section .rodata.str,"S",@
        other:
            .asciz "merge"
            .size other, 6
    """,
}
VARIANTS = {
    "o0": ["-O0"], "o2": ["-O2"], "debug": ["-O1", "-g"], "pic": ["-O1", "-fPIC", "-gsplit-dwarf"],
    "threads": ["-O1", "-pthread", "-mbulk-memory", "-g"], "wide": ["--target=wasm64", "-O1", "-g"],
    "widethreads": ["--target=wasm64", "-O1", "-pthread"],
    "widepic": ["--target=wasm64", "-O1", "-fPIC", "-g"],
    "catch": ["-O1", "-fwasm-exceptions", "-mreference-types", "-mmultivalue"],
    "simd": ["-O3", "-msimd128", "-mtail-call"],
}


def generate(args, work, pool):
    """Objects from Clang, and what linkers make of them."""
    jobs = []
    for source, text in SOURCES.items():
        (work / source).write_text(text)
        for name, flags in VARIANTS.items():
            if source == "asm.s" and name not in ("o0", "wide"):
                continue
            jobs.append((work / source, name, flags, work / f"{source}.{name}.o"))

    def build(job):
        source, _, flags, out = job
        # Relative names keep the objects, and so the damage below, the same in every run.
        run([args.clang, "--target=wasm32", "-fdebug-compilation-dir=.", *flags, "-ffreestanding", "-Wno-unused-command-line-argument",
             *(["-mreference-types", "-mexception-handling", "-msimd128", "-mmultivalue"] if source.suffix == ".s" else []),
             "-c", source.name, "-o", out.name], cwd=work)
        return out

    # Clang 18 has no assembler syntax for one of these on wasm64.
    objects = list(pool.map(build, [j for j in jobs if not (j[0].name == "asm.s" and j[1] == "wide")]))
    of = lambda name: [o for o in objects if o.name.endswith(f".{name}.o") and not o.name.startswith("asm")]

    links = []
    for name in "o0", "o2", "debug", "simd", "threads", "catch", "wide", "widethreads":
        extra = ["-mwasm64"] if name.startswith("wide") else []
        links.append((f"{name}.r.o", ["-r", *extra, *of(name)], False))
        if "threads" in name:
            extra += ["--shared-memory", "--max-memory=1048576"]
        links.append((f"{name}.wasm", ["--no-entry", "--export-dynamic", "--allow-undefined", *extra, *of(name)], True))
    links.append(("asm.r.o", ["-r", *(o for o in objects if o.name.startswith("asm"))], False))
    links.append(("extended.wasm", ["--no-entry", "--export-all", "--allow-undefined", "--extra-features=extended-const",
                                    "--import-memory", "--import-table", "-pie", "--experimental-pic", *of("pic")], True))
    for name, extra in ("pic", []), ("widepic", ["-mwasm64"]):
        links.append((f"lib{name}.so", ["-shared", "--experimental-pic", "--allow-undefined", *extra, *of(name)], False))
        links.append((f"user{name}.so", ["-shared", "--experimental-pic", "--allow-undefined", *extra, of(name)[0],
                                         work / f"LINKER.lib{name}.so"], False))
    inputs, finished = list(objects), []
    for linker in "lld", "bald":
        for out, words, view in links:
            path = work / f"{linker}.{out}"
            words = [str(w).replace("LINKER", linker) for w in words]
            run([getattr(args, linker), *words, "-o", path])
            (finished if view else inputs).append(path)
    return objects, inputs, finished


def check_generated(args, work, pool, sample):
    objects, inputs, finished = generate(args, work, pool)
    read = lean(args.reader, [*inputs, *sample], "--bytes") | lean(args.reader, finished, "--bytes", "--view")
    list(pool.map(lambda path: check_yaml(args.obj2yaml, path, read[path]), read))
    objects_and_partial = [p for p in inputs if p.suffix == ".o"]
    theirs = readobj(args.readobj, objects_and_partial)
    for path in map(str, objects_and_partial):
        check_readobj(path, read[path], theirs[path], full=True)
    check_parser(args, objects_and_partial)
    fields = sum(check_fields(p, read[str(p)]) for p in objects)
    kinds = {int(r[3]) for p in inputs for r in read[str(p)] if r[0].endswith("-field")}
    unseen = " ".join(name for name, number in KINDS.items() if number not in kinds)
    print(f"generated: {len(read)} files, {fields} relocated indices, relocation types not seen: {unseen}")
    return objects


# Damaged files.

def frame(number, payload):
    return bytes([number]) + uleb(len(payload)) + payload


def custom(name, payload):
    return frame(0, uleb(len(name)) + name.encode() + payload)


def text(s):
    return uleb(len(s)) + s.encode()


HEADER = b"\0asm\1\0\0\0"
TYPES = frame(1, b"\1\x60\0\0")
FUNCTIONS = frame(3, b"\1\0")
CODE = frame(10, b"\1\x08\0\x10\x80\x80\x80\x80\0\x0b")


def linking(*parts):
    return custom("linking", b"\2" + b"".join(frame(n, p) for n, p in parts))


F = (8, b"\1" + b"\0\0\0" + text("f"))


def reloc(entry, count=1, section=2):
    return custom("reloc.CODE", uleb(section) + uleb(count) + entry)


GOOD = HEADER + TYPES + FUNCTIONS + CODE + linking(F, (9, text("wasm32"))) + reloc(b"\0\4\0")
BODY = HEADER + TYPES + FUNCTIONS + CODE
DATA = frame(11, b"\1\0\x41\0\x0b\2ab")
BAD = {
    "empty": (b"", "not a WebAssembly"),
    "version": (b"\0asm\2\0\0\0", "not a WebAssembly"),
    "component": (b"\0asm\x0d\0\1\0", "not a WebAssembly"),
    "bitcode": (b"BC\xc0\xde" + bytes(20), "LTO"),
    "no linking": (BODY, "not a relocatable file"),
    "section size": (HEADER + b"\1\x05\1\x60\0\0", "truncated at 2"),
    "section order": (HEADER + FUNCTIONS + TYPES + CODE + linking(F), "misplaced part"),
    "two sections": (HEADER + TYPES + TYPES + FUNCTIONS + CODE + linking(F), "misplaced part"),
    "unknown section": (HEADER + frame(14, b"") + linking(F), "misplaced part among [14]"),
    "bodies": (HEADER + TYPES + CODE + linking(F), "0 functions have 1 bodies"),
    "spare bytes": (HEADER + frame(1, b"\1\x60\0\0\0") + linking(), "unexpected data at 4"),
    "struct type": (HEADER + frame(1, b"\1\x5f\0") + linking(), "unsupported form of type"),
    "long number": (HEADER + b"\1\x80\x80\x80\x80\x80\0", "number too long"),
    "large number": (HEADER + b"\1\x80\x80\x80\x80\x10", "number too large"),
    "data count": (HEADER + frame(12, b"\2") + DATA + linking(), "wrong number of data"),
    "expression": (HEADER + frame(11, b"\1\0\x20\0\x0b\2ab") + linking(), "unsupported constant instruction"),
    "open expression": (HEADER + frame(6, b"\1\x7f\0\x41\0") + linking(), "truncated"),
    "linking version": (BODY + custom("linking", b"\1"), "unsupported version 1"),
    "subsection": (BODY + linking(F, (10, b"")), "unknown subsection 10"),
    "architecture": (BODY + linking(F, (9, text("wasm16"))), "unknown architecture wasm16"),
    "architecture bytes": (BODY + linking(F, (9, text("wasm32") + b"x")), "subsection 9"),
    "architecture width": (BODY[:len(HEADER + TYPES + FUNCTIONS)] + frame(5, b"\1\0\1") + CODE
                           + linking(F, (9, text("wasm64"))), "wasm64 does not match the memory"),
    "two subsections": (BODY + linking(F, F), "repeated subsection 8"),
    "two linking": (BODY + linking(F) + linking(F), "more than one linking"),
    "symbol index": (BODY + linking((8, b"\1\0\0\1" + text("f"))), "invalid definition"),
    "symbol import": (BODY + linking((8, b"\1\0\x10\0")), "not an import"),
    "symbol kind": (BODY + linking((8, b"\1\6\0\0" + text("f"))), "unknown kind of symbol 6"),
    "symbol flags": (BODY + linking((8, b"\1\0\x80\x08\0" + text("f"))), "unknown symbol flags"),
    "two symbols": (BODY + linking((8, b"\2" + (b"\0\0\0" + text("f")) * 2)), "share a name"),
    "data symbol": (HEADER + DATA + linking((8, b"\1\1\0" + text("d") + b"\0\3\0")), "invalid definition"),
    "segment names": (HEADER + DATA + linking((5, b"\0")), "wrong number of segment names"),
    "constructor": (BODY + linking(F, (6, b"\1\1\1")), "constructor is not a function"),
    "group item": (BODY + linking(F, (7, b"\1" + text("g") + b"\0\1\1\1")), "invalid item in a COMDAT"),
    "two groups": (BODY + linking(F, (7, b"\2" + (text("g") + b"\0\1\1\0") * 2)), "in two COMDAT groups"),
    "reloc type": (BODY + linking(F) + reloc(b"\x1c\4\0"), "unknown relocation type 28"),
    "reloc start": (BODY + linking(F) + reloc(b"\0\1\0"), "outside"),
    "reloc end": (BODY + linking(F) + reloc(b"\0\6\0"), "outside its contents"),
    "reloc overlap": (BODY + linking(F) + reloc(b"\0\4\0\0\4\0", 2), "out of order"),
    "reloc symbol": (BODY + linking(F) + reloc(b"\0\4\1"), "invalid target"),
    "reloc kind": (BODY + linking(F) + reloc(b"\7\4\0") + reloc(b"\x0a\4\0", section=2), "already has relocations"),
    "reloc wrong kind": (BODY + linking(F) + reloc(b"\x0a\4\0"), "invalid target"),
    "reloc type index": (BODY + linking(F) + reloc(b"\6\4\1"), "invalid target"),
    "reloc section": (BODY + linking(F) + reloc(b"\0\1\0", section=0), "section 0 are not supported"),
    "reloc no section": (BODY + linking(F) + reloc(b"\0\1\0", section=99), "section 99 are not supported"),
    "late dylink": (HEADER + TYPES + custom("dylink.0", b""), "not the first section"),
}


def module(*sections):
    return HEADER + b"".join(sections)


# Forms that no installed compiler writes, or that LLVM 18 cannot print.
RARE = {
    "elements": (module(TYPES, frame(9, uleb(8) + bytes.fromhex(
        "00 41000b 01 05  01 00 02 0102  02 03 41000b 00 01 8100  03 00 01 07"
        "04 41000b 01 d2050b  05 70 01 d0700b  06 03 41000b 6f 01 d06f0b  07 6b 01 d06b0b"))), [
        ["type", "", ""],
        ["element", "active 0 41000B", "(ref false -16)", "D2050B"],
        ["element", "passive", "(ref false -16)", "D2010B D2020B"],
        ["element", "active 3 41000B", "(ref false -16)", "D2010B"],
        ["element", "declared", "(ref false -16)", "D2070B"],
        ["element", "active 0 41000B", "FUNCREF", "D2050B"],
        ["element", "passive", "FUNCREF", "D0700B"],
        ["element", "active 3 41000B", "EXTERNREF", "D06F0B"],
        ["element", "declared", "(ref true -21)", "D06B0B"]]),
    "types": (module(frame(1, bytes.fromhex("01 60 04 63 70 64 05 7b 69 01 64 6f")),
                     frame(4, bytes.fromhex("02 70 05 01 02 6f 04 80808080808001")),
                     frame(5, bytes.fromhex("02 08 01 00 0f 00 ffffffffffffffffff01 10")),
                     frame(13, bytes.fromhex("01 00 00"))), [
        ["type", "FUNCREF,(ref false 5),V128,EXNREF", "(ref false -17)"],
        ["table", "FUNCREF 1 2 false true -"],
        ["table", "EXTERNREF 4398046511104 - false true -"],
        ["memory", "1 - false false 0"],
        ["memory", "0 18446744073709551615 true true 16"],
        ["tag", "0"]]),
    "expressions": (module(frame(6, uleb(5) + bytes.fromhex(
        "7f 01 41 ff80808078 23 00 6a 0b  7e 00 42 8080808080808080807f 42 01 7d 0b"
        "7d 00 43 0b0b0b0b 0b  7c 00 44 0b0b0b0b0b0b0b0b 0b  7b 00 fd0c" + "0b" * 16 + "0b"))), [
        ["global", "I32 true", "41FF8080807823006A0B"],
        ["global", "I64 false", "428080808080808080807F42017D0B"],
        ["global", "F32 false", "430B0B0B0B0B"],
        ["global", "F64 false", "440B0B0B0B0B0B0B0B0B"],
        ["global", "V128 false", "FD0C" + "0B" * 17]]),
    "dylink": (module(custom("dylink.0", frame(1, b"\x90\1\4\2\0") + frame(2, b"\2" + text("liba.so") + text("libb.so"))
                             + frame(3, b"\1" + text("t") + b"\x80\2")
                             + frame(4, b"\1" + text("env") + text("w") + b"\1") + frame(5, b"\1" + text("$ORIGIN")))), [
        ["dylink", "144 4 2 0"], ["needed", "liba.so"], ["needed", "libb.so"],
        ["dylink-export", "t", "256"], ["dylink-import", "env", "w", "1"], ["runpath", "$ORIGIN"]]),
}


def check_rare(args, work):
    paths = {name: work / f"rare-{name}" for name in RARE}
    for name, path in paths.items():
        path.write_bytes(RARE[name][0])
    read = lean(args.reader, paths.values(), "--view")
    for name, path in paths.items():
        differ(name, "contents", [r for r in read[str(path)] if r[0] != "custom"], RARE[name][1])


def check_damaged(args, work, objects):
    paths = {}
    for name, (data, _) in {**BAD, "good": (GOOD, None)}.items():
        paths[name] = work / f"bad-{name.replace(' ', '-')}"
        paths[name].write_bytes(data)
    read = lean(args.reader, paths.values())
    good = read[str(paths.pop("good"))]
    assert ["code-field", "0", "2", "0", "0", "0", "8080808000"] in good, good
    for name, path in paths.items():
        rows = read[str(path)]
        assert len(rows) == 1 and rows[0][0] == "error" and BAD[name][1] in rows[0][1], (name, rows)

    # A changed byte either fails here or gives what LLVM also reads.
    choose = random.Random(20)
    base = [o for o in objects if o.stat().st_size < 6000]
    changed, where = [], {}
    for i in range(3000):
        original = choose.choice(base)
        data = bytearray(original.read_bytes())
        if i % 10 == 0:
            data = data[:choose.randrange(len(data))]
        else:
            at = choose.randrange(8, len(data))
            where[f"changed-{i}"] = section_at(original.read_bytes(), at)
            data[at] = choose.choice([0, 1, 2, 0x7f, 0x80, 0xff, choose.randrange(256)])
        path = work / f"changed-{i}"
        path.write_bytes(data)
        changed.append(path)
    read = lean(args.reader, changed)
    accepted = [p for p in changed if read[str(p)][0][0] != "error"]

    def llvm(path):
        try:
            return readobj(args.readobj, [path])[str(path)]
        except RuntimeError as e:
            return str(e)

    both = 0
    wrong = []
    with ThreadPoolExecutor(os.cpu_count()) as pool:
        for path, theirs in zip(accepted, pool.map(llvm, accepted)):
            plain = all(re.fullmatch(r"[!-~]*( [!-~]+)*", part) and "\\" not in part for r in read[str(path)] for part in r)
            if isinstance(theirs, str):
                reason = next((line for line in theirs.split("\n") if "error: " in line.lower()), theirs)
                reason = reason.strip().split(": ")[-1]
                if where.get(path.name) not in UNREAD and reason not in MEANING:
                    wrong.append(f"{path.name}: only the Lean reader accepts it, not LLVM: {reason}")
            elif plain:  # Otherwise a name breaks up the lines of either tool's output.
                try:
                    check_readobj(path, read[str(path)], theirs)
                    both += 1
                except (AssertionError, LookupError) as e:
                    wrong.append(repr(e))
    if wrong:
        raise AssertionError(f"{len(wrong)} files are read differently:\n" + "\n".join(wrong[:8]))
    print(f"damaged: {len(BAD)} cases, {len(changed)} changed files, {both} still read alike")


# LLVM's reader also checks things that this one leaves to the validity
# check: the local variables in a function, the `producers` section, and
# whether some indices and types are valid. LLVM 18 does not yet allow
# GLOBAL_INDEX_I32 to name the GOT entry of a function or of data.
UNREAD = ("CODE", "producers")
MEANING = ("invalid function type", "invalid tag type", "invalid table element type", "invalid function export",
           "invalid relocation global index")


def section_at(data, at):
    """Which section holds this byte: CODE, a custom section's name or an id."""
    start = 8
    while True:
        size, contents = read_uleb(data, start + 1)
        if at < contents + size:
            if data[start] == 0:
                length, name = read_uleb(data, contents)
                return data[name:name + length].decode()
            return "CODE" if data[start] == 10 else data[start]
        start = contents + size


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    compiled = Path(os.environ.get("LEAN_PATH", "."))
    parser.add_argument("--reader", type=Path, default=compiled / "WasmLinkReadMain")
    parser.add_argument("--parser", type=Path, default=compiled / "WasmLinkParseMain")
    parser.add_argument("--clang", default=os.environ.get("CLANG", "clang"))
    parser.add_argument("--lld", default=Path(os.environ.get("LLD_DIR", ""), "wasm-ld"))
    parser.add_argument("--bald", default=Path(os.environ.get("BALD_DIR", ""), "wasm-ld"))
    parser.add_argument("--readobj", default="llvm-readobj")
    parser.add_argument("--obj2yaml", default="obj2yaml")
    args = parser.parse_args()
    for tool in args.clang, args.lld, args.bald, args.readobj, args.obj2yaml:
        if not shutil.which(tool):
            sys.exit(f"{tool} is required")
    with tempfile.TemporaryDirectory() as directory, ThreadPoolExecutor(os.cpu_count()) as pool:
        work = Path(directory)
        sample = check_libraries(args, work, pool)
        objects = check_generated(args, work, pool, sample)
        check_rare(args, work)
        check_damaged(args, work, objects)


if __name__ == "__main__":
    main()
