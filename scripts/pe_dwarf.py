#!/usr/bin/env -S uv run --managed-python --python 3.13 --script
"""Compare what the DWARF of two PE files says, wherever their code lies.

usage: pe_dwarf.py PATCHED CLEAN

Addresses become a symbol and an offset, references a distance in their unit, and
section offsets what they lead to. Units without content, which patches leave, are
left out. Needs llvm-dwarfdump, llvm-nm and a MinGW objdump."""

import collections
import difflib
import functools
import hashlib
import re
import shutil
import subprocess
import sys

from pe_verify import Image


# LLVM 18's `--verify` does not finish on GCC's DWARF 5, so take the newest.
DUMP = next((tool for n in range(40, 18, -1) if (tool := shutil.which(f"llvm-dwarfdump-{n}"))), "llvm-dwarfdump")


RANGE = re.compile(r"\[(0x[0-9a-f]+), (0x[0-9a-f]+)\)")


def run(*args):
    done = subprocess.run([str(a) for a in args], capture_output=True, text=True, errors="replace")
    return done.stdout, done.stderr


def symbols(path):
    """Each address's global names."""
    found = collections.defaultdict(set)
    for line in run("llvm-nm", path)[0].splitlines():
        fields = line.split(maxsplit=2)
        if len(fields) == 3 and fields[1] in "TDBRVW":
            found[int(fields[0], 16)].add(fields[2])
    return found


class Places:
    def __init__(self, path, found, common, objdump):
        self.path, self.objdump, self.code = path, objdump, {}
        with open(path, "rb") as file:
            self.pe = Image(file.read())
        self.names = {at: sorted(names & common) for at, names in found.items() if names & common}

    def __call__(self, address):
        # Zero, one and all ones stand for code the link left out.
        if address < 0x1000 or address >= 0xFFFFFFFF_FFFFFF00 or address in (0xFFFFFFFF, 0xFFFFFFFE):
            return "nowhere"
        rva = address - self.pe.image_base
        section = next((s for s in self.pe.sections if 0 <= rva - s["va"] < s["vsize"]), None)
        if section is None:
            return f"outside the image: {address:#x}"
        if address in self.names:
            return self.names[address][0]
        # Constants have no symbol of their own, and a link may order them its own way.
        if section["name"].startswith(".rdata"):
            start = section["raw_at"] + rva - section["va"]
            return repr(self.pe.data[start:start + 200].split(b"\0")[0])
        if section["name"] == ".text":
            return self.instructions(address)
        # A static variable: its first value, where that is not zero or an address.
        start = section["raw_at"] + rva - section["va"]
        value = int.from_bytes(self.pe.data[start:start + 4], "little") if rva - section["va"] < section["raw_size"] else 0
        return f"{section['name']} {value if 0 < value < 0x10000 else ''}"

    def instructions(self, address):
        """The kinds of the instructions at `address`, for code that no global symbol names."""
        if not self.code:
            following = []
            for line in reversed(run(self.objdump, "-d", "--no-show-raw-insn", "-j", ".text", self.path)[0].splitlines()):
                if match := re.match(r"\s*([0-9a-f]+):\s+(\w+)", line):
                    ends = match[2].startswith(("ret", "jmp", "int3", "call"))
                    # What follows padding, or a call that does not return, is another function.
                    ends |= match[2].startswith(("nop", "xchg"))
                    following = [match[2]] if ends else [match[2], *following[:11]]
                    self.code[int(match[1], 16)] = " ".join(following)
        # GCC ends ranges a byte into an instruction, which x86 makes 15 long at most.
        inside = next((n for n in range(16) if address - n in self.code), 0)
        code = str(self.code.get(address - inside))
        # Behind a call that does not return, or an empty function's end.
        return "padding" if code.startswith(("nop", "xchg", "int3")) else f"code ({code})+{inside}"


def span(places):
    def text(match):
        low, high = (int(n, 16) for n in match.groups())
        # An empty range can be where another function starts.
        return f"<{places(low)} for {high - low:#x}>" if low != high else "<nothing>"
    return text


def line_tables(path, places):
    """What each table's rows say, by its offset, without the tables of patches' jumps."""
    tables, at, names, rows, start = {}, None, [], [], None
    for line in run(DUMP, "--debug-line", path)[0].splitlines() + ["debug_line[0x00000000]"]:
        if match := re.match(r"debug_line\[(0x[0-9a-f]+)\]", line):
            if at is not None:
                tables[at] = (tuple(names), tuple(rows))
            at, names, rows, start = int(match[1], 16), [], [], None
        elif re.match(r"\s+(name|dir_index):|include_directories", line):
            names.append(line.strip())
        elif match := re.match(r"(0x[0-9a-f]{16})(\s.*)", line):
            address = int(match[1], 16)
            start = address if start is None else start
            rows.append((places(start) if start == address else "", address - start, " ".join(match[2].split())))
            if "end_sequence" in line:
                start = None
    return tables


def macros(path, tables):
    """The macros at each offset of `.debug_macro`, with those they import."""
    raw = {}
    dump = run(DUMP, "--debug-macro", path)[0].split("\n.debug_macro.dwo contents:")[0]
    for block in re.split(r"^(?=0x[0-9a-f]{8}:$)", dump, flags=re.M)[1:]:
        at, _, text = block.partition(":\n")
        raw[int(at, 16)] = text.strip()

    @functools.cache
    def digest(at):
        text = re.sub(r"(debug_line_offset = )(0x[0-9a-f]+)", lambda m: f"{m[1]}{tables.get(int(m[2], 16))}", raw.get(at, "nothing"))
        text = re.sub(r"(import offset: )(0x[0-9a-f]+)", lambda m: f"{m[1]}{digest(int(m[2], 16))}", text)
        return hashlib.sha256(text.encode()).hexdigest()[:16] if at in raw else text

    return digest


def value(places, text):
    """An operand that may be an address: a number, if it is of nothing that is loaded."""
    place = places(int(text, 16))
    return text if place.startswith((".debug", "outside")) else place


def units(path, places, tables):
    """The units' text, one string each."""
    macro = macros(path, tables)
    found, unit, base, low = [], [], 0, None
    for line in run(DUMP, "--debug-info", path)[0].splitlines() + ["0x00000000: Compile Unit:"]:
        if match := re.match(r"(0x[0-9a-f]+): \w+ Unit:", line):
            text = "\n".join(unit)
            # A patch's empty units and those for its jumps are named so.
            if "DW_AT_name" in text and not re.search(r'DW_AT_name\s+\("<(gone|jump)>"\)', text):
                found.append(text)
            unit, base = [], int(match[1], 16)
            continue
        if not line.strip() or not unit and "DW_TAG" not in line:
            continue
        if match := re.match(r"0x([0-9a-f]{8}):(.*)", line):
            unit.append(match[2].strip())
            continue
        line = line.strip()
        if match := re.match(r"DW_AT_stmt_list\s+\((0x[0-9a-f]+)\)", line):
            unit.append(f"lines {tables.get(int(match[1], 16))}")
        elif match := re.match(r"DW_AT_(?:GNU_)?macros\s+\((0x[0-9a-f]+)\)", line):
            unit.append(f"macros {macro(int(match[1], 16))}")
        elif re.match(r"DW_AT_(\w+_base|GNU_locviews)\b", line):
            continue
        elif match := re.match(r"DW_AT_call_return_pc\s+\((0x[0-9a-f]+)\)", line):
            # Another function can start behind a call that does not return.
            unit.append(f"behind {places(int(match[1], 16) - 1)}")
        elif (match := re.match(r"DW_AT_low_pc\s+\((0x[0-9a-f]+)\)", line)) and unit[-1] == "DW_TAG_GNU_call_site":
            # DWARF 4's return address.
            unit.append(f"behind {places(int(match[1], 16) - 1)}")
        elif match := re.match(r"(DW_AT_(?:low_pc|entry_pc|call_pc))\s+\((0x[0-9a-f]+)\)", line):
            low = int(match[2], 16) if match[1] == "DW_AT_low_pc" else low
            unit.append(f"{match[1]} {places(int(match[2], 16))}")
        elif match := re.match(r"DW_AT_high_pc\s+\((0x[0-9a-f]+)\)", line):
            unit.append(f"length {int(match[1], 16) - (low or 0):#x}")
        elif match := re.match(r"(DW_AT_\w+)\s+\(0x([0-9a-f]{8}) ?(\"[^\"]*\")?\)", line):
            unit.append(f"{match[1]} unit+{int(match[2], 16) - base:#x} {match[3]}")
        else:
            line = re.sub(r"^(DW_AT_(?:location|ranges|frame_base|call_value|GNU_\w+|const_value)\s+)\(0x[0-9a-f]{8}(: ?|$)", r"\1(", line)
            line = re.sub(r"\(indexed \(0x\w+\) (\w+) = 0x\w+\): ?", r"\1", line)
            line = RANGE.sub(span(places), line)
            line = re.sub(r"(DW_OP_(?:addr|const\w+|GNU_encoded_addr)) (0x[0-9a-f]{5,16})", lambda m: f"{m[1]} {value(places, m[2])}", line)
            line = re.sub(r"(DW_OP_.*?)\(0x([0-9a-f]{8})(?=\) \")", lambda m: f"{m[1]}(unit+{int(m[2], 16) - base:#x}", line)
            line = re.sub(r"(implicit_pointer|call_ref) 0x([0-9a-f]+)", lambda m: f"{m[1]} unit+{int(m[2], 16) - base:#x}", line)
            unit.append(line)
    return found


def frames(path, places):
    text = run(DUMP, "--debug-frame", path)[0]
    found = re.findall(r"FDE cie=\w+ pc=([0-9a-f]+)\.\.\.([0-9a-f]+)\n((?:.+\n)*)", text)
    return [(places(int(a, 16)), int(b, 16) - int(a, 16), re.sub(r"0x[0-9a-f]{6,}|LSDA Address: \w+", "", rows)) for a, b, rows in found if a != b]


def ranges(path, places):
    text = run(DUMP, "--debug-aranges", path)[0]
    return [(places(int(a, 16)), int(b, 16) - int(a, 16)) for a, b in RANGE.findall(text) if int(a, 16)]


def complaints(path, objdump):
    """How many times the readers complain, by complaint."""
    out, err = run(DUMP, "--verify", path)
    found = [re.sub(r"0x[0-9a-f]+|\d+", "N", line) for line in (out + err).splitlines() if re.search("error:|warning:", line)]
    # Not its location lists, which it misreads in GCC's clean images as well.
    out, err = run(objdump, "--dwarf=info,abbrev,line,decodedline,aranges,frames,str", path)
    found += [re.sub(r"0x[0-9a-f]+|\d+", "N", line.split(":", 1)[-1]) for line in (out + err).splitlines() if re.search("(?i)warning:|error:|corrupt", line)]
    return collections.Counter(found)


def difference(left, right):
    """The first lines that differ, of the first unit or entry that does."""
    if not left or not right:
        return str((left or right)[0])[:300]
    title = lambda item: re.findall(r"DW_AT_name.*", str(item))[:1]
    ours = left[0]
    theirs = next((item for item in right if title(item) == title(ours)), right[0])
    lines = [re.sub(r"(\), )(?=\()", r"\1\n", str(item)).splitlines() for item in (ours, theirs)]
    changed = [line[:200] for line in difflib.unified_diff(*lines, n=0, lineterm="") if not line.startswith(("---", "+++", "@@"))]
    return f"{title(ours)} " + " | ".join(changed[:8])


def compare(patched, clean, objdump="x86_64-w64-mingw32-objdump"):
    """What the two files' debug information says differently."""
    both = [symbols(patched), symbols(clean)]
    common = set.intersection(*(set().union(*found.values()) if found else set() for found in both))
    # `__data_start__` and its like share an address with whatever comes first.
    common = {name for name in common if not re.match(r"\.|_*(data|bss|text|rdata|end|RUNTIME|IAT|dyn).*__$|_*(end|etext)_*$", name)}
    problems, sides = [], []
    for path, found in zip((patched, clean), both):
        places = Places(path, found, common, objdump)
        tables = line_tables(path, places)
        sides.append(dict(units=units(path, places, tables), frames=frames(path, places), ranges=ranges(path, places)))
    for kind in sides[0]:
        ours, theirs = (collections.Counter(side[kind]) for side in sides)
        left, right = (sorted((x - y).elements(), key=str) for x, y in ((ours, theirs), (theirs, ours)))
        if left or right:
            problems.append(f"DWARF {kind}: {len(left)} only patched, {len(right)} only clean: {difference(left, right)}")
    if not problems and not sides[1]["units"]:
        problems.append("DWARF: the clean file has no units to compare")
    new = complaints(patched, objdump) - complaints(clean, objdump)
    problems += [f"DWARF readers complain {n} times more: {text}" for text, n in new.items()]
    return problems


if __name__ == "__main__":
    found = compare(*sys.argv[1:4])
    for problem in found:
        print(problem)
    sys.exit(bool(found))
