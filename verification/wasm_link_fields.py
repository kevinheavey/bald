#!/usr/bin/env python3
"""Check that every field that Bald fills in is one that the claim about WebAssembly links has a value for.

Small object files have each relocation type with each kind of symbol, defined and missing, thread-local or not. They are linked at a
fixed address, for a loader and with threads. If Bald links one, then the claim must hold for its module (`WasmLinkClaimMain`) or leave
the link out. Where the checker cannot find the numbers of Bald's module, it must say the same of the Lean linker's.

This also checks that the claim leaves out no link of ordinary code: that is for the other tests of the claim, whose links must be right.
"""

from concurrent.futures import ThreadPoolExecutor
from itertools import product
from pathlib import Path
import os
import re
import subprocess
import tempfile

from wasm_link_claim import ALL, verdict
from wasm_link_meaning import CLANG, run
from wasm_link_reloc import DATA, END, FUNC, MARK, THREADS, Contents, Object, Use

WIDE = {14, 15, 16, 17, 18, 19, 24, 25, 27}
# Fields of fixed width are in data, and the others in code.
FIXED = {2, 5, 13, 16, 19, 23, 26, 27}
KINDS = [k for k in range(28) if k not in (6, 8, 9, 22)]
BEFORE = {0: b"\x10", 3: b"\x41\0\x28\2", 7: b"\x23", 10: b"\x08", 14: b"\x42\0\x28\2", 20: b"\xfc\x10"}
SYMBOLS = ("work", "value", "threaded", "number", "thrown", "table", "notes", "no_function", "no_data")
PIC, MEMORY = ["--experimental-pic"], ["--shared-memory", "--max-memory=1048576"]
MODES = {"plain": [], "allow": ["--allow-undefined"], "import": ["-Bdynamic", "--unresolved-symbols=import-dynamic"], "threads": MEMORY,
         "shared": ["-shared", *PIC], "pie": ["-pie", *PIC], "sharedthreads": ["-shared", *PIC, *MEMORY]}
ERRORS = []


def write(kind, symbol, path):
    """An object file with one such field."""
    wide, use = kind in WIDE, Use(kind, symbol)
    constant = b"\x42" if wide else b"\x41"
    code, holder, work = Contents(), Contents(), Contents()
    work.add(END)
    holder.add(b"\1\0\0\0\2\0\0\0")
    if kind in FIXED:
        holder.add(use, bytes(4))
        code.add(constant, Use(17 if wide else 11, "holder"), b"\x1a")
    else:
        code.add(BEFORE.get(kind, constant), use, b"" if kind in (0, 10) else b"\x1a")
    code.add(END)
    data = {name: (segment, flags, Contents(bytearray(contents))) for name, segment, flags, contents in (
        ("first", ".data.first", 0, b"first789"), ("value", ".data.value", 0, b"value789"), ("threaded", ".tdata.threaded", 2, MARK))}
    data["holder"] = (".data.holder", 0, holder)
    Object(wide, [(b"", b"")], {"work": (0, work), "fields": (0, code)}, data, {"number": 7}, {"thrown": 0}, {"table": 1},
           {"notes": Contents(bytearray(b"text"))}, {"no_function": FUNC, "no_data": DATA}, THREADS).write(path)


def results(work, name, args):
    """What each linker makes of a command, and what the claim says of the module."""
    found = {}
    for linker in ("bald", "lean"):
        output = work / f"{name}.{linker}.wasm"
        made = subprocess.run([ALL[linker], *map(str, args), "-o", output], text=True, capture_output=True, timeout=60)
        if made.returncode < 0:
            ERRORS.append(f"{name}: {linker} crashed")
        # Bald and the Lean linker number functions in different orders.
        found[linker] = re.sub(r"(at|function) \d+", r"\1 _", verdict(output, args).replace(str(output), "")) if made.returncode == 0 else "refused"
    return found


def pair(item):
    work, kind, symbol, mode = item
    args = [*(["-mwasm64"] if kind in WIDE else []), "--no-entry", "--export=fields", *MODES[mode], work / f"{kind}-{symbol}.o"]
    found = results(work, f"{kind}-{symbol}-{mode}", args)
    # Nothing in these modules tells the checker which base of thread-locals the field counts from.
    unknown = kind in (21, 25) and symbol == "value"
    if not found["bald"].startswith(("right", "outside", "refused")) and found["bald"] != found["lean"] and not unknown:
        ERRORS.append(f"type {kind} with {symbol}, {mode}: {found}")
    if found["bald"] == "refused" and found["lean"] != "refused":
        ERRORS.append(f"type {kind} with {symbol}, {mode}: only Bald refuses it")
    return found["bald"].split(":")[0]


def pairs(work):
    for kind, symbol in product(KINDS, SYMBOLS):
        write(kind, symbol, work / f"{kind}-{symbol}.o")
    items = [(work, *x) for x in product(KINDS, SYMBOLS, MODES)]
    with ThreadPoolExecutor(os.cpu_count()) as pool:
        found = list(pool.map(pair, items))
    print(f"{len(items)} links with one field: {found.count('right')} right, {found.count('outside')} outside, {found.count('refused')} refused, "
          f"{len(items) - sum(found.count(x) for x in ('right', 'outside', 'refused'))} not decided")


def null(work):
    """A relative pointer to missing data is zero, and nothing else is right."""
    args = ["--no-entry", "--export=fields", work / "23-no_data.o"]
    for linker in ("bald", "lld", "lean"):
        output = work / f"null.{linker}.wasm"
        run(ALL[linker], *args, "-o", output)
        data = output.read_bytes()
        # The field and the bytes around it.
        before = b"\1\0\0\0\2\0\0\0"
        if data.count(before + bytes(8)) != 1 or (found := verdict(output, args)) != "right":
            ERRORS.append(f"null, {linker}: {found}")
            continue
        for wrong in (b"\1\0\0\0", b"\xf8\xff\xff\xff"):
            output.write_bytes(data.replace(before + bytes(8), before + wrong + bytes(4)))
            if "holds" not in (found := verdict(output, args)):
                ERRORS.append(f"null, {linker}, another value: {found}")


VARIABLE = """
.section .{section}.x,"{flags}",@
.globl x
.type x,@object
.p2align 2
x:
  .int32 5
  .size x, 4
"""
READS = """
.type x,@object
.globaltype __tls_base, i32
.section .text.get,"",@
.globl get
.type get,@function
get:
  .functype get () -> (i32)
  {read}
  end_function
"""
THREAD, PLAIN = VARIABLE.format(section="tdata", flags="T"), VARIABLE.format(section="data", flags="")
OFFSET, ABSOLUTE, GOT = "global.get __tls_base\n i32.const x@TLSREL\n i32.add", "i32.const x", "global.get x@GOT"
UNUSED = "i32.const 0"
FEATURES = '.section .custom_section.target_features,"",@\n.int8 2\n' + "".join(
    f'.int8 43\n.int8 {len(name)}\n.ascii "{name}"\n' for name in THREADS)


def marks(work):
    """Files that disagree on whether a variable is thread-local, and those that don't."""
    disagree, wrong = "outside: files disagree on whether x is thread-local", "outside: x is marked as thread-local, but isn't"
    cases = ((READS.format(read=OFFSET), THREAD, "right"), (READS.format(read=ABSOLUTE), PLAIN, "right"),
             (READS.format(read=OFFSET), PLAIN, disagree), (READS.format(read=ABSOLUTE), THREAD, disagree),
             # These need not know.
             (READS.format(read=GOT), THREAD, "right"), (READS.format(read=UNUSED), THREAD, "right"),
             (READS.format(read=OFFSET) + PLAIN, "", wrong), (READS.format(read=OFFSET) + THREAD, "", "right"))
    for i, (reads, defines, expected) in enumerate(cases):
        for name, text in (("a", reads), ("b", defines)):
            (work / f"{name}.s").write_text(text + FEATURES)
            run(CLANG, "--target=wasm32", "-matomics", "-mbulk-memory", "-c", work / f"{name}.s", "-o", work / f"{name}.o")
        args = ["--no-entry", "--export=get", *MEMORY, work / "a.o", work / "b.o"]
        output = work / "marks.wasm"
        # Whether the claim is about a link doesn't depend on a module, so an old one will do if this link is refused.
        subprocess.run([ALL["lean"], *map(str, args), "-o", output], capture_output=True)
        if (found := verdict(output, args)) != expected:
            ERRORS.append(f"marks {i}: expected {expected}, got {found}")
        refused = subprocess.run([ALL["bald"], *map(str, args), "-o", output], capture_output=True).returncode != 0
        if expected != wrong and refused != (expected == disagree):
            ERRORS.append(f"marks {i}: Bald {'refuses' if refused else 'accepts'} it")
    print(f"{len(cases)} links with thread-local marks")


HIDDEN = """
__attribute__((visibility("hidden"))) int x(void);
int (*volatile table)(void) = x;
int get(void) { return table(); }
"""


def hidden(work):
    """A hidden function that nothing defines, where a loader supplies what is missing."""
    (work / "h.c").write_text(HIDDEN)
    run(CLANG, "--target=wasm32", "-O1", "-c", work / "h.c", "-o", work / "h.o")
    args = ["--no-entry", "--export=get", *MODES["import"], work / "h.o"]
    run(ALL["bald"], *args, "-o", work / "h.wasm")
    if (found := verdict(work / "h.wasm", args)) != "outside: nothing defines the hidden x":
        ERRORS.append(f"hidden function: {found}")


HERE = """
.section .data.p,"",@
.globl p
.type p,@object
.p2align 2
p:
  .int32 x-p
  .size p, 4
"""


def refused(work):
    """What every linker refuses, each with a similar link that they accept."""
    library = ["-shared", *PIC, "--no-gc-sections"]
    hidden_, missing = PLAIN.replace(".globl x", ".hidden x\n.globl x"), ".weak x\n"
    offset = READS.format(read=OFFSET)
    # A loader may replace `x` in a library, and nothing is at a null offset from the base of thread-locals.
    cases = (("replaceable", library, PLAIN + HERE, True), ("own", library, hidden_ + HERE, False), ("bound", [*library, "-Bsymbolic"], PLAIN + HERE, False),
             ("missing", ["--export=get"], missing + offset, True), ("defined", ["--export=get"], THREAD + offset, False))
    for name, options, text, wrong in cases:
        (work / f"{name}.s").write_text(text + FEATURES)
        run(CLANG, "--target=wasm32", "-matomics", "-mbulk-memory", "-c", work / f"{name}.s", "-o", work / f"{name}.o")
        args = ["--no-entry", *options, work / f"{name}.o"]
        for linker in ALL:
            # LLD has no relative pointers in movable modules.
            if linker == "lld" and name in ("own", "bound"):
                continue
            output = work / f"{name}.{linker}.wasm"
            made = subprocess.run([ALL[linker], *map(str, args), "-o", output], text=True, capture_output=True)
            if made.returncode < 0 or (made.returncode > 0) != wrong:
                ERRORS.append(f"{name}: {linker} {'accepts' if wrong else 'refuses'} it: {made.stderr[:200]}")
            elif not wrong and (found := verdict(output, args)) != "right":
                ERRORS.append(f"{name}, {linker}: {found}")
    print(f"{len(cases)} links that are refused or like those")


def main():
    with tempfile.TemporaryDirectory() as directory:
        work = Path(directory)
        pairs(work)
        null(work)
        marks(work)
        hidden(work)
        refused(work)
    for error in ERRORS[:40]:
        print("error:", error)
    raise SystemExit(len(ERRORS) > 0)


if __name__ == "__main__":
    main()
