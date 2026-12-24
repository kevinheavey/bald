"""Check PIE COPY allocation, version needs, reverse binding and byte transfer."""

import argparse
from contextlib import chdir
from pathlib import Path
import shutil
import struct
import tempfile

from link_dynamic import sections
from link_dynamic_code import build
from link_dynamic_copy_alias import aliases
from link_dynamic_objects import compile_c, link
from link_dynamic_scope import execute
from link_libc import INTERP
from link_reference_tools import (
    assemble, at, hosted, named_sections, refuse_flips, rela_entries, require, run, symbol_name, symbols,
)


LIB = "values.so"
PIE = ["-rpath", "$ORIGIN", "-pie", "--dynamic-linker", INTERP]

DECL = """
struct info { struct info *self; long x[2]; };
"""

DEFS = DECL + """
struct info item __attribute__((aligned(64))) = {&item,{3,35}};
int extra = 4;
struct info *where(void) { return &item; }
int read_extra(void) { return extra; }
"""

USES = DECL + """
extern struct info item, *where(void);
extern int extra, read_extra(void), *other(void);
int zeros[11];
int main(void) {
    if (where() != &item || item.self != &item || other() != &extra ||
        ((long)&item & 63)) return 1;
    extra++;
    return read_extra() + item.x[0] + item.x[1] - 1 + zeros[5];
}
"""

ENTRY = """
.globl _start
_start:
    mov count(%rip),%edi
    mov $60,%eax
    syscall
"""


def inspect(app, expected, version=None):
    data = app.read_bytes()
    table = sections(data)
    rows = [(pos, site, idx, a, symbol_name(data, table, idx, True))
            for pos, site, k, idx, a in rela_entries(data, table, ".rela.dyn") if k == 5]
    require(len(rows) == len(expected) and {r[-1] for r in rows} == set(expected), rows)
    for _, site, _, addend, name in rows:
        size, align = expected[name]
        require(addend == 0 and site % align == 0, rows)
        if version:
            text = run("readelf", "-Wr", app)
            require(name.decode()+"@"+version in text, text)
        if app.parent.name.startswith("lean"):
            [header] = named_sections(data, ".dynbss")
            lo, _, length = struct.unpack_from("<QQQ", data, header+16)
            require(lo <= site and site+size <= lo+length, rows)
    return rows


def copy_pie(ref, tools):
    assemble("start", ENTRY)
    compile_c("gcc", "count.o", "int count=42;")
    run("gcc", "-O2", "-fPIE", "-x", "c", "-c", "-o", "simple.o", "-",
        source="extern int count; int main(void){return count;}")
    for name, tool in tools:
        d = Path(name+"-simple")
        d.mkdir()
        build(tool, ref, d/LIB, ["-shared", "-soname", LIB, "count.o"])
        args = PIE+["start.o", d/LIB]
        build(tool, ref, d/"app", args)
        execute(d/"app")
        inspect(d/"app", {b"count": (4, 4)})
        if tool == ref:
            client = hosted("-rpath", "$ORIGIN", "simple.o", d/LIB)
            link(ref, d/"client", client)
            execute(d/"client")
            inspect(d/"client", {b"count": (4, 4)})
            run(ref, "--repair", d/"client", "-o", d/"fixed", *client)
            require((d/"client").read_bytes() == (d/"fixed").read_bytes(), "repair differs")
            execute(d/"fixed")
    compile_c("gcc", "protected.o", '__attribute__((visibility("protected"))) int count=42;')
    assemble("zero", ".data\n.globl count\n.type count,@object\ncount: .long 42")
    for tag, reason in [("protected", "cannot copy protected count"), ("zero", "cannot copy count")]:
        link(ref, tag+".so", ["-shared", "-soname", LIB, tag+".o"])
        run(ref, "-o", "invalid", *PIE, "start.o", tag+".so", failure=reason)


def copies(ref, tools):
    Path("v.map").write_text("CNT_1 { global: item; extra; where; read_extra; };")
    compile_c("gcc", "lib.o", DEFS)
    compile_c("gcc", "more.o", "extern int extra; int *other(void){return &extra;}")
    run("gcc", "-O2", "-fPIE", "-x", "c", "-c", "-o", "use.o", "-", source=USES)
    for name, tool in tools:
        d = Path(name)
        d.mkdir()
        build(tool, ref, d/LIB, ["-shared", "-soname", LIB, "--version-script=v.map", "lib.o"])
        for mode in ["now", "lazy"]:
            app = d/mode
            opts = ["-z", mode, "-z", "relro", "-rpath", "$ORIGIN", "-pie"]
            files = ["use.o", "more.o", d/LIB]
            if tool == ref:
                extra = ["-z", "pack-relative-relocs"] if mode == "now" else []
                args = hosted(*opts, *extra, *files)
                link(ref, app, args)
            else:
                (d/"ld").symlink_to(Path(shutil.which(tool)).resolve())
                run("gcc", "-B"+str(d.resolve())+"/", "-pie", "-Wl,"+",".join(opts[:-1]),
                    "-o", app, *files)
                (d/"ld").unlink()
            execute(app)
            rows = inspect(app, {b"item": (24, 64), b"extra": (4, 4)}, "CNT_1")
            if tool == ref:
                data = app.read_bytes()
                table = sections(data)
                flips = [at(data, symbols(app)["main"][0])]
                for pos, _, index, _, _ in rows:
                    # A COPY relocation has no use for its addend.
                    flips += [pos+delta for delta in (0, 8, 12)]
                    flips += [table[".dynsym"][0]+24*index+delta for delta in (8, 16)]
                    flips.append(table[".gnu.version"][0]+2*index)
                refuse_flips(ref, app, args, flips)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reference", type=Path)
    parser.add_argument("--bald", type=Path)
    args = parser.parse_args()
    ref = args.reference.resolve()
    bald = args.bald.resolve() if args.bald else None
    tools = [("lean", ref), ("bfd", "ld.bfd"), ("lld", "ld.lld")]
    if args.bald:
        tools.append(("bald", bald))
    with tempfile.TemporaryDirectory() as tmp, chdir(tmp):
        copy_pie(ref, tools)
        copies(ref, tools)
        aliases(ref, bald)
    print("Lean verified PIE COPY rows, aliases, versioned storage, self-pointers, reverse binding and repairs")


if __name__ == "__main__":
    main()
