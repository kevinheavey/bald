"""Compare what the linkers report about a link: -t, -y, --cref, --print-gc-sections and --print-memory-usage."""

import argparse
from contextlib import chdir
from pathlib import Path
import re
import subprocess
import tempfile

from link_reference_tools import require, run
from system_link import Bench

FILES = {
    "main.s": """.globl _start, both
.section .text._start, "ax"
_start: call used
 call shared
 mov %eax, %edi
 mov $60, %eax
 syscall
.section .text.dead, "ax"
.globl dead
dead: ret
.section .data.both, "aw"
both: .long 3
.weak soft
.section .text.soft, "ax"
soft: ret
""",
    "used.s": """.globl used
.section .text.used, "ax"
used: mov both(%rip), %eax
 mov tentative(%rip), %ecx
 ret
.comm tentative, 4, 4
.globl a_name_that_is_much_longer_than_the_column_for_names_is
.section .text.long, "ax"
a_name_that_is_much_longer_than_the_column_for_names_is: ret
""",
    "other.s": ".globl other\nother: ret\n",
    "shared.s": ".globl shared\nshared: ret\n",
}
# LLD reads no comma between regions and no G, and GNU ld has its own spelling of an empty size.
SCRIPT = """MEMORY {
  rom (rx) : ORIGIN = 0x10000, LENGTH = 64K
  ram (rw) : ORIGIN = 0x100000, LENGTH = 3M
  big : ORIGIN = 0x40000000, LENGTH = 1024M
  odd : ORIGIN = 0x80000000, LENGTH = 1000
  a_very_long_region_name : ORIGIN = 0xa0000000, LENGTH = 5000
}
SECTIONS {
  .text : { *(.text .text.*) . = ALIGN(16); } > rom
  .odd : { BYTE(1) . = ALIGN(8); } > odd
  .data : { *(.data .data.*) . = ALIGN(2048); } > ram AT> rom
  .bss : { *(.bss .bss.* COMMON) . += 1; } > ram
}"""


def table(text):
    """The files of each name in a cross reference table, the defining one first."""
    rows, last = {}, None
    head, _, body = text.partition("Symbol                                            File\n")
    require(head.endswith("\nCross Reference Table\n\n"), text)
    for row in re.sub(r"^(\S{50,})\n +", r"\1 ", body, flags=re.M).splitlines():
        words = row.split()
        if len(words) == 2:
            last = rows.setdefault(words[0], [])
        last.append(words[-1])
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reference", type=Path)
    parser.add_argument("--bald", type=Path, required=True)
    args = parser.parse_args()
    bench = Bench(args.reference.resolve(strict=True), args.bald.resolve(strict=True))
    with tempfile.TemporaryDirectory() as tmp, chdir(tmp):
        for name, code in FILES.items():
            Path(name).write_text(code+'.section .note.GNU-stack, "", @progbits\n')
            run("as", name, "-o", name.replace(".s", ".o"))
        run("ar", "rcs", "libused.a", "used.o", "other.o")
        run("gcc", "-shared", "-nostdlib", "shared.o", "-o", "libshared.so")
        run("ar", "rcs", "libplain.a", "shared.o")
        Path("script").write_text(SCRIPT)
        for name in ("ld.bfd", "ld.lld"):
            Path(name).symlink_to(bench.linkers["bald"])
        modes = {False: {"reference": [bench.linkers["reference"]], "gnu": [bench.linkers["gnu"]], "bald": [Path("ld.bfd").absolute()]},
                 True: {"reference": [bench.linkers["reference"], "--flavor", "ld.lld"], "lld": [bench.linkers["lld"]],
                        "bald": [Path("ld.lld").absolute()]}}

        def each(lld, *options, fails=False):
            """The standard output and the lines of standard error of each linker in this mode, without its name."""
            out = {}
            for who, command in modes[lld].items():
                p = subprocess.run([*command, "main.o", "-L.", *options, "-o", "out"], text=True, capture_output=True, timeout=30)
                require((p.returncode != 0) == fails, (who, lld, options, p.stderr))
                errors = [re.sub(r"^\S*?(ld\.bfd|ld|bald|link-reference): ", "", row) for row in p.stderr.splitlines()]
                out[who] = p.stdout, errors
            return out

        def same(found, what):
            values = list(found.values())
            require(all(v == values[0] for v in values), (what, found))
            return values[0]

        inputs = ("-lused", "libshared.so")
        for lld in (False, True):
            # The files, in order. GNU ld names archives, and LLD the members that it takes.
            for count in ((1, 2) if not lld else (1,)):
                rows = same({w: o.splitlines() for w, (o, _) in each(lld, "-shared", *["-t"]*count, "libplain.a", "libshared.so", "--defsym=used=both").items()}, "-t")
                require(rows[0] == "main.o" and "libshared.so" in rows, rows)
                expect = ["libplain.a(shared.o)"] if lld else ["libplain.a"] + ["(libplain.a)shared.o"]*(count-1)
                require([r for r in rows if "plain" in r] == expect, (lld, count, rows))
            # LLD also mentions the index of an archive, and tentative definitions twice.
            names = ["both", "tentative", "used", "soft", "shared", "missing", "_start"]
            traced = {}
            for who, (out, errors) in each(lld, *inputs, "--dynamic-linker=/x", *(w for n in names for w in ("-y", n))).items():
                rows = {r for r in (out.splitlines() if lld else errors) if re.search(r"(definition of|reference to) ", r) and "lazy" not in r}
                common = {r.replace("common definition", "definition") for r in rows if "common" in r}
                require(lld or not common, (who, rows))
                traced[who] = rows - (common if lld else set())
            rows = same(traced, "-y")
            mine = {"main.o: definition of both", "main.o: reference to used", "./libused.a(used.o): definition of used", "main.o: reference to shared",
                    f"libshared.so: {'shared ' if lld else ''}definition of shared", f"./libused.a(used.o): {'common ' if lld else ''}definition of tentative"}
            require(mine <= rows, (mine-rows, rows))
            require(not any("missing" in r for r in rows), rows)
            require(each(lld, *inputs, "--dynamic-linker=/x", "--trace-symbol=both")["reference"] ==
                    each(lld, *inputs, "--dynamic-linker=/x", "-yboth")["reference"], lld)
            # Names with their files. GNU ld sorts them, and adds the names that the linker supplies.
            tables = {}
            for who, (out, _) in each(lld, *inputs, "--dynamic-linker=/x", "--cref").items():
                rows = table(out)
                for name in ("_GLOBAL_OFFSET_TABLE_", "_DYNAMIC"):
                    rows.pop(name, None)
                tables[who] = list(rows.items())
            rows = dict(same(tables, "--cref"))
            require(rows["both"] == ["main.o", "./libused.a(used.o)"] and rows["used"] == ["./libused.a(used.o)", "main.o"] and
                    rows["shared"] == ["libshared.so", "main.o"] and "other" not in rows, rows)
            for who, (out, _) in each(lld, *inputs, "--dynamic-linker=/x", "--cref", "-Map=map").items():
                require("Cross Reference" not in out, who)
            require(dict(table("\nCross Reference Table"+Path("map").read_text().partition("\nCross Reference Table")[2])) == rows, "table in the map")
            require("Cross" not in run(*modes[lld]["reference"], "main.o", "-L.", "-lused", "libplain.a", "--cref", "--no-cref", "-o", "out"), "--no-cref")
            # Sections that go away. LLD includes empty ones.
            for options in (["--gc-sections"], ["--no-gc-sections"], ["--gc-sections", "--no-print-gc-sections"]):
                removed = {}
                for who, (out, errors) in each(lld, "libplain.a", *inputs[:1], "--print-gc-sections", *options).items():
                    removed[who] = [r for r in (out.splitlines() if lld else errors) if r.startswith("removing")]
                rows = same(removed, "--print-gc-sections")
                require(bool(rows) == (options == ["--gc-sections"]), (options, rows))
                if rows:
                    require(any(".text.dead" in r and "main.o" in r for r in rows) and not any(".text._start" in r for r in rows), rows)
            # LLD writes a size of nothing in another unit.
            usage = {w: o.replace("0 GB", "0 B").replace(" ", "") for w, (o, _) in
                     each(lld, "libplain.a", *inputs[:1], "-T", "script", "--print-memory-usage").items()}
            text = same(usage, "--print-memory-usage")
            require("odd:8B1000B0.80%" in text and "big:0B1GB0.00%" in text, text)
            require(each(lld, "libplain.a", *inputs[:1], "--print-memory-usage")["reference"][0].count("\n") == 1, "no regions")
        out = each(False, "libplain.a", *inputs[:1], "-T", "script", "--print-memory-usage")
        require(out["reference"][0] == out["gnu"][0], out)

        # The reports about inputs also help with a link that fails, and none of them changes the output.
        for who, (out, errors) in each(False, "-t", "-y", "used", "libplain.a", fails=True).items():
            require("libplain.a" in out.splitlines() and "main.o: reference to used" in errors, (who, out, errors))
        reference = modes[False]["reference"]
        files = ["main.o", "-L.", "libplain.a", "-lused", "-o"]
        run(*reference, *files, "plain")
        run(*reference, *files, "told", "-t", "-y", "used", "--cref")
        require(Path("plain").read_bytes() == Path("told").read_bytes(), "a report changes the output")
        run(*reference, "-r", "main.o", "-t", "-y", "used", "--cref", "-o", "object")
    print("The Lean linker reports the same files, names, sections and regions as GNU ld, LLD and Bald")


if __name__ == "__main__":
    main()
