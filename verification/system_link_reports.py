"""Compare the input, archive, symbol and layout reports of the ELF linkers."""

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


def archives(modes):
    """Compare the complete rows, including a group rescan and an unused archive."""
    for name, code in {
        "root": ".globl _start\n_start: call first; mov %eax,%edi; mov $60,%eax; syscall",
        "first": ".globl first\nfirst: jmp second",
        "second": ".globl second\nsecond: jmp last",
        "last": ".globl last\nlast: mov $37,%eax; ret",
        "unused": ".globl unused\nunused: ret",
    }.items():
        run("as", "-o", name+".o", source=code+'\n.section .note.GNU-stack, "", @progbits\n')
    run("ar", "rcs", "z.a", "last.o", "first.o", "unused.o")
    run("ar", "rcs", "a.a", "second.o")
    run("ar", "rcs", "none.a", "unused.o")
    run("ar", "rcs", "start.a", "root.o")
    run("ar", "rcs", "empty.a")
    run("ar", "rcsT", "thin.a", "first.o", "second.o", "last.o")
    run("ar", "rcs", "chain.a", "first.o", "second.o", "last.o", "unused.o")
    header = "members\textracted\tarchive\n"
    why = "reference\textracted\tsymbol\n"
    first = "root.o\tz.a(first.o)\tfirst\n"
    second = "z.a(first.o)\ta.a(second.o)\tsecond\n"
    last = "a.a(second.o)\tz.a(last.o)\tlast\n"
    forward = ("root.o\tchain.a(first.o)\tfirst\n"
               "chain.a(first.o)\tchain.a(second.o)\tsecond\n"
               "chain.a(second.o)\tchain.a(last.o)\tlast\n")
    group = ["root.o", "none.a", "--start-group", "z.a", "a.a", "--end-group"]
    for lazy, commands in modes.items():
        cases = [
            (group, "1\t0\tnone.a\n3\t2\tz.a\n1\t1\ta.a\n", first + (last+second if lazy else second+last)),
            (["root.o", "chain.a"], "4\t3\tchain.a\n", forward),
            (["root.o", "empty.a", "chain.a", "--gc-sections"],
             ("0\t0\tempty.a\n" if lazy else "")+"4\t3\tchain.a\n", forward),
            (["root.o", "chain.a", "-u", "unused"], "4\t4\tchain.a\n",
             forward+"<internal>\tchain.a(unused.o)\tunused\n"),
            (["root.o", "first.o", "second.o", "last.o"], "", ""),
            (["root.o", "--whole-archive", "chain.a"], "4\t4\tchain.a\n", ""),
        ]
        if lazy:
            cases.append((["chain.a", "root.o"], "4\t3\tchain.a\n", "".join(reversed(forward.splitlines(True)))))
        for inputs, counts, causes in cases:
            for who, command in commands.items():
                # GNU ld has neither option. LLD omits whole archives from its statistics.
                if who == "gnu" or who == "lld" and "--whole-archive" in inputs:
                    continue
                args = [*command, *inputs, "-o", "app"]
                run(*args)
                plain = Path("app").read_bytes()
                context = who, lazy, inputs
                require(subprocess.run(["./app"], timeout=5).returncode == 37, context)
                symbols = [line.split()[-1] for line in run("nm", "-ng", "app").splitlines()]
                require(("unused" in symbols) == ("--whole-archive" in inputs or "-u" in inputs), context)
                require(run(*args, "--print-archive-stats=-") == header+counts, context)
                require(Path("app").read_bytes() == plain, context)
                for path in ("counts", "causes"):
                    Path(path).unlink(missing_ok=True)
                run(*args, "--print-archive-stats=counts", "--why-extract=causes")
                for path, expected in (("counts", header+counts), ("causes", why+causes)):
                    actual = Path(path).read_bytes()
                    require(actual == expected.encode(), (context, expected, actual))
                # Bald in LLD mode can lay out recursive pulls in a different order with --why-extract.
                if Path("app").read_bytes() != plain:
                    require(who == "bald" and lazy and inputs == group, context)
                    require(symbols == ["_start", "first", "last", "second"], symbols)
                    reported = [line.split()[-1] for line in run("nm", "-ng", "app").splitlines()]
                    require(reported == ["_start", "first", "second", "last"], reported)
                require(subprocess.run(["./app"], timeout=5).returncode == 37, context)
        ref = commands["reference"]
        require(run(*ref, *group, "--print-archive-stats", "-") == header+cases[0][1], lazy)
        require(run(*ref, *group, "--why-extract=-") == why+cases[0][2], lazy)
        require(run(*ref, *group, "--why-extract", "-", "--print-archive-stats=-") ==
                why+cases[0][2]+header+cases[0][1], lazy)
        for who in ("bald", "reference"):
            result = run(*commands[who], "start.a", "chain.a", "--why-extract=-", "-o", "entry")
            root = ("--entry" if lazy else "<internal>")+"\tstart.a(root.o)\t_start\n"
            chain = forward.replace("root.o", "start.a(root.o)")
            expected = "".join(reversed(chain.splitlines(True)))+root if lazy else root+chain
            require(result == why+expected, (who, lazy, result))
        run(*ref, "root.o", "thin.a", "--why-extract=-", failure="thin archive")
        run(*ref, "-r", "root.o", "chain.a", "--print-archive-stats=-", failure="system link stages")
        run(*ref, *group, "--why-extract=", failure="empty report path")
        run(*ref, *group, "--print-archive-stats", failure="missing argument")
        run(*ref, *group, "--why-extract=./a.out", failure="already in use")
        run(*ref, "root.o", "chain.a", "chain.a", "--print-archive-stats=-", failure="ambiguous member")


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

        archives(modes)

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
