"""Placement scripts for programs and libraries of the installed system.

GNU ld prints a default script for each kind of output. Programs linked with
those scripts, and with small scripts for single features, must behave as they
do after GNU ld, LLD and Bald."""

import copy
import os
from pathlib import Path
import re
import struct
import subprocess

from link_reference_tools import require, run
from system_link import CLIENT, CXX, LOADER, PLUGIN, PROVIDER, SORT, START, WORK, compare, compile_all, drive, observe

# Compiler flags and the driver flag of each kind of program.
KINDS = {"pie": ("-fPIE", "-pie"), "no-pie": ("-fno-pie", "-no-pie"),
         "static-pie": ("-fPIE", "-static-pie"), "static": ("-fno-pie", "-static")}


def default(kind, *flags):
    """The script that GNU ld would use for this kind of output."""
    kind = {"pie": ["-pie"], "static-pie": ["-pie"], "shared": ["-shared"]}.get(kind, [])
    text = run("ld.bfd", *kind, *flags, "--verbose")
    return text.split("="*50)[1].strip("=\n") + "\n"


def like_gnu(bench, where):
    """Run Bald under GNU ld's name. Its usual rules are those of LLD, which
    gives read-only data and code their own segments even on one page."""
    link = where/"ld.bfd"
    link.symlink_to(bench.linkers["bald"])
    bench = copy.copy(bench)
    bench.linkers = {**bench.linkers, "bald": link}
    return bench


def defaults(clang):
    """Every default script with programs that use most kinds of sections."""
    variants = {"": [], "-now": ["-z", "now"], "-together": ["-z", "noseparate-code"], "-norelro": ["-z", "norelro"]}
    for kind, (cflag, link) in KINDS.items():
        for tag, options in variants.items():
            for name, cc, sources, flags in (("stdio", "gcc", [SORT, WORK], ["-O2"]), ("start", "gcc", [START], ["-fcommon"]),
                                             ("clang", clang, [SORT, WORK], ["-O2"]), ("cxx", "g++", [CXX], ["-O2"])):
                if tag and name != "stdio":
                    continue

                def case(bench, where, kind=kind, cflag=cflag, link=link, options=options, cc=cc, sources=sources, flags=flags):
                    bench = like_gnu(bench, where)
                    script = where/"default.ld"
                    script.write_text(default(kind, *options))
                    objects = compile_all(cc, sources, [cflag, *flags], where)
                    pass_on = [f"-Wl,{','.join(options)}"] if options else []
                    # LLD 18 stops at the (INFO) type that GNU ld 2.42 prints.
                    compare(bench, where, lambda who, out: bench.link(
                        who, out, cc, link, *objects, *pass_on, "-lm", "-pthread", f"-Wl,-T,{script}"), skip=("lld",))
                    segments = run("readelf", "-lW", str(where/"reference.out"))
                    require(("GNU_RELRO" in segments) == ("norelro" not in options), segments)

                yield f"default-{kind}{tag}-{name}", case


def shared(bench, where):
    """Libraries from the default -shared script, linked against and loaded."""
    bench = like_gnu(bench, where)
    script, program = where/"shared.ld", where/"pie.ld"
    script.write_text(default("shared"))
    program.write_text(default("pie"))
    provider = compile_all("gcc", [PROVIDER], ["-fPIC", "-O2"], where)
    here = where/"client"
    here.mkdir()
    client = compile_all("gcc", [CLIENT], ["-fPIE", "-O2"], here)

    def make(who, out):
        libs = where/who
        libs.mkdir()
        bench.link(who, libs/"libprovider.so", "gcc", "-shared", *provider, f"-Wl,-T,{script}")
        bench.link(who, out, "gcc", "-pie", *client, f"-L{libs}", "-lprovider", f"-Wl,-rpath,{libs}", f"-Wl,-T,{program}")

    compare(bench, where, make, envs=({}, {"LD_BIND_NOW": "1"}), skip=("lld",))
    host, source = where/"host", where/"host.c"
    source.write_text(LOADER)
    run("gcc", str(source), "-o", str(host))
    here = where/"plugin"
    here.mkdir()
    objects = compile_all("gcc", [PLUGIN], ["-fPIC", "-O2"], here)
    seen = {}
    for who in ("reference", "gnu", "bald"):
        bench.link(who, here/f"{who}.so", "gcc", "-shared", *objects, f"-Wl,-T,{script}")
        seen[who] = observe(host, str(here/f"{who}.so"))
    require(seen["reference"][0] == 0 and all(v == seen["reference"] for v in seen.values()), seen)


# Program headers, regions of the image and symbols of the script's own.
SEGMENTS = """
ENTRY(_start)
PHDRS {
  table PT_PHDR PHDRS FLAGS(4);
  interp PT_INTERP;
  text PT_LOAD FILEHDR PHDRS FLAGS(5);
  data PT_LOAD FLAGS(6);
  dynamic PT_DYNAMIC;
  note PT_NOTE;
  tls PT_TLS;
  frames PT_GNU_EH_FRAME;
  stack PT_GNU_STACK FLAGS(6);
  relro PT_GNU_RELRO;
}
SECTIONS {
  . = %s + SIZEOF_HEADERS;
  .interp : { *(.interp) } :text :interp
  .note : { *(.note.gnu.build-id) *(.note.ABI-tag) } :text :note
  .note.gnu.property : { *(.note.gnu.property) } :text
  .gnu.hash : { *(.gnu.hash) *(.hash) }
  .dynsym : { *(.dynsym) }
  .dynstr : { *(.dynstr) }
  .gnu.version : { *(.gnu.version) }
  .gnu.version_r : { *(.gnu.version_r) }
  .rela.dyn : { *(.rela.dyn .rela.init .rela.text .rela.data .rela.got .rela.bss .rela.ifunc) }
  .rela.plt : { *(.rela.plt) PROVIDE_HIDDEN(__rela_iplt_start = .); *(.rela.iplt) PROVIDE_HIDDEN(__rela_iplt_end = .); }
  .init : { KEEP(*(.init)) }
  .plt : { *(.plt) *(.iplt) }
  .plt.got : { *(.plt.got) }
  .plt.sec : { *(.plt.sec) }
  .text : { *(.text.startup) *(.text .text.*) }
  .fini : { KEEP(*(.fini)) }
  .rodata : { *(.rodata .rodata.*) *(.gcc_except_table*) }
  .eh_frame_hdr : { *(.eh_frame_hdr) } :text :frames
  .eh_frame : { KEEP(*(.eh_frame)) } :text
  . = ALIGN(0x1000);
  .tdata : { *(.tdata .tdata.*) } :data :tls :relro
  .tbss : { *(.tbss .tbss.*) } :data :tls :relro
  .arrays : {
    PROVIDE_HIDDEN(__preinit_array_start = .); KEEP(*(.preinit_array)) PROVIDE_HIDDEN(__preinit_array_end = .);
  } :data :relro
  .init_array : {
    PROVIDE_HIDDEN(__init_array_start = .);
    KEEP(*(SORT_BY_INIT_PRIORITY(.init_array.*))) KEEP(*(.init_array))
    PROVIDE_HIDDEN(__init_array_end = .);
  }
  .fini_array : {
    PROVIDE_HIDDEN(__fini_array_start = .); KEEP(*(.fini_array*)) PROVIDE_HIDDEN(__fini_array_end = .);
  }
  .data.rel.ro : { *(.data.rel.ro .data.rel.ro.*) }
  .got : { *(.got) }
  .dynamic : { *(.dynamic) . = ALIGN(0x1000); } :data :dynamic :relro
  .got.plt : { *(.got.plt) } :data
  .data : { *(.data .data.*) }
  .registry : { KEEP(*(registry)) }
  .bss : { *(.dynbss) *(.bss .bss.*) *(COMMON) }
  _end = .;
}
"""
SPAN = r"""
#define _GNU_SOURCE
#include <link.h>
#include <stdio.h>
#include <string.h>
extern const ElfW(Ehdr) __ehdr_start;
static int visit(struct dl_phdr_info *info, size_t size, void *data) {
    if (data) return 0;
    int kinds = 0;
    for (int i = 0; i < info->dlpi_phnum; i++) {
        const ElfW(Phdr) *p = &info->dlpi_phdr[i];
        if (p->p_type == PT_LOAD) kinds += 100;
        if (p->p_type == PT_TLS) kinds++;
    }
    printf("%d\n", kinds);
    return 1;
}
__thread int counter = 4;
static const char *const names[] = {"a", "b"};
int main(void) {
    dl_iterate_phdr(visit, 0);
    printf("%d %s %d\n", memcmp(&__ehdr_start, "\177ELF", 4), names[1], counter);
    return 3;
}
"""


def segments(bench, where):
    """PHDRS in dynamic, position independent and static programs."""
    for kind, (cflag, link) in KINDS.items():
        here = where/kind
        here.mkdir()
        objects = compile_all("gcc", [SPAN], ["-O2", cflag], here)
        script = here/"phdrs.ld"
        text = SEGMENTS % ("0" if "pie" in kind and kind != "no-pie" else "0x400000")
        if "static" in kind:
            text = re.sub(r"  (table|interp) PT.*\n", "", text).replace(" :interp", "")
        if kind == "static":
            text = text.replace("  dynamic PT_DYNAMIC;\n", "").replace(" :dynamic", "").replace(" :frames", "")
            text = text.replace("  frames PT_GNU_EH_FRAME;\n", "")
        script.write_text(text)
        # LLD keeps the IRELATIVE relocations of a static program out of .rela.plt.
        out = compare(bench, here, lambda who, out: bench.link(who, out, "gcc", link, *objects, f"-Wl,-T,{script}"),
                      skip=("lld",) if "static" in kind else ())
        rows = re.findall(r"^  ([A-Z_]+) +0x", run("readelf", "-lW", str(out)), re.MULTILINE)
        require(rows.count("LOAD") == 2 and rows[-1] == "GNU_RELRO", rows)


# One symbol for each kind of value, and one for each way to define it.
VALUES = r"""
#include <stdio.h>
extern char first[], last[], image[], forward[], fixed[], length[], beyond[], mine[], offered[] __attribute__((weak));
extern char quiet[] __attribute__((weak));
extern const int table[];
extern const unsigned char words[];
__attribute__((section(".values"), used)) int one = 1;
__attribute__((section(".values"), used)) int two = 2;
__attribute__((section(".late"), used)) int late = 9;
int override = 44;
int main(void) {
    printf("%d %d %ld %ld\n", *(int *)first, ((int *)last)[-1], (long)(last-first), (long)(beyond-last));
    printf("%lx %ld\n", (unsigned long)fixed, (long)length);
    printf("%d\n", *(int *)forward);
    printf("%d %d %d\n", image < first, *(int *)mine, offered == 0);
    for (int i = 0; i < 16; i++) printf("%02x", words[i]);
    printf("\n%d\n", quiet != 0);
    return 0;
}
"""
ASSIGN = """
SECTIONS {
  .extra : ALIGN(64) {
    first = .;
    KEEP(*(.values))
    last = ABSOLUTE(.) - 0;
    . = ALIGN(16);
    beyond = .;
    words = .;
    FILL(0xabcd) BYTE(1) SHORT(0x203) . = . + 5; LONG(LOADADDR(.extra) - ADDR(.extra)) LONG(SIZEOF(.extra))
  }
  image = __executable_start;
  forward = ADDR(.tail);
  .tail : { *(.late) }
  mine = override;
  PROVIDE(override = 0x1234);
  PROVIDE(quiet = first);
  PROVIDE(unused = missing_symbol);
  ASSERT(SIZEOF(.extra) == 32, "wrong size")
  ASSERT(last - first == 8, "wrong distance")
} INSERT AFTER .data;
"""


def symbols(bench, where):
    """Labels, forward references, defaults and generated data. INSERT adds
    them to the usual layout."""
    text = ASSIGN.replace("last = ABSOLUTE(.) - 0;", "last = .;")
    for kind, (cflag, link) in KINDS.items():
        here = where/kind
        here.mkdir()
        # An absolute address needs a GOT entry in position independent code.
        pic = ["-fPIC"] if "-fPIE" == cflag else [cflag]
        objects = compile_all("gcc", [VALUES], ["-O1", "-fno-toplevel-reorder", *pic], here)
        script = here/"extra.ld"
        script.write_text("fixed = 0x1230 + 4;\n" + text.replace("  forward", "  length = SIZEOF(.extra);\n  forward"))

        def make(who, out):
            bench.link(who, out, "gcc", link, *objects, f"-Wl,-T,{script}")

        # In a PIE, GNU ld adds the load address to absolute symbols too.
        out = compare(bench, here, make, skip=("lld", "gnu") if pic == ["-fPIC"] else ("lld",))
        require(observe(out)[1].startswith(b"1 2 8 8\n1234 32\n9\n1 44 1\n0103"), observe(out))
        # Labels move with the program, unlike numbers and distances.
        types = {row.split()[-1]: row.split()[-2] for row in run("nm", str(out)).splitlines()}
        require((types["fixed"], types["length"], types["first"], types["forward"]) == ("A", "A", "D", "D"), types)
        require("unused" not in types, "an unused PROVIDE made a symbol")


EXPORTS = """
SECTIONS {
  . = SIZEOF_HEADERS;
  .text : { *(.text .text.*) }
  . = ALIGN(0x1000);
  .data : { table_start = .; KEEP(*(.table)) table_stop = .; HIDDEN(secret = .); *(.data .data.*) }
  count = (table_stop - table_start) / 4;
  .bss : { *(.bss .bss.*) }
}
"""


def exports(bench, where):
    """A library exports the symbols of its script, unless they are hidden."""
    library = compile_all("gcc", ["__attribute__((section(\".table\"))) int row[3] = {4, 5, 6}; int f(void) { return row[1]; }"],
                          ["-fPIC", "-O2"], where)
    here = where/"client"
    here.mkdir()
    client = compile_all("gcc", ["extern int table_start[], table_stop[]; extern char count[]; int f(void);"
                                 "int main(void) { return f()*10 + (table_stop - table_start)*2 + (int)(long)count + table_start[2]; }"],
                         ["-fPIC"], here)
    script = where/"exports.ld"
    script.write_text(EXPORTS)

    def make(who, out):
        libs = where/who
        libs.mkdir()
        bench.link(who, libs/"libtable.so", "gcc", "-shared", "-nostdlib", *library, f"-Wl,-T,{script}")
        names = run("nm", "-D", "--defined-only", str(libs/"libtable.so"))
        require("table_start" in names and "count" in names and "secret" not in names, (who, names))
        bench.link(who, out, "gcc", *client, f"-L{libs}", "-ltable", f"-Wl,-rpath,{libs}")

    # LLD puts the writable .dynamic on the read-only page of the code.
    require(observe(compare(bench, where, make, skip=("lld",)))[0] == 50+6+3+6, "wrong status")


UNUSED = r"""
#include <stdio.h>
__attribute__((section(".keep.a"))) int kept = 5;
__attribute__((section(".drop.a"))) int dropped = 6;
__attribute__((section(".junk"), used)) static int junk = 7;
extern int marks[], end_marks[];
int main(void) { printf("%d\n", (int)(end_marks - marks)); return marks[0]; }
"""


def collection(bench, where):
    """KEEP, /DISCARD/ and the policies for sections that no rule names."""
    objects = compile_all("gcc", [UNUSED], ["-fPIC", "-ffunction-sections", "-fdata-sections"], where)
    script = where/"gc.ld"
    script.write_text("SECTIONS { /DISCARD/ : { *(.junk) *(.comment) *(.note.gnu.property) }\n"
                      " .marks : { marks = .; KEEP(*(.keep.*)) *(.drop.*) end_marks = .; } } INSERT AFTER .data;\n")
    out = compare(bench, where, lambda who, out: bench.link(
        who, out, "gcc", "-pie", *objects, "-Wl,--gc-sections", f"-Wl,-T,{script}"))
    names = run("readelf", "-SW", str(out))
    require(".junk" not in names and ".comment" not in names and ".note.gnu.property" not in names, names)
    require(observe(out)[:2] == (5, b"1\n"), observe(out))
    script.write_text(default("pie"))
    odd = where/"odd"
    odd.mkdir()
    objects = compile_all("gcc", ["__attribute__((section(\"odd\"), used)) int x = 1; int main(void) { return x; }"], [], odd)
    target = where/"policy"
    argv = bench.argv("gcc", "-pie", *objects, f"-Wl,-T,{script}", "-o", str(target))
    for policy in ("place", "warn", "error"):
        p = subprocess.run([bench.linkers["reference"], *argv, f"--orphan-handling={policy}"], text=True, capture_output=True)
        require((p.returncode == 0) == (policy != "error"), (policy, p.stderr))
        require(("orphan section" in p.stderr) == (policy != "place"), (policy, p.stderr))
        if policy != "error":
            require(observe(target)[0] == 1, policy)


# Initial data lies behind the code in ROM. The program copies nothing,
# but reads the addresses that startup code would use.
BANKS = """
ENTRY(_start)
MEMORY {
  ROM (rx) : ORIGIN = 0x400000, LENGTH = 1M
  RAM (rw!x) : ORIGIN = 0x800000, LENGTH = 1M
}
REGION_ALIAS("FAST", RAM)
SECTIONS {
  .head : { . = . + SIZEOF_HEADERS; } >ROM
  .text : { *(.init) *(.plt*) *(.text .text.*) *(.fini) } >ROM
  .rodata : { *(.rodata .rodata.*) } >ROM
  .eh_frame : { *(.eh_frame) } >ROM
  .rela.plt : { __rela_iplt_start = .; *(.rela.iplt) __rela_iplt_end = .; } >ROM
  __libc_subfreeres : { *(__libc_subfreeres) } >ROM
  .got.plt : { *(.got.plt) } >FAST AT>ROM
  .data : { ram = .; *(.data .data.*) } >FAST AT>ROM
  stored = LOADADDR(.data);
  .bss : { *(.bss .bss.*) *(COMMON) } >FAST AT>ROM
  used = LENGTH(RAM) - SIZEOF(.data) > 0;
}
"""


def physical(path):
    """Virtual and physical address and sizes of each load segment."""
    data = Path(path).read_bytes()
    at, count = struct.unpack_from("<Q", data, 32)[0], struct.unpack_from("<H", data, 56)[0]
    rows = [struct.unpack_from("<IIQQQQQQ", data, at+56*i) for i in range(count)]
    return [(r[3], r[4], r[5], r[6]) for r in rows if r[0] == 1]


def banks(bench, where):
    """MEMORY with separate load addresses, in an image with its own entry."""
    code = ("extern char ram[], stored[]; int value = 0x1234; int zero[4];\n"
            "extern void lone(void) __attribute__((weak));\n"
            "static int chosen(void) { return 1; } static void *pick(void) { return chosen; }\n"
            "int which(void) __attribute__((ifunc(\"pick\")));\n"
            "void _start(void) { __asm__ volatile(\"syscall\" : : \"a\"(60), \"D\"(value == 0x1234 && !zero[1] && !lone"
            " && stored != ram ? 23 : 1)); which(); }\n")
    objects = compile_all("gcc", [code], ["-fno-pie", "-ffreestanding", "-fno-stack-protector"], where)
    script = where/"banks.ld"
    script.write_text(BANKS)
    seen = {}
    for who in ("reference", "gnu"):
        out = where/f"{who}.out"
        run(bench.linkers[who], "-static", "-T", str(script), *objects, "-o", str(out))
        # Linux ignores physical addresses. GNU ld gives .bss a second mapping
        # of the page that holds .data, which then reads as zero.
        require(who == "gnu" or observe(out)[0] == 23, who)
        seen[who] = [(v, p) for v, p, size, _ in physical(out) if v >= 0x800000 and size]
    require(seen["reference"][0][0] == seen["gnu"][0][0] == 0x800000, seen)
    require(all(0x400000 < p < 0x500000 for rows in seen.values() for _, p in rows), seen)


TABLED = """
int far = 40;
int *volatile place = &far;
void _start(void) { __asm__ volatile("syscall" : : "a"(60), "D"(far + 2 + (place != &far))); }
"""


def freestanding(bench, where):
    """PHDRS for a program without a C library whose code uses the GOT."""
    objects = compile_all("gcc", [TABLED], ["-fPIC", "-O1", "-fno-stack-protector"], where)
    script = where/"table.ld"
    script.write_text("""ENTRY(_start)
PHDRS { code PT_LOAD FILEHDR PHDRS FLAGS(5); ram PT_LOAD FLAGS(6); stack PT_GNU_STACK FLAGS(6); }
SECTIONS {
  . = 0x400000 + SIZEOF_HEADERS;
  .text : { *(.text) *(.rodata*) *(.eh_frame) *(.note.gnu.property) } :code
  . = ALIGN(4096);
  .data : { *(.data*) *(.got) *(.got.plt) } :ram
  .bss : { *(.bss) }
}
""")

    def make(who, out):
        run(bench.linkers[who], "-static", "-T", str(script), *objects, "-o", str(out))

    require(observe(compare(bench, where, make))[0] == 42, "wrong status")


def pinned(bench, where):
    """A PIE whose script starts at another address than zero stays there with GNU ld, which writes a file of type EXEC. With LLD's rules it can still move.
    A static PIE of glibc then crashes with every linker, because it takes the address of its first byte for the distance that it moved."""
    gnu = like_gnu(bench, where)
    for kind in ("pie", "static-pie"):
        flag, link = KINDS[kind]
        here = where/kind
        here.mkdir()
        script = here/"high.ld"
        script.write_text(default(kind).replace('SEGMENT_START("text-segment", 0)', "0x400000"))
        require("0x400000" in script.read_text(), script.read_text())
        objects = compile_all("gcc", [SORT, WORK], [flag, "-O2"], here)

        def make(who, out, *more, by=gnu):
            by.link(who, out, "gcc", link, *objects, "-lm", "-pthread", f"-Wl,-T,{script}", *more)
            return out

        def known(out):
            return next(k for k in ("EXEC", "DYN") if k in run("readelf", "-h", str(out)))

        if kind == "pie":
            compare(gnu, here, make, skip=("lld",))
        seen = {who: known(make(who, here/f"{who}.out")) for who in ("reference", "gnu", "bald")}
        require(set(seen.values()) == {"EXEC"}, (kind, seen))
        moves = make("reference", here/"moves", "-Wl,--flavor=ld.lld", by=bench)
        require(known(moves) == "DYN" and (kind == "static-pie" or observe(moves) == observe(here/"gnu.out")), kind)


def thread_start(bench, where):
    """Zero-filled thread-local storage moves the location counter to its own start, since its alignment counts, and no further."""
    gnu = like_gnu(bench, where)
    (where/"s.ld").write_text("SECTIONS { . = SIZEOF_HEADERS; .text : { *(.text) } . = ALIGN(4096); .tdata : { *(.tdata) } .tbss : { *(.tbss) } at = .; .data : { *(.data) } }")
    objects = compile_all("gcc", ["_Thread_local int a __attribute__((aligned(8192))) = 3; _Thread_local char b[64] __attribute__((aligned(8192))); int x = 1;"
                                  "extern char at[]; char *f(void) { return at; }"], ["-fPIC"], where)
    seen = {}
    for who in ("reference", "gnu", "bald"):
        gnu.link(who, where/who, "gcc", "-shared", "-nostdlib", *objects, f"-Wl,-T,{where/'s.ld'}")
        rows = {r[0]: int(r[1], 16) for r in re.findall(r"\] (\.\S+) +\S+ +([0-9a-f]{16}) ", run("readelf", "-SW", str(where/who)))}
        seen[who] = rows[".data"]-rows[".tbss"], rows[".tbss"]-rows[".tdata"]
    require(set(seen.values()) == {(0, 16384-8192)}, seen)


def repairs(bench, where):
    """An edited program from its earlier file, in both archive orders."""
    script = where/"pie.ld"
    script.write_text(default("pie"))
    code = "#include <stdio.h>\nint row[] = {%d, 2}; int main(void) { printf(\"%%d\\n\", row[0]*%d); return 0; }"
    for flavor in ("ld.bfd", "ld.lld"):
        previous = None
        for step, values in enumerate(((5, 1), (6, 1), (6, 3))):
            here = where/f"{flavor}-{step}"
            here.mkdir()
            objects = compile_all("gcc", [code % values], ["-fPIE"], here)
            fresh, repaired = here/"fresh", here/"repaired"
            link = ["gcc", "-pie", *objects, f"-Wl,-T,{script},--flavor={flavor}"]
            bench.link("reference", fresh, *link)
            if previous:
                bench.link("reference", repaired, *link, f"-Wl,--repair={previous}")
                require(repaired.read_bytes() == fresh.read_bytes(), (flavor, step))
            require(observe(fresh)[1] == b"%d\n" % (values[0]*values[1]), (flavor, step))
            previous = fresh


def refusals(bench, where):
    """Each message names the cause, and a failed link leaves no output."""
    objects = compile_all("gcc", ["__attribute__((section(\"solid\"))) int full = 3; int main(void) { return full; }"], ["-fPIE"], where)
    script = where/"bad.ld"
    base = default("pie")

    def refuse(text, body, *flags, link="-pie"):
        script.write_text(body)
        out = where/"out"
        argv = bench.argv("gcc", link, *objects, f"-Wl,-T,{script}", *flags, "-o", str(out))
        p = subprocess.run([bench.linkers["reference"], *argv], text=True, capture_output=True)
        require(p.returncode == 1 and text in p.stderr, (text, p.returncode, p.stderr))
        require(not out.exists(), "a failed link wrote its output")

    def insert(body):
        return "SECTIONS { " + body + " } INSERT AFTER .data;\n"

    refuse(".dynsym needs an output section of its own", base.replace("*(.dynstr)", "").replace("*(.dynsym)", "*(.dynsym) *(.dynstr)"))
    refuse("too big", base + "ASSERT(_end < 0x100, \"too big\")\n")
    refuse("cannot evaluate lost = nowhere", insert("lost = nowhere;"))
    refuse("backwards", insert("late : { *(solid) . = 0; }"))
    refuse("overlaps", insert("late ADDR(.data) : { *(solid) }"))
    refuse("NOLOAD", insert("late (NOLOAD) : { *(solid) }"))
    refuse("discarded section", insert("/DISCARD/ : { *(solid) }"))
    refuse("/DISCARD/ takes .dynsym", insert("/DISCARD/ : { *(.dynsym) }"))
    refuse("missing section .nowhere", "SECTIONS { a = 1; .x : { *(.x) } } INSERT AFTER .nowhere;\n")
    refuse("a loader would map its members over each other", insert("late : { *(late) } OVERLAY : { .a { *(.a) } .b { *(.b) } }"))
    refuse("unknown segment", "PHDRS { a PT_LOAD; }\n" + insert("late : { *(solid) } :b"))
    refuse("PT_LOAD segments", "PHDRS { a PT_LOAD; }\n" + base)
    refuse("does not fit in region R", "MEMORY { R (rwx) : ORIGIN = 0x100000, LENGTH = 2 }\n" + base.replace(
        "_edata = .;", "late : { *(solid) } >R\n _edata = .;"))
    refuse("does not settle", insert("late : { *(solid) . = . + SIZEOF(late); }"))
    refuse("unsupported statement", insert("late : { *(solid) } bogus (words);"))


def collect(options):
    cases = {f.__name__: f for f in (shared, segments, symbols, exports, collection, banks, freestanding, pinned, thread_start, repairs, refusals)}
    cases.update(defaults(options.clang))
    return cases


if __name__ == "__main__":
    os.environ.pop("LD_BIND_NOW", None)
    drive(collect, "placement script")
