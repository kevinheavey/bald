"""Same-address data exports must remain aliases after a PIE COPY."""

from pathlib import Path
import struct

from link_dynamic import damaged, sections
from link_dynamic_objects import compile_c, link
from link_dynamic_scope import execute
from link_libc import INTERP
from link_reference_tools import assemble, compare_file, rela_entries, require, run, symbol_name


SOURCE = """
volatile long count = 7;
extern volatile long twin __attribute__((alias("count")));
extern volatile long weak_name __attribute__((weak,alias("count")));
long read_twin(void) { return twin; }
long read_count(void) { return count; }
"""

PIE = ["-pie", "--dynamic-linker", INTERP, "-rpath", "$ORIGIN"]


def entry(name, body):
    return assemble(name, ".text\n.globl _start\n_start:\n" + body + """
    mov %eax,%edi
    mov $60,%eax
    syscall
""")


def inspect(path):
    data = path.read_bytes()
    table = sections(data)
    start, size = table[".dynsym"]
    result = {}
    for i in range(1, size//24):
        _, info, _, section, addr, n = struct.unpack_from("<IBBHQQ", data, start+24*i)
        if info % 16 != 1 or not section:
            continue
        name = symbol_name(data, table, i, True)
        require(name not in result, (path, name))
        result[name] = (addr, n, info//16, i)
    sites = [p for _, p, k, _, _ in rela_entries(data, table, ".rela.dyn") if k == 5]
    require(sites == [result[b"count"][0]], (path, sites, result))
    return result


def objects(path):
    rows = [line.split() for line in run("readelf", "-WsD", path).splitlines()]
    pairs = [(r[7], int(r[1], 16)) for r in rows if len(r) >= 8 and r[3] == "OBJECT" and r[6] != "ABS"]
    require(len(dict(pairs)) == len(pairs), (path, pairs))
    return dict(pairs)


def check_pair(app, shared):
    names = objects(app)
    require(set(names) == {"count@V1", "count@V2", "twin"}, names)
    require(names["twin"] == names["count@V2"], names)
    require((names["count@V1"] == names["count@V2"]) == shared, names)
    data = app.read_bytes()
    sites = [p for _, p, k, _, _ in rela_entries(data, sections(data), ".rela.dyn") if k == 5]
    require(sorted(sites) == sorted(set(names.values())), (sites, names))


def version_pairs(ref, bald):
    # Two versions of the same spelling can share storage, live apart
    # in one library, or have identical st_value in different libraries.
    old = """
.globl old
.type old,@object
.size old,8
.symver old,count@V1,remove
old:
"""
    current = """
.globl current, twin
.type current,@object
.type twin,@object
current:
twin: .quad 7
.size current,8
.size twin,8
.symver current,count@@V2,remove
"""
    separate = old + ".quad 11\n"
    Path("pair.map").write_text("V1 {}; V2 {} V1;")
    for name, source in [("equal", old+current), ("apart", separate+current),
                         ("first", separate), ("last", current)]:
        obj = assemble(name, ".data\n" + source)
        lib = name+".so"
        link(ref, lib, ["-shared", "-soname", lib, "--version-script=pair.map", obj])
    require(objects("first.so")["count@V1"] == objects("last.so")["count@@V2"], "expected equal st_value")
    for store, read, initial in [("previous", "count", 7), ("count", "previous", 11)]:
        caller = entry("paired", f"""
    .symver previous,count@V1
    movq $42,{store}(%rip)
    mov {read}(%rip),%eax
""")
        for libs in [["equal.so"], ["apart.so"], ["first.so", "last.so"], ["last.so", "first.so"]]:
            shared = libs == ["equal.so"]
            args = ["--gc-sections", *PIE, caller, *libs]
            for tool in [ref] + ([bald] if bald else []):
                for mode in ["ld.bfd", "ld.lld"]:
                    flags = ["--flavor", mode]
                    app = Path("paired-app")
                    app.unlink(missing_ok=True)
                    run(tool, *flags, "-o", app, *args)
                    if tool == ref:
                        compare_file(ref, app, *flags, *args)
                    execute(app, 42 if shared else initial)
                    check_pair(app, shared)


def aliases(ref, bald):
    version_pairs(ref, bald)
    compile_c("gcc", "names.o", SOURCE)
    compile_c("gcc", "shadow.o", "long twin=42;")
    link(ref, "shadow.so", ["-shared", "-soname", "shadow.so", "shadow.o"])
    Path("names.map").write_text("BASE { global: count; }; OTHER { global: twin; weak_name; };")
    store = "    movq $42,count(%rip)\n"
    entry("through", store + "    call read_twin@PLT")
    entry("both", store + "    mov twin(%rip),%eax")
    entry("got", store + "    mov twin@GOTPCREL(%rip),%rax\n    mov (%rax),%eax")
    entry("weak", "    movq $42,weak_name(%rip)\n    call read_count@PLT")
    entry("shadow-entry", "    movq $29,count(%rip)\n    call read_twin@PLT")
    tools = [ref, "ld.bfd", "ld.lld"] + ([bald] if bald else [])
    for version in [False, True]:
        extra = ["--version-script=names.map"] if version else []
        Path("names.so").unlink(missing_ok=True)
        link(ref, "names.so", ["-shared", "-soname", "names.so", *extra, "names.o"])
        for tool in tools:
            for mode in ([tool] if tool in ("ld.bfd", "ld.lld") else ["ld.bfd", "ld.lld"]):
                flags = [] if tool == mode else ["--flavor", mode]
                for case in ["through", "both", "got", "weak", "regular", "earlier"]:
                    shadow = case in ["regular", "earlier"]
                    # GNU ld only joins the aliases of a strong name that the program uses, so the library reads its own data.
                    if shadow and version or tool == "ld.bfd" and not shadow:
                        continue
                    obj = "shadow-entry.o" if shadow else case+".o"
                    overrides = {"regular": ["shadow.o"], "earlier": ["shadow.so"]}
                    args = [*PIE, obj, *overrides.get(case, []), "names.so"]
                    app = Path("alias-app")
                    app.unlink(missing_ok=True)
                    run(tool, *flags, "-o", app, *args)
                    if tool == ref:
                        compare_file(ref, app, *flags, *args)
                    # LLD also publishes the copy by a name that an earlier library defines. Bald does not.
                    taken = case == "earlier" and mode == "ld.lld" and tool != bald
                    execute(app, 29 if taken else 42)
                    rows = inspect(app)
                    addr = rows[b"count"][0]
                    require(rows[b"weak_name"][:2] == (addr, 8), (tool, case, rows))
                    if case != "weak" or tool == ref:
                        require(rows[b"weak_name"][2] == 2, (tool, case, rows))
                    if shadow:
                        require((rows.get(b"twin", (None,))[0] == addr) == taken, (tool, case, rows))
                        continue
                    require(rows[b"twin"][:3] == (addr, 8, 1), (tool, case, rows))
                    if version:
                        versions = run("readelf", "-WV", app)
                        require("BASE" in versions and "OTHER" in versions, versions)
                    if tool == ref and case == "through" and mode == "ld.bfd":
                        i = rows[b"twin"][3]
                        for delta in [4, 8, 16]:
                            damaged(ref, app, args, ".dynsym", i*24+delta, "link-reference: ")
                        if version:
                            damaged(ref, app, args, ".gnu.version", i*2, "missing copy of `twin'")

    # A larger alias needs the whole source copied even when the only
    # direct use is of the first word. Keep the two st_size fields.
    assemble("sizes", """
.data
.globl count, twin
.type count,@object
.type twin,@object
count:
twin: .quad 7,42
.size count,8
.size twin,16
.text
.globl read_twin
.type read_twin,@function
read_twin: mov twin@GOTPCREL(%rip),%rax
    mov 8(%rax),%rax
    ret
""")
    link(ref, "sizes.so", ["-shared", "-soname", "sizes.so", "sizes.o"])
    app = Path("alias-sizes")
    # LLD copies only the first word.
    for tool in ["ld.bfd", ref] + ([bald] if bald else []):
        run(tool, "-o", app, *PIE, "through.o", "sizes.so")
        execute(app)
    link(ref, app, [*PIE, "through.o", "sizes.so"])
    rows = inspect(app)
    require(rows[b"count"][1] == 8 and rows[b"twin"][1] == 16, rows)
