"""Check the option list of the reference, and what its options do."""

import argparse
from concurrent.futures import ThreadPoolExecutor
from contextlib import chdir
from itertools import product
from pathlib import Path
import re
import subprocess
import tempfile

from link_reference_tools import require, run
from system_link import Bench, compile_all, observe

ROOT = Path(__file__).resolve().parents[1]
CRATES = ROOT/"crates"


def rows(path):
    return [r.split() for r in (CRATES/path).read_text().splitlines() if r.strip() and not r.startswith("#")]


def catalog():
    """Every ELF option name of Bald, and those that take a value."""
    names, valued = set(), set()
    for count, word in rows("bald-driver-options/src/elf.txt") + rows("bald-driver-options/src/native.txt"):
        name = word.split("=")[0].lstrip("-") or word
        names.add(name)
        if count != "0":
            valued.add(name)
    for name, rule in rows("bald-args-spelling/src/gnu-options.txt"):
        names.add(name)
        if "required_argument" in rule:
            valued.add(name)
    for kind, name in rows("bald-args-spelling/src/parsed-options.txt"):
        if kind == "long":
            names.add(name.split("=")[0])
    return names, valued


def keywords():
    """The -z keywords in Bald's help text and parser."""
    help_ = (CRATES/"bald-args-values/src/help.txt").read_text()
    names = set()
    for word in re.findall(r"-z ([][a-z0-9-]+)", help_):
        names |= {word.replace("[no]", "no"), word.replace("[no]", "")}
    source = (CRATES/"bald-args-values/src/lib.rs").read_text().split("pub fn handle_z_with_warning")[1].split("\n}\n")[0]
    for row in re.findall(r'^        ("[^=\n]*)=> ', source, re.M):
        names |= set(re.findall(r'"([a-z0-9-]+)"', row.split(" if ")[0]))
    return names


def listed():
    """Section title to option names, from the document."""
    out = {}
    for part in re.split(r"^## ", (ROOT/"clanker-docs/link-options.md").read_text(), flags=re.M)[1:]:
        title, body = part.split("\n", 1)
        # Paragraphs and items of the form "TITLE: `name` `name`".
        found = []
        for block in re.split(r"\n\n|\n- ", body):
            if m := re.search(r":\s*((?:`[^`\s]+`\s*)+)$", block):
                found.append((block.split(":")[0].split(",")[0].strip("- "), re.findall(r"`([^`\s]+)`", m[1])))
        out[title] = found
    return out


def check_list(link):
    groups = listed()
    flat = {t: [n for _, ns in g for n in ns] for t, g in groups.items()}
    sections = ["Supported", "Accepted without effect", "Static executables only", "Out of scope"]
    every = [n for s in sections for n in flat[s]]
    require(len(every) == len(set(every)), sorted(n for n in set(every) if every.count(n) > 1))
    names, valued = catalog()
    require(names <= set(every), ("options missing from link-options.md", sorted(names-set(every))))
    z = {t: ns for t, ns in groups["Keywords of `-z`"]}
    known = [n for ns in z.values() for n in ns]
    require(len(known) == len(set(known)), "repeated -z keyword")
    require(keywords() <= set(known), ("-z keywords missing from link-options.md", sorted(keywords()-set(known))))
    require(len(names) > 500 and len(keywords()) > 60, "catalogs not found")

    # Linkers normally accept a harmless value for these.
    values = {"color-diagnostics": "never", "sort-common": "descending", "demangle": "none", "save-temps": "all",
              "call-graph-profile-sort": "none", "threads": "2", "section-start": ".text=1"}
    plain = link("plain")

    def refused(args, name):
        text = link("bad"+str(abs(hash(name))), *args, fails=True)
        require(re.search(r"unknown (option|keyword)|unsupported|not supported|need -shared", text), (name, text))

    def ignored(args, name):
        require(link("same"+str(abs(hash(name))), *args) == plain, (name, "changed the output"))

    def flag(name):
        return ("-" if len(name) == 1 else "--") + name

    with ThreadPoolExecutor(4) as pool:
        jobs = []
        for name in flat["Static executables only"] + flat["Out of scope"]:
            jobs.append(pool.submit(refused, [flag(name), *([values.get(name, "1")] if name in valued or name in values else [])], name))
        for name in flat["Accepted without effect"]:
            if name in values:
                jobs.append(pool.submit(ignored, [f"{flag(name)}={values[name]}"], name+"="))
            if name not in values and name in valued and name not in ("O", "G"):
                jobs.append(pool.submit(ignored, [flag(name), "1"], name))
                if len(name) > 1:
                    jobs.append(pool.submit(ignored, [f"{flag(name)}=1"], name+"="))
            elif name not in valued or name == "O":
                # A level has to be in the same word. GNU ld also takes the next word, whatever it is, and refuses -O at the end.
                jobs.append(pool.submit(ignored, ["-O1" if name == "O" else flag(name)], name))
        for title, ns in z.items():
            for name in ns:
                if title == "Out of scope":
                    jobs.append(pool.submit(refused, ["-z", name], "z"+name))
                elif title.startswith("Accepted"):
                    word = name + {"common-page-size": "=4096", "cet-report": "=none", "lam-report": "=none",
                                   "lam-u48-report": "=none", "lam-u57-report": "=none"}.get(name, "")
                    jobs.append(pool.submit(ignored, ["-z", word], "z"+name))
        wrong = [e for job in jobs if (e := job.exception())]
        require(not wrong, wrong)


MAIN = """
#include <stdio.h>
extern int number(void), other(void) __attribute__((weak)), shifted[] __attribute__((weak));
extern char fixed[];
int array[4] = {1, 2, 3, 4};
int visible_one(void) { return 1; }
int visible_two(void) { return 2; }
int hidden_three(void) { return 3; }
int main(void) {
    printf("%d %d %d %lx\\n", number(), other ? other() : -1, shifted ? shifted[0] : -1, (unsigned long)fixed);
    return 0;
}
"""


def dynamic(path):
    return re.findall(r"\((\w+)\)\s+(.*?)\s*$", run("readelf", "-dW", path), re.M)


def exports(path):
    return {r.split()[-1].split("@")[0] for r in run("nm", "-D", "--defined-only", path).splitlines()}


def symbols(bench):
    main, one, two = (compile_all("gcc", [code], ["-fno-pie", "-O1"], where)[0] for code, where in zip(
        (MAIN, "int number(void) { return 5; } int extra(void) { return 8; }", "int number(void) { return 6; }"),
        (Path(n) for n in ("a", "b", "c")), strict=True))
    base = ["gcc", "-no-pie", main]
    defs = ["-Wl,--defsym=fixed=0x1234,--defsym=other=extra,--defsym=shifted=array+8"]

    def same(*args, expect, skip=()):
        for who in bench.linkers:
            if who in skip:
                continue
            out = Path(f"{who}.out")
            out.unlink(missing_ok=True)
            bench.link(who, out, *base, *args)
            got = observe(out.resolve())
            require(got[:2] == (0, expect), (who, args, got))
    same(one, *defs, expect=b"5 8 3 1234\n")
    require(re.search(r"1234 A fixed", run("nm", "reference.out")), "missing assigned symbols")
    require({"other", "shifted"} <= {r.split()[-1] for r in run("nm", "reference.out").splitlines()}, "missing aliases")
    same(one, two, *defs, "-Wl,--allow-multiple-definition", expect=b"5 8 3 1234\n")
    same(two, one, *defs, "-Wl,-z,muldefs", expect=b"6 8 3 1234\n")
    # GNU ld ignores the visibility of a strong definition that loses, also of a GNU unique one, but not that of a weak one.
    for kind in (".globl", ".unique", ".weak"):
        for name, scope, hide in (("wins", ".globl", ""), ("loses", kind, ".hidden twice")):
            scope = ".globl twice\n.type twice,@gnu_unique_object" if scope == ".unique" else f"{scope} twice"
            Path(f"{name}.s").write_text(f".data\n{scope}\n{hide}\ntwice: .long 1\n")
            run("as", f"{name}.s", "-o", f"{name}.o")
        for who, linker in bench.linkers.items():
            run(linker, "-shared", "-z", "muldefs", "wins.o", "loses.o", "-o", "twice.so")
            require(("twice" in exports("twice.so")) == (who in ("reference", "gnu") and kind != ".weak"), (who, kind))
    same("-Wl,--start-lib", two, one, "-Wl,--end-lib", "-Wl,--defsym=fixed=1", expect=b"6 -1 -1 1\n", skip=("gnu",))
    same(one, "-Wl,--unresolved-symbols=ignore-all", expect=b"5 -1 -1 0\n", skip=("lld",))
    same(one, "-Wl,--warn-unresolved-symbols", expect=b"5 -1 -1 0\n", skip=("lld",))
    same(one, "-Wl,--defsym=fixed=2,-Ttext-segment=0x10000000", expect=b"5 -1 -1 2\n", skip=("lld",))
    bench.link("reference", Path("base"), *base, one, "-Wl,--defsym=fixed=2,--image-base=0x20000000")
    require(re.search(r"LOAD\s+0x0+ 0x0*20000000", run("readelf", "-lW", "base")), "image base")

    # A static program without a C library gets the same options.
    Path("start.s").write_text(".globl _start\n_start: mov $shifted, %edi\n sub $table, %edi\n mov $60, %eax\n syscall\n"
                               ".data\ntable: .quad 1, 2\n.globl words\nwords: .quad 3\n")
    run("gcc", "-c", "start.s", "-o", "start.o")
    for who, linker in bench.linkers.items():
        run(linker, "-static", "--defsym=shifted=words+8", "-o", "freestanding", "start.o")
        require(observe(Path("freestanding").resolve()) == (24, b"", b""), who)
    run(bench.linkers["reference"], "-static", "--image-base=0x20000000", "--defsym=shifted=0", "-o", "freestanding", "start.o")
    require(re.search(r"LOAD\s+0x0+ 0x0*20000000", run("readelf", "-lW", "freestanding")), "static image base")

    Path("names.d").mkdir()
    # Names on the command line are bytes, like those in objects.
    code = """int na\u00efve(void) { return 3; } int __real_\u00e9t\u00e9(void); int \u00e9t\u00e9(void) { return 4; }
    int __wrap_\u00e9t\u00e9(void) { return 5 + __real_\u00e9t\u00e9(); }
    int \u00fc(void) { return na\u00efve(); }"""
    names = compile_all("gcc", ["int \u00e9t\u00e9(void), \u00fc(void); int main(void) { return \u00e9t\u00e9() * 10 + \u00fc(); }", code],
                        [], Path("names.d"))
    for who in bench.linkers:
        bench.link(who, Path("names"), "gcc", *names, "-Wl,--wrap=\u00e9t\u00e9,--export-dynamic-symbol=na\u00ef*",
                   *(["-Wl,--require-defined=na\u00efve"] if who != "lld" else []))
        require(observe(Path("names").resolve())[0] == 93, who)
        require("na\u00efve" in run("nm", "-D", "names"), who)

    def fails(text, *args):
        bench.link("reference", Path("bad"), *base, *args, failure=text)
    fails("multiple definition", one, two, *defs)
    fails("undefined reference to `fixed'", one)
    fails("undefined reference to `fixed'", one, "-Wl,--warn-unresolved-symbols,--fatal-warnings")
    fails("--require-defined", one, *defs, "-Wl,--require-defined=nowhere")
    fails("no object defines nowhere", one, "-Wl,--defsym=fixed=nowhere")
    fails("expected NAME=VALUE", one, "-Wl,--defsym=fixed=(1)")
    fails("not a multiple", one, *defs, "-Wl,--image-base=0x20000100")
    bench.link("reference", Path("ignored"), *base, one, "-Wl,--ignore-unresolved-symbol=fixed")


LIBRARY = """
int one(void) { return 1; }
int two(void) { return 2; }
__attribute__((weak)) int three(void) { return 3; }
int data = 4;
int *where(void) { return &data; }
int sum(void) { return one() * 1000 + two() * 100 + three() * 10 + *where(); }
"""
REPLACE = """
#include <stdio.h>
int one(void) { return 5; }
int two(void) { return 6; }
int three(void) { return 7; }
int data = 8;
int sum(void);
int main(void) { printf("%d\\n", sum()); return 0; }
"""


def binding(bench):
    """Which definitions of a library can the program replace?"""
    where = Path("binding")
    (where/"lib").mkdir(parents=True)
    lib = compile_all("gcc", [LIBRARY], ["-fPIC", "-O0"], where/"lib")
    program = compile_all("gcc", [REPLACE], ["-fPIC"], where)
    Path("list").write_text("{ on*; /* comment */ data; };\n")
    # LLD and Bald also set DF_SYMBOLIC with an exempt name, which binds it to the library.
    cases = {
        "": (5678, ()),
        "-Bsymbolic": (1234, ()),
        "-Bsymbolic-functions": (1238, ()),
        "-Bsymbolic-non-weak": (1274, ("gnu",)),
        "-Bsymbolic-non-weak-functions": (1278, ("gnu",)),
        "-Bsymbolic,--export-dynamic-symbol=t?o": (1634, ("lld", "bald")),
        "--dynamic-list=list": (5238, ()),
        "--dynamic-list-data": (1238, ("lld",)),
        # The last -Bsymbolic option counts, but a dynamic list alone says what stays open.
        "-Bsymbolic,-Bsymbolic-functions": (1238, ()),
        "-Bsymbolic-functions,--export-dynamic-symbol=on*": (5234, ("lld", "bald")),
        "--export-dynamic-symbol=nothing,-Bsymbolic-functions": (1234, ("lld", "bald")),
        "-Bsymbolic-functions,-Bsymbolic": (1234, ()),
        "-Bsymbolic,-Bno-symbolic": (5678, ()),
        "-Bsymbolic,-Bsymbolic-non-weak": (1274, ("gnu",)),
        "-Bsymbolic-functions,--dynamic-list=list": (5238, ()),
        "--dynamic-list=list,-Bsymbolic-functions": (5238, ()),
        "--dynamic-list=list,-Bno-symbolic": (5238, ()),
        "--dynamic-list=list,-Bsymbolic-non-weak-functions": (5238, ("gnu",)),
    }
    for option, (expect, skip) in cases.items():
        for who in bench.linkers:
            if who in skip:
                continue
            Path("libsum.so").unlink(missing_ok=True)
            bench.link(who, Path("libsum.so"), "gcc", "-shared", *lib, *([f"-Wl,{option}"] if option else []))
            out = Path("replace")
            out.unlink(missing_ok=True)
            bench.link("reference", out, "gcc", "-pie", *program, "-L.", "-lsum", f"-Wl,-rpath,{Path.cwd()}")
            got = observe(out.resolve())
            require(got == (0, b"%d\n" % expect, b""), (who, option, got))
    own = compile_all("gcc", [MAIN+"int number(void) {return 1;} char fixed[1];"], ["-fPIE"], where)
    for option, expect in (("--export-dynamic-symbol=visible_*", {"visible_one", "visible_two"}),
                           ("--export-dynamic-symbol-list=names", {"visible_one", "array"}), ("--dynamic-list=names", {"visible_one", "array"}),
                           ("--export-dynamic-symbol=[!h]*_o??", {"visible_one"})):
        Path("names").write_text("{\n visible_one;\n arr*; # comment\n};\n")
        bench.link("reference", Path("exports"), "gcc", "-pie", *own, f"-Wl,{option}")
        got = exports("exports") & {"visible_one", "visible_two", "hidden_three", "array"}
        require(got == expect, (option, got))
    Path("names").write_text('{ extern "D" { f; }; };')
    bench.link("reference", Path("bad"), "gcc", "-pie", *own, "-Wl,--dynamic-list=names", failure="unsupported version script language")


def resolvers(bench):
    """GNU ld and Bald always leave an exported indirect function to other modules, and LLD unless an option binds all names."""
    run("as", "-o", "resolver.o", source="""
        .text
        .type chosen,@gnu_indirect_function
        .globl chosen,twice
        chosen: lea own(%rip),%rax
        own: ret
        .type twice,@function
        twice: call chosen@PLT
        ret
        .section .note.GNU-stack,"",@progbits
        """)
    Path("only").write_text("{ twice; };\n")
    for option, bound in {"-Bsymbolic-functions": False, "-Bsymbolic": True, "--dynamic-list=only": True}.items():
        # Bald takes LLD's mode by default.
        modes = [(w, w in ("lld", "bald"), []) for w in bench.linkers]
        for who, lld, mode in [*modes, ("reference", True, ["--flavor=ld.lld"]), ("bald", False, ["--flavor", "ld.bfd"])]:
            run(bench.linkers[who], *mode, "-shared", option, "-o", "chosen.so", "resolver.o")
            text = run("readelf", "-rW", "chosen.so")
            require(("JUMP_SLO" in text) != (bound and lld), (option, who, mode, text))


def aliases(bench):
    """Two names of one indirect function compare equal, whether code calls them, takes their addresses, or data holds them."""
    where = Path("aliases")
    where.mkdir()
    (where/"names.c").write_text("""static int real(int n) { return n+1; } static int (*pick(void))(int) { return real; }
        int f(int) __attribute__((ifunc("pick"))); extern int g(int) __attribute__((alias("f"))); extern int h(int) __attribute__((alias("f")));
        """)
    (where/"main.c").write_text("""int f(int), g(int), h(int); int (*volatile kept)(int) = h;
        int main(void) { int (*volatile a)(int) = f, (*volatile b)(int) = g; return !(a == b && b == kept && f(1) == 2 && b(2) == 3 && kept(3) == 4); }
        """)
    for flag, modes in {"-fPIC": ["-static", "-no-pie", "-pie", "-static-pie"], "-fno-pic": ["-static", "-no-pie"]}.items():
        for name in "names", "main":
            run("gcc", "-O1", flag, "-c", where/f"{name}.c", "-o", where/f"{name}.o")
        for mode in modes:
            bench.link("reference", where/"out", "gcc", mode, where/"main.o", where/"names.o")
            code = subprocess.run([(where/"out").resolve()]).returncode
            require(code == 0, (flag, mode, code))


def boundaries(bench):
    """Whose definition a name of the layout has if a library defines it too, and which other modules see."""
    where = Path("boundaries")
    where.mkdir()
    names = """__start_spot __stop_spot __tdata_start __executable_start __init_array_start __fini_array_end __preinit_array_start
        __rela_iplt_start _etext etext __etext _edata edata _end end __bss_start""".split()
    note = '.section .note.GNU-stack,"",@progbits\n'

    def rows(path):
        return {r.split()[7].split("@")[0]: (r.split()[6] == "UND", r.split()[5]) for r in run("readelf", "-W", "--dyn-syms", path).splitlines()
                if len(r.split()) == 8 and r.split()[0] != "Num:"}

    def trial(name, used, mode):
        folder = where/f"{name}{used}{len(mode) and mode[0]}"
        folder.mkdir()
        run("as", "-o", folder/"lib.o", source=f".globl {name}\n.data\n.type {name},@object\n.size {name},8\n{name}: .quad 7\n{note}")
        run("ld.bfd", "-shared", "-soname", "lib.so", folder/"lib.o", "-o", folder/"lib.so")
        use = f"mov {name}@GOTPCREL(%rip),%rax" if used else ""
        run("as", "-o", folder/"main.o", source=f""".globl _start
            _start: {use}
            ret
            .section spot,"aw"
            .quad 1
            .section .init_array,"aw"
            .quad _start
            .section .tdata,"awT",@progbits
            .long 3
            {note}""")
        for one, two, option in ("ld.bfd", "reference", []), ("ld.bfd", "bald", ["--flavor", "ld.bfd"]), (bench.linkers["lld"], "reference", ["--flavor=ld.lld"]):
            if not used and (name == "__etext" and one != "ld.bfd" or name == "__executable_start") or name == "__rela_iplt_start" and not mode:
                continue
            for who, tool, extra in (one, one, []), (two, bench.linkers[two], option):
                run(tool, *extra, *mode, "--dynamic-linker", "/lib64/ld-linux-x86-64.so.2", folder/"main.o", folder/"lib.so", "-o", folder/Path(who).name)
            wanted, found = rows(folder/Path(one).name).get(name), rows(folder/two).get(name)
            require(wanted == found, (name, used, mode, one, two, wanted, found))
    for name, used, mode in product(names, (True, False), ([], ["-pie"], ["-shared"])):
        trial(name, used, mode)


def walked(bench):
    """Which names of the layout a use in a library brings into the dynamic symbols, and whether that keeps the sections."""
    where = Path("walked")
    where.mkdir()
    note = '.section .note.GNU-stack,"",@progbits\n'
    names = "__start_spot __stop_spot _end etext __etext __bss_start __rela_iplt_start".split()
    # The program can use the section itself, or not.
    for used, code in (False, ""), (True, "lea .Lspot(%rip),%rax\n"):
        run("as", "-o", where/f"main{used}.o", source=f".globl _start\n_start: {code}ret\n.section spot,\"aw\"\n.Lspot: .quad 5\n.bss\n.quad 0\n{note}")
    for name, binding in product(names, ("weak", "globl")):
        run("as", "-o", where/"lib.o", source=f".globl far\n.type far,@function\nfar: ret\n.data\n.{binding} {name}\n.quad {name}\n{note}")
        # GNU ld would define some of them in the library.
        lib = where/f"lib{name}{binding}.so"
        (where/"plain.ld").write_text("SECTIONS { . = 0x1000; .text : { *(.text) } .dynamic : { *(.dynamic) } .data : { *(.data) } }\n")
        run("ld.bfd", "-shared", "-T", where/"plain.ld", where/"lib.o", "-o", lib)

    def seen(tool, mode, extra, main, name, binding):
        out = where/"-".join(["out", Path(str(tool[0])).name, *tool[1:], *mode, *extra, main.stem, name, binding])
        p = subprocess.run([*tool, *mode, *extra, "--dynamic-linker", "/lib64/ld-linux-x86-64.so.2", main, where/f"lib{name}{binding}.so", "-o", out],
                           text=True, capture_output=True, timeout=60)
        if p.returncode:
            return "refused"
        rows = [r.split() for r in run("readelf", "-W", "--dyn-syms", out).splitlines()]
        rows = [(r[4], r[5], r[6] == "UND") for r in rows if len(r) == 8 and r[7] == name]
        return rows, " spot " in run("readelf", "-WS", out)
    reference, bald = [str(bench.linkers["reference"])], [str(bench.linkers["bald"])]

    def excepted(name, binding, mode, tool):
        # GNU ld links the program, but nothing gives the library the hidden name.
        if name == "__rela_iplt_start":
            return binding == "globl" and not mode
        # With -shared, Bald leaves these names to the program. In LLD's mode, it gives a library `__etext`.
        return tool[0] == bald[0] and not name.startswith("__st") and (mode == ["-shared"] or name == "__etext")
    for used, name, binding, mode, extra in product((False, True), names, ("weak", "globl"), ([], ["-pie"], ["-shared"]), ([], ["--gc-sections"])):
        job = mode, extra, where/f"main{used}.o", name, binding
        for theirs, ours in (["ld.bfd"], [reference, [*bald, "--flavor", "ld.bfd"]]), ([str(bench.linkers["lld"])], [[*reference, "--flavor=ld.lld"], bald]):
            wanted = seen(theirs, *job)
            for tool in ours:
                found = seen(tool, *job)
                require(found == wanted or excepted(name, binding, mode, tool), (tool, *job, wanted, found))


def threaded(bench):
    """Names of the linker, and weak ones that nothing defines, in a static program without a C library that has thread-local data."""
    where = Path("threaded")
    where.mkdir()
    checks = """
        cmpl $0x464c457f,__ehdr_start
        jne bad
        mov $__init_array_end,%rax
        sub $__init_array_start,%rax
        cmp $8,%rax
        jne bad
        mov $__rela_iplt_end,%rax
        sub $__rela_iplt_start,%rax
        jne bad
        cmpq $5,__start_spot
        jne bad
        mov $__stop_spot-8,%rax
        cmp $__start_spot,%rax
        jne bad
        mov $etext,%rax
        cmp $_start,%rax
        jbe bad
        mov $_end,%rax
        cmp $place,%rax
        jbe bad
        mov $__bss_start,%rax
        cmp $__start_spot,%rax
        jbe bad
        mov $__data_start,%rax
        test %rax,%rax
        jne bad
        mov $_absent,%rax
        test %rax,%rax
        jne bad
        """
    run("as", "-o", where/"main.o", source=f""".globl _start
        .weak __data_start, _absent
        _start: {checks}
        xor %edi,%edi
        jmp out
        bad: mov $1,%edi
        out: mov $60,%eax
        syscall
        .section .note.GNU-stack,"",@progbits
        """)
    run("as", "-o", where/"data.o", source=""".section spot,"aw"
        .quad 5
        .section .init_array,"aw",@init_array
        .quad _start
        .section .tdata,"awT",@progbits
        .long 3
        .bss
        .globl place
        place: .quad 0
        .section .note.GNU-stack,"",@progbits
        """)
    for linker in "ld.bfd", bench.linkers["reference"], bench.linkers["bald"]:
        extra = ["--flavor", "ld.bfd"] if linker == bench.linkers["bald"] else []
        out = where/"out"
        run(linker, *extra, "-static", where/"main.o", where/"data.o", "-o", out)
        code = subprocess.run([out.resolve()]).returncode
        require(code == 0, (linker, code))


def describing(bench):
    """A section with SHF_LINK_ORDER leaves with the group of the section that it describes, and so does one that describes it."""
    where = Path("describing")
    where.mkdir()
    group = '.section .text.g,"axG",@progbits,grp,comdat\n'
    note = '.section .note.GNU-stack,"",@progbits\n'
    files = {
        "first": group+".globl g\n.type g,@function\ng: ret\n",
        "second": group+""".Lg: ret
            .section .text.near,"axo",@progbits,.text.g
            .globl value
            .type value,@function
            value: mov $3,%eax
            ret
            .section .text.far,"axo",@progbits,.text.near
            .globl far
            .type far,@function
            far: ret
            """,
        # A follower may stand in front of the section that it follows.
        "early": """.section .follows.last,"ao",@progbits,.Lnext
            .quad 1
            .section .follows.next,"ao",@progbits,.Lg
            .Lnext: .quad 2
            """+group+".globl g\n.type g,@function\ng: .Lg: ret\n",
        "other": ".text\n.weak value\n.type value,@function\nvalue: mov $2,%eax\nret\n"}
    for name, text in files.items():
        run("as", "-o", where/f"{name}.o", source=text+note)
    run("gcc", "-xc", "-c", "-", "-o", where/"main.o", source="int value(void); int main(void) { return value(); }\n")
    first, second, early, other = (where/f"{name}.o" for name in files)
    for who in ("reference", "bald"):
        out = where/who
        for inputs, value in ([first, second, other], 2), ([second, first, other], 3):
            bench.link(who, out, "gcc", where/"main.o", *inputs)
            code = subprocess.run([out.resolve()]).returncode
            require(code == value, (who, inputs, code))
        run(bench.linkers[who], "-shared", first, second, other, "-o", out)
        names = {r.split()[-1]: r.split()[-2] for r in run("nm", "-D", out).splitlines()}
        require(names.get("value") == "W" and names.get("far", "U") == "U", (who, names))
        for inputs, kept in ([first, early], False), ([early, first], True):
            bench.link(who, out, "gcc", where/"main.o", other, *inputs)
            sections = run("readelf", "-SW", out)
            require((".follows.last" in sections) is kept and (".follows.next" in sections) is kept, (who, inputs, sections))


def unloaded(bench):
    """Hidden names, tool notes and metadata behind the loaded image."""
    where = Path("unloaded")
    where.mkdir()
    code = """int shown(void) { return 1; } int hidden(void) { return 2; }
    __asm__(".pushsection .note.probe,\\"\\",@note\\n.long 4,8,3\\n.asciz \\"abc\\"\\n.quad shown\\n.popsection\\n"
            ".pushsection .extra,\\"\\",@progbits\\n.ascii \\"metadata\\"\\n.popsection");"""
    lib = compile_all("gcc", [code], ["-fPIC"], where)
    Path("map").write_text("V1 { global: shown; local: *; };\n")
    for who in bench.linkers:
        bench.link(who, Path("notes.so"), "gcc", "-shared", *lib, "-Wl,--version-script=map")
        names = {r.split()[-1]: r.split()[-3:-1] for r in run("nm", "notes.so").splitlines()}
        require("shown@@V1" in run("nm", "-D", "notes.so"), who)
        require(names["hidden"][1] == "t" and names["shown"][1] == "T", (who, names))
        rows = [r.split() for r in run("readelf", "-SW", "notes.so").replace("[ ", "[").splitlines()]
        kinds = [(r[1], r[2]) for r in rows if len(r) > 5]
        for row in ((".note.probe", "NOTE"), (".extra", "PROGBITS"), (".comment", "PROGBITS")):
            require(kinds.count(row) == 1, (who, row, kinds))
        note = re.findall(r"0x\w+ ((?:[0-9a-f]{8} ?)+)", run("readelf", "-x", ".note.probe", "notes.so"))
        data = bytes.fromhex("".join(note).replace(" ", ""))
        require(int.from_bytes(data[16:24], "little") == int(names["shown"][0], 16), (who, note, names))


def tags(bench):
    where = Path("tags")
    where.mkdir()
    lib = compile_all("gcc", ["int f(void) { return 1; }"], ["-fPIC", "-fcf-protection=none"], where)
    words = {"-F,one.so": ("FILTER", "one.so"), "-f,two.so": ("AUXILIARY", "two.so"), "--audit=three.so": ("AUDIT", "three.so"),
             "--depaudit=four.so": ("DEPAUDIT", "four.so"), "-z,global": ("FLAGS_1", "GLOBAL"), "-z,loadfltr": ("FLAGS_1", "LOADFLTR"),
             "-z,nodump": ("FLAGS_1", "NODUMP"), "-z,globalaudit": ("FLAGS_1", "GLOBAUDIT"), "-Bgroup": ("FLAGS_1", "GROUP")}
    for who in ("reference", "gnu"):
        for option, (tag, text) in words.items():
            bench.link(who, Path("tag.so"), "gcc", "-shared", "-nostdlib", *lib, f"-Wl,{option}")
            require(any(t == tag and text in v for t, v in dynamic("tag.so")), (who, option, dynamic("tag.so")))
    # What several options of a kind leave.
    several = {"-F,a,-F,b": ("FILTER", ["b"]), "-f,a,-f,b": ("AUXILIARY", ["a", "b"]), "--audit=a,--audit=b:a": ("AUDIT", ["a:b:a"]),
               "-P,a,-P,b": ("DEPAUDIT", ["a:b"]), "-rpath,a,-rpath,b,-rpath,a": ("RUNPATH", ["a:b"]),
               "-rpath,a:b:c,-rpath,b:c": ("RUNPATH", ["a:b:c"]), "-rpath,a::,-rpath=": ("RUNPATH", ["a::"]),
               "-rpath,a:b,-rpath,b:a": ("RUNPATH", ["a:b:b:a"]), "-R,.,-rpath,b": ("RUNPATH", [".:b"]),
               "-R,missing,-R.": ("RUNPATH", ["missing:."]), "--just-symbols=.": ("RUNPATH", ["."]), "--depaudit=a:b,--depaudit=b": ("DEPAUDIT", ["a:b"]),
               "-soname=a,-soname=b": ("SONAME", ["b"]), "-soname=a,-soname=": ("SONAME", ["a"]), "-soname=": ("SONAME", [])}
    # Bald by its own name takes several filters, like LLD.
    renamed = where.resolve()/"ld.bfd"
    renamed.symlink_to(bench.linkers["bald"])
    for linker in (bench.linkers["reference"], bench.linkers["gnu"], renamed):
        def link(option, linker=linker):
            run(linker, *bench.argv("gcc", "-shared", "-nostdlib", *lib, f"-Wl,{option}", "-o", "tag.so"), timeout=180)
        for option, (tag, expect) in several.items():
            link(option)
            got = [v[v.index("[")+1:-1] for t, v in dynamic("tag.so") if t == tag]
            require(got == expect, (linker, option, got))
        # GNU ld ignores the last keyword, which is LLD's.
        link("-z,force-ibt")
        require("IBT" not in run("readelf", "-nW", "tag.so"), linker)
    bench.link("reference", Path("bad"), "gcc", "-shared", *lib, f"-Wl,-R,{lib[0]}", failure="symbols of a file is not supported")
    for who in ("reference", "gnu", "lld"):
        bench.link(who, Path("bad"), "gcc", "-shared", *lib, "-Wl,--icf,all", failure="icf")
    bench.link("reference", Path("tag.so"), "gcc", "-shared", *lib, "-Wl,-z,stack-size=0x200000,-z,ibt,-z,shstk")
    text = run("readelf", "-lnW", "tag.so")
    require(re.search(r"GNU_STACK\s+0x0+ 0x0+ 0x0+ 0x0+ 0x200000", text) and "IBT, SHSTK" in text, text)
    unique = compile_all("g++", ["template <class T> struct A { static int n; }; template <class T> int A<T>::n = 3; int *p() { return &A<int>::n; }"],
                         ["-fPIC"], where)
    for option, kind in (("--gnu-unique", " u "), ("--no-gnu-unique", " D ")):
        bench.link("reference", Path("unique.so"), "gcc", "-shared", *unique, f"-Wl,{option}")
        require(re.search(kind+"_ZN1AIiE1nE", run("nm", "-D", "unique.so")), option)
    data = compile_all("gcc", ["#include <stdio.h>\nint main(void) { return stdout == 0; }"], ["-fno-pie"], where)
    bench.link("reference", Path("bad"), "gcc", "-no-pie", *data, "-Wl,-z,nocopyreloc", failure="needs a copy")
    bench.link("reference", Path("deps"), "gcc", "-no-pie", *data, "-Wl,--dependency-file=deps.d")
    text = Path("deps.d").read_text()
    require(text.startswith("deps:") and f"  {data[0]}" in text and f"\n{data[0]}:\n" in text and "libc.so.6" in text, text)
    run("make", "-f", "deps.d", "deps")


# Texts for --package-metadata, and what GNU ld and LLD put into the note. None: no note. False: an error.
PACKAGES = [
    ('{"a":"b"}', b'{"a":"b"}', b'{"a":"b"}'), ('[1,-2.5e+3,"\u00e9\\u00e9"]', *['[1,-2.5e+3,"\u00e9\\u00e9"]'.encode()]*2), ("", None, None),
    ("%7b%22a%22:1%7D", b'{"a":1}', b'{"a":1}'), ('{"a":"%zz%4"}', b'{"a":"%zz%4"}', False),
    ("%[lbrace]%[quot]a%[quot]:[1%[comma]%[space]2]%[rbrace]", b'{"a":[1, 2]}', False), ("[1]%00x", b"[1]", b"[1]\0x"),
    ("42", None, b"42"), ("[1,]", None, b"[1,]"), ("%[COMMA]", None, False), ('["%ff"]', None, b'["\xff"]')]


def packages(path):
    """The contents of each package note, without the zero bytes at the end."""
    rows = re.findall(r"\] \.note\.package +NOTE +\w+ (\w+) (\w+)", run("readelf", "-SW", path))
    data, found = b"".join(path.read_bytes()[int(at, 16):int(at, 16)+int(size, 16)] for at, size in rows), []
    while data:
        size = int.from_bytes(data[4:8], "little")
        require(data[:4]+data[8:16] == b"\4\0\0\0\x7e\x1a\xfe\xcaFDO\0" and data[15+size] == 0, data)
        found.append(data[16:16+size].rstrip(b"\0"))
        data = data[16+(size+3)//4*4:]
    return sorted(found)


NO_JSON, JSON = "--package-metadata=no", '--package-metadata={"a":1}'
# Options, the text of the note, and whether there is a warning.
LAST_PACKAGE = [([NO_JSON, JSON], [b'{"a":1}'], False), ([JSON, NO_JSON], [], True), ([JSON, "--package-metadata"], [], False),
                ([JSON, "--package-metadata="], [], False), ([NO_JSON, "-w"], [], False), (["-w", NO_JSON], [], False),
                ([NO_JSON, "--fatal-warnings"], False, True), (["--fatal-warnings", NO_JSON, JSON], [b'{"a":1}'], False)]


def metadata(bench):
    where = Path("metadata")
    where.mkdir()
    linkers = {("reference", False): [bench.linkers["reference"]], ("reference", True): [bench.linkers["reference"], "--flavor", "ld.lld"]}
    for name in ("ld.bfd", "ld.lld"):
        (where/name).symlink_to(bench.linkers["bald"])
        linkers["bald", name == "ld.lld"] = [where.resolve()/name]
    # Before 2.44, GNU ld knows no escapes, and it only checks the text if it was built with a JSON library.
    # LLD knows them since version 20.
    others = {("gnu", False): [bench.linkers["gnu"]], ("lld", True): [bench.linkers["lld"]]}
    Path("metadata/start.s").write_text(".globl _start\n_start: mov $60, %eax\n xor %edi, %edi\n syscall\n"
                                        '.section .note.GNU-stack,"",@progbits\n')
    Path("metadata/own.s").write_text('.section .note.package,"a",@note\n.balign 4\n.long 4,3,0xcafe1a7e\n.asciz "FDO"\n.asciz "{}"\n.balign 4\n'
                                      '.section .note.GNU-stack,"",@progbits\n')
    for name in ("start", "own"):
        run("as", f"metadata/{name}.s", "-o", f"metadata/{name}.o")
    out, start, own = where/"out", where/"start.o", where/"own.o"

    def check(key, command, args, expect):
        out.unlink(missing_ok=True)
        p = subprocess.run([*command, start, "-o", out, *args], text=True, capture_output=True, timeout=30)
        require((p.returncode != 0) == (expect is False), (key, args, p.stderr))
        if expect is not False:
            require(packages(out) == expect, (key, args, packages(out), p.stderr))
            if not {"-r", "-shared", "-pie"} & set(args):
                require(observe(out.resolve())[0] == 0, (key, args))

    for (who, lld), command in (linkers | others).items():
        for text, gnu, other in PACKAGES:
            expect = other if lld else gnu
            if (who, lld) in others and ("%" in text or expect is None and text):
                continue
            check((who, lld), command, [f"--package-metadata={text}"], [] if expect is None else expect and [expect])
        # The last text counts, after the whole command. GNU ld without a JSON library takes any text.
        if not lld:
            for args, expect, warns in LAST_PACKAGE:
                if who == "gnu" and warns:
                    continue
                check((who, lld), command, args, expect)
                if expect is not False:
                    p = subprocess.run([*command, start, "-o", out, *args], text=True, capture_output=True, timeout=30)
                    require(("--package-metadata" in p.stderr) == warns, (who, args, p.stderr))
        kinds = [["-pie"], ["-shared"], ["--gc-sections"], ["--build-id"]]
        for more in kinds:
            check((who, lld), command, ["--package-metadata=[1]", *more], [b"[1]"])
        check((who, lld), command, ["--package-metadata=[1]", own], [b"[1]", b"{}"])
        check((who, lld), command, ["--package-metadata=[1]", "--package-metadata=[2]"], [b"[2]"])
        check((who, lld), command, ["--package-metadata=[1]", "--package-metadata="], [])
        check((who, lld), command, ["--package-metadata=[1]", "--package-metadata"], False if lld else [])
        # LLD leaves the note to the final link, since version 20.
        if who != "lld":
            check((who, lld), command, ["-r", "--package-metadata=[1]", own], [b"{}"] if lld else [b"[1]", b"{}"])
        if (who, lld) not in others:
            check((who, lld), command, ["--fatal-warnings", "--package-metadata=1"], [b"1"] if lld else False)
        check((who, lld), command, ["--fatal-warnings", "--package-metadata="], [])
        Path("discard.ld").write_text("SECTIONS { .text 0x10000 : { *(.text) } /DISCARD/ : { *(.note.*) } }")
        check((who, lld), command, ["--package-metadata=[1]", "-T", "discard.ld"], [])


# Options of GNU ld, and whether they refuse an object that asks for an executable stack, and then a writable and executable segment.
STRICT = [("", False), ("--error-{}", True), ("--error-{} --no-error-{}", False), ("--no-error-{} --error-{}", True),
          ("--error-{} --no-warn-{}", False), ("--no-warn-{} --error-{}", False), ("--no-warn-{} --warn-{} --error-{}", True)]


def strict(bench):
    where = Path("strict")
    where.mkdir()
    for name, flags in (("plain", ""), ("stack", "x")):
        (where/f"{name}.s").write_text(f'.globl _start\n_start: ret\n.data\n.quad 1\n.section .note.GNU-stack,"{flags}",@progbits\n')
        run("as", str(where/f"{name}.s"), "-o", str(where/f"{name}.o"))
    kinds = {"execstack": ["-pie --no-dynamic-linker", "-shared", "-r"], "rwx-segments": ["-N", "-N -shared"]}
    renamed = where.resolve()/"ld.bfd"
    renamed.symlink_to(bench.linkers["bald"])

    def link(command, *args):
        return subprocess.run([*command, *args, "-o", where/"out"], text=True, capture_output=True, timeout=30)
    for who, linker in (("reference", bench.linkers["reference"]), ("gnu", bench.linkers["gnu"]), ("bald", renamed)):
        for subject, name in (("execstack", "stack"), ("rwx-segments", "plain")):
            for options, refused in STRICT:
                for kind in kinds[subject]:
                    p = link([linker], *options.replace("{}", subject).split(), *kind.split(), where/f"{name}.o")
                    require((p.returncode != 0) == refused, (who, options, subject, kind, p.stderr))
            for kind in ("", "-shared"):
                p = link([linker], f"--error-{subject}", *kind.split(), where/"plain.o")
                require(p.returncode == 0, (who, subject, kind, p.stderr))
        for word in ("execstack", "noexecstack"):
            p = link([linker], "--error-execstack", "-z", word, where/"stack.o")
            require(p.returncode == 0, (who, word, p.stderr))
    for linker in ([bench.linkers["reference"], "--flavor", "ld.lld"], [bench.linkers["lld"]]):
        for subject in kinds:
            p = link(linker, f"--error-{subject}", where/"plain.o")
            require(p.returncode != 0 and "--error-" in p.stderr, (linker, subject, p.stderr))


# Options, and whether an undefined name is then allowed. The last word about it counts.
UNDEFINED = [
    ("", False), ("-z undefs", True), ("-z undefs -z defs", False), ("--unresolved-symbols=ignore-all", True),
    ("--unresolved-symbols=ignore-all -z defs", False), ("--unresolved-symbols=ignore-all --no-undefined", False),
    ("-z defs --unresolved-symbols=ignore-all", True), ("--unresolved-symbols=report-all -z undefs", True),
    ("-shared", True), ("-shared -z defs", False), ("-shared -z defs -z undefs", True),
    ("-shared --unresolved-symbols=report-all", False), ("-shared --unresolved-symbols=ignore-in-shared-libs", False),
    ("-shared --unresolved-symbols=ignore-in-object-files", True),
    ("--warn-unresolved-symbols", True), ("--warn-unresolved-symbols -z defs", True),
    ("-z defs --warn-unresolved-symbols --error-unresolved-symbols", False),
    ("--warn-unresolved-symbols --fatal-warnings", False), ("--fatal-warnings --warn-unresolved-symbols -w", True),
    ("--fatal-warnings --warn-unresolved-symbols --unresolved-symbols=ignore-all", True),
]
# In GNU ld, -w hides errors, and the link goes on. The second value is about an undefined name, and the third about two definitions.
HUSHED = [
    ("-w", True, True), ("--no-warnings", True, True), ("-w --error-unresolved-symbols", True, True), ("-w --fatal-warnings", True, True),
    ("-w -shared -z defs", True, True), ("-w --unresolved-symbols=report-all", True, True), ("--fatal-warnings", False, False),
]

# In GNU ld, the rules of -shared stay if another kind of output follows. The second value is about an undefined name in an
# object, and the third about one in a library.
LEFT = [
    ("-shared -no-pie", True, True), ("-shared -pie", True, True), ("-pie -shared -pie", True, True), ("-pie", False, False),
    ("-shared -z defs -pie", False, True), ("-z defs -shared -no-pie", False, True), ("-shared -pie --no-undefined", False, True),
    ("-shared -pie --unresolved-symbols=report-all", False, False), ("-shared -pie --no-allow-shlib-undefined", True, False),
    ("--unresolved-symbols=ignore-in-shared-libs -shared -pie", False, True), ("-shared -pie --error-unresolved-symbols", True, True),
    ("--no-allow-shlib-undefined -z undefs -shared -no-pie", True, False),
]


def undefined(bench):
    Path("loose.s").write_text('.globl _start\n_start: call missing\n ret\n.section .note.GNU-stack,"",@progbits\n')
    run("as", "loose.s", "-o", "loose.o")
    for options, allowed in UNDEFINED:
        for who, linker in bench.linkers.items():
            p = subprocess.run([linker, *options.split(), "loose.o", "-o", "loose"], text=True, capture_output=True, timeout=30)
            require((p.returncode == 0) == allowed, (who, options, p.stdout+p.stderr))
    where = Path("left")
    where.mkdir()
    sources = ["int gone(void); int f(void) { return gone(); }", "int f(void); void _start(void) { f(); }"]
    library, user = compile_all("gcc", sources, ["-fPIC"], where)
    run("gcc", "-shared", "-nostdlib", library, "-o", "left/libf.so")
    renamed = where.resolve()/"ld.bfd"
    renamed.symlink_to(bench.linkers["bald"])
    Path("twice.s").write_text('.globl _start\n_start: ret\n nop\n.section .note.GNU-stack,"",@progbits\n')
    run("as", "twice.s", "-o", "twice.o")
    # A name that only a section outside memory uses counts like any other in GNU ld, but not in LLD. Stripping takes debug information away.
    tail = '.section .note.GNU-stack,"",@progbits\n'
    for name, section in (("debug", '.debug_foo,"",@progbits'), ("other", '.other,"",@progbits'), ("weak", '.debug_foo,"",@progbits')):
        Path(f"{name}.s").write_text(f'.globl _start\n_start: ret\n{".weak missing" if name == "weak" else ""}\n.section {section}\n.quad missing\n'+tail)
        run("as", f"{name}.s", "-o", f"{name}.o")
        table = [(o, allowed, None) for o, allowed in UNDEFINED] + [("-s", False, True), ("-S", False, True), ("--gc-sections", False, None), ("--defsym=missing=1", True, None)]
        for options, allowed, stripped in table:
            allowed = allowed or name == "weak" or name == "debug" and stripped is not None
            # GNU ld collects such a section, unless it is debug information. Bald still refuses the name.
            gone = options == "--gc-sections" and name == "other"
            for linker in (bench.linkers["reference"], bench.linkers["gnu"], *([] if gone else [renamed])):
                p = subprocess.run([linker, *options.split(), f"{name}.o", "-o", "loose"], text=True, capture_output=True, timeout=30)
                require((p.returncode == 0) == (allowed or gone), (linker, name, options, p.stdout+p.stderr))
        run(bench.linkers["reference"], "--flavor=ld.lld", f"{name}.o", "-o", "loose")
        run(bench.linkers["lld"], f"{name}.o", "-o", "loose")
    for who in (bench.linkers["reference"], bench.linkers["gnu"], renamed):
        for options, missing, twice in HUSHED:
            for allowed, files in ((missing, ["loose.o"]), (twice, ["small.o", "twice.o"])):
                command = [who, *options.split(), *files, "-o", "loose"]
                p = subprocess.run(command, text=True, capture_output=True, timeout=30)
                require((p.returncode == 0) == allowed, (command, p.stdout+p.stderr))
        for options, objects, libraries in LEFT:
            for allowed, files in ((objects, ["loose.o"]), (libraries, [user, "left/libf.so"])):
                command = [who, "--dynamic-linker=/x", *options.split(), *files, "-o", "loose"]
                p = subprocess.run(command, text=True, capture_output=True, timeout=30)
                require((p.returncode == 0) == allowed, (command, p.stdout+p.stderr))


# A version script with --default-symver, and the exported names with their versions, where FILE is the name of the library.
VERSIONED = [
    ("", "one@@FILE two@@FILE three@@FILE"), ("V1 { global: one; local: two; };", "one@@V1 three@@FILE"),
    ("V1 { one; }; V2 { global: two; local: *; } V1;", "one@@V1 two@@V2"), ("{ global: t*; local: *; };", "two@@FILE three@@FILE"),
    ("{ local: one; };", "two@@FILE three@@FILE"),
]


def own_symbols(path):
    """The absolute symbols with the names of versions. Debian's tools expect one for each version."""
    return {n.split("@")[0] for n in re.findall(r" 0{16} +0 OBJECT +GLOBAL DEFAULT +ABS (\S+)$", run("readelf", "-W", "--dyn-syms", path), re.M)}


def versioned(bench):
    """--default-symver gives the name of the library as a version to the names that have none."""
    where = Path("versioned")
    where.mkdir()
    (where/"in.s").write_text("".join(f".globl {n}\n.type {n},@function\n{n}: ret\n.size {n},1\n" for n in ("one", "two", "three")) +
                              '.section .note.GNU-stack,"",@progbits\n')
    run("as", where/"in.s", "-o", where/"in.o")
    renamed = where.resolve()/"ld.bfd"
    renamed.symlink_to(bench.linkers["bald"])
    for script, expect in VERSIONED:
        (where/"map").write_text(script)
        for soname in ("", "liba.so.1"):
            for who, linker in (("reference", bench.linkers["reference"]), ("gnu", bench.linkers["gnu"]), ("bald", renamed)):
                run(linker, "-shared", where/"in.o", "--default-symver", *([f"--version-script={where/'map'}"] if script else []),
                    *(["-soname", soname] if soname else []), "-o", where/"out.so")
                name = soname or "out.so"
                got = set(re.findall(r" FUNC .* (\S+)$", run("readelf", "-W", "--dyn-syms", where/"out.so"), re.M))
                require(got == set(expect.replace("FILE", name).split()), (who, script, soname, got))
                nodes = re.findall(r"Flags: (\w+) +Index: (\d+) .*Name: (\S+)", run("readelf", "-VW", where/"out.so"))
                require(nodes[:2] == [("BASE", "1", name), ("none", "2", name)], (who, script, nodes))
                require(own_symbols(where/"out.so") == {n for _, i, n in nodes if i != "1"}, (who, script, soname))
    run(bench.linkers["reference"], "--flavor", "ld.lld", "-shared", where/"in.o", "--default-symver", "-o", where/"bad", failure="LLD has no")
    (where/"map").write_text("V1 { one; }; V2 { two; } V1;")
    for linker, expect in ((bench.linkers["reference"], {"V1", "V2"}), (renamed, {"V1", "V2"}), (bench.linkers["gnu"], {"V1", "V2"}), (bench.linkers["lld"], set())):
        run(linker, "-shared", where/"in.o", f"--version-script={where/'map'}", "-o", where/"out.so")
        require(own_symbols(where/"out.so") == expect, (linker, expect))
    run(bench.linkers["reference"], "--flavor", "ld.lld", "-shared", where/"in.o", f"--version-script={where/'map'}", "-o", where/"out.so")
    require(not own_symbols(where/"out.so"), "LLD writes no symbol for a version")
    run(bench.linkers["lld"], "-shared", where/"in.o", "--default-symver", "-o", where/"bad", failure="default-symver")


# Bodies of a version script, and whether GNU ld takes them.
SCOPES = [
    ("", True), ("one;", True), ("global: one;", True), ("local: *;", True), ("global: one; local: *;", True), ("global: one; two; local: t*; *;", True),
    ("one; local: *;", False), ("one; global: two;", False), ("local: *; global: one;", False), ("global: one; global: two;", False),
    ("local: two; local: *;", False), ("global: one; local: *; global: two;", False),
]


def scoped(bench):
    """GNU ld takes at most one `global:` and one `local:` in this order, and no names in front of them. LLD takes any order."""
    where = Path("scoped")
    where.mkdir()
    (where/"in.s").write_text("".join(f".globl {n}\n{n}: ret\n" for n in ("one", "two")) + '.section .note.GNU-stack,"",@progbits\n')
    run("as", where/"in.s", "-o", where/"in.o")
    renamed = where.resolve()/"ld.bfd"
    renamed.symlink_to(bench.linkers["bald"])
    for body, fine in SCOPES:
        for name in ("", "V1"):
            (where/"map").write_text(f"{name} {{ {body} }};\n")
            for who, linker, takes in (("reference", [bench.linkers["reference"]], fine), ("gnu", [bench.linkers["gnu"]], fine), ("bald", [renamed], fine),
                                       ("reference", [bench.linkers["reference"], "--flavor", "ld.lld"], True), ("lld", [bench.linkers["lld"]], True)):
                p = subprocess.run([*linker, "-shared", where/"in.o", f"--version-script={where/'map'}", "-o", where/"out.so"], capture_output=True, text=True)
                require((p.returncode == 0) == takes, (who, linker, name, body, p.stderr))


def noted(bench):
    """With --gc-sections, GNU ld keeps what a note outside memory refers to, like those of glibc for its probes. LLD and a note in a group do not."""
    where = Path("noted")
    where.mkdir()
    renamed = where.resolve()/"ld.bfd"
    renamed.symlink_to(bench.linkers["bald"])
    for group in (False, True):
        section = '.section .note.probes,"G",@note,one,comdat' if group else '.section .note.probes,"",@note'
        (where/"in.s").write_text(".globl one, probe, dead\n.hidden probe, dead\n.text\none: ret\n" + "".join(
            f'.section .text.{n},"ax",@progbits\n{n}: ret\n' for n in ("probe", "dead")) + f'{section}\n.long 4,8,3\n.asciz "one"\n.quad probe\n' +
            '.section .other,"",@progbits\n.quad dead\n.section .note.GNU-stack,"",@progbits\n')
        run("as", where/"in.s", "-o", where/"in.o")
        for who, linker, keeps in (("reference", [bench.linkers["reference"]], not group), ("gnu", [bench.linkers["gnu"]], not group),
                                   ("bald", [renamed], not group), ("reference", [bench.linkers["reference"], "--flavor", "ld.lld"], False),
                                   ("lld", [bench.linkers["lld"]], False)):
            run(*linker, "-shared", "--gc-sections", where/"in.o", "-o", where/"out.so")
            names = set(re.findall(r" t (\w+)$", run("nm", where/"out.so"), re.M)) & {"probe", "dead"}
            require(names == ({"probe"} if keeps else set()), (who, linker, group, names))


def concealed(bench):
    """A hidden name has to be defined in the link. A library cannot supply it, whatever the options say, and a definition that is hidden in
    a library's own table is none."""
    where = Path("concealed")
    where.mkdir()
    note = '.section .note.GNU-stack,"",@progbits\n'
    renamed = where.resolve()/"ld.bfd"
    renamed.symlink_to(bench.linkers["bald"])
    linkers = [[bench.linkers["reference"]], [bench.linkers["gnu"]], [renamed], [bench.linkers["reference"], "--flavor", "ld.lld"], [bench.linkers["lld"]]]
    for look, fine in ((".hidden n", False), (".protected n", False), (".hidden n\n.weak n", True)):
        run("as", "-o", where/"in.o", source=f".globl _start\n_start: ret\n{look}\n.data\n.quad n\n{note}")
        for linker in linkers:
            p = subprocess.run([*linker, "--unresolved-symbols=ignore-all", where/"in.o", "-o", where/"out"], capture_output=True, text=True)
            require((p.returncode == 0) == fine, (look, linker, p.stderr))
    # A static program has no dynamic section, so nothing defines this name.
    for look, fine in ((".globl _DYNAMIC", False), (".hidden _DYNAMIC", False), (".weak _DYNAMIC", True), (".hidden _DYNAMIC\n.weak _DYNAMIC", True)):
        run("as", "-o", where/"in.o", source=f".globl _start\n_start: .cfi_startproc\nret\n.cfi_endproc\n{look}\n.data\n.quad _DYNAMIC\n{note}")
        for linker in linkers:
            p = subprocess.run([*linker, "-static", "--eh-frame-hdr", where/"in.o", "-o", where/"out"], capture_output=True, text=True)
            require((p.returncode == 0) == fine, (look, linker, p.stderr))
    # GNU ld lists the limits of `hooks` as hidden.
    limits = "__start_hooks, __stop_hooks"
    run("as", "-o", where/"lib.o", source=f'.section hooks,"aw",@progbits\n.quad 7\n.hidden {limits}\n.data\n.quad {limits}\n{note}')
    run(bench.linkers["gnu"], "-shared", where/"lib.o", "-o", where/"lib.so")
    require("HIDDEN" in run("readelf", "-W", "--dyn-syms", where/"lib.so"), "GNU ld lists no hidden name")
    for binding, fine in ((".globl", False), (".weak", True)):
        run("as", "-o", where/"in.o", source=f".globl _start\n_start: ret\n{binding} {limits}\n.data\n.quad {limits}\n{note}")
        for linker in ([bench.linkers["reference"]], [renamed]):
            p = subprocess.run([*linker, "--dynamic-linker", "/lib64/ld-linux-x86-64.so.2", where/"in.o", where/"lib.so", "-o", where/"out"], capture_output=True, text=True)
            require((p.returncode == 0) == fine, (binding, linker, p.stderr))


# A version script with --version-exports-section, its version, and the exported names. None stands for an error. `one` and `t?o` are listed.
EXPORTED = [
    ("", "V1", "one@@V1 two@@V1"), ("V0 { three; };", "V1", "one@@V1 two@@V1 three@@V0"), ("V0 { one; };", "V1", "one@@V0 two@@V1"),
    ("V0 { global: three; local: o*; };", "V1", "one@@V1 two@@V1 three@@V0"), ("", "", "one two"),
    ("V1 { three; };", "V1", None), ("{ three; };", "V1", None), ("V0 { three; };", "", None),
]


def exported(bench):
    """--version-exports-section gives a version to the names that sections `.exports` list."""
    where = Path("exported")
    where.mkdir()
    stack = '.section .note.GNU-stack,"",@progbits\n'
    (where/"in.s").write_text("".join(f".globl {n}\n.type {n},@function\n{n}: ret\n.size {n},1\n" for n in ("one", "two", "three")) +
                              '.section .exports,"",@progbits\n.asciz "one"\n' + stack)
    # Allocated, and with a second section that no linker reads.
    (where/"more.s").write_text('.section .exports,"a",@progbits,unique,1\n.asciz "t?o"\n.asciz "gone"\n'
                                '.section .exports,"a",@progbits,unique,2\n.asciz "three"\n' + stack)
    for name in ("in", "more"):
        run("as", where/f"{name}.s", "-o", where/f"{name}.o")
    renamed = where.resolve()/"ld.bfd"
    renamed.symlink_to(bench.linkers["bald"])
    linkers = [("reference", bench.linkers["reference"]), ("gnu", bench.linkers["gnu"]), ("bald", renamed)]
    objects = [where/"in.o", where/"more.o"]
    for script, version, expect in EXPORTED:
        (where/"map").write_text(script)
        args = ["-shared", *objects, f"--version-exports-section={version}", *([f"--version-script={where/'map'}"] if script else []),
                "-soname", "own", "-o", where/"out.so"]
        for who, linker in linkers:
            if expect is None:
                run(linker, *args, failure="")
                continue
            run(linker, *args)
            got = set(re.findall(r" FUNC .* (\S+)$", run("readelf", "-W", "--dyn-syms", where/"out.so"), re.M))
            require(got == set(expect.split()), (who, script, version, got))
            nodes = re.findall(r"Index: (\d+) .*Name: (\S+)", run("readelf", "-VW", where/"out.so"))
            names = ["own"] * bool(version) + ["V0"] * bool(script) + ["V1"] * bool(version)
            require(nodes == [(str(i+1), name) for i, name in enumerate(names)], (who, script, version, nodes))
    for who, linker in linkers:
        # The pattern `gone` has no definition.
        run(linker, "-shared", *objects, "--version-exports-section", "V1", "--no-undefined-version", "-o", where/"bad", failure="gone")
        # With -r, the sections stay for the next link.
        run(linker, "-r", *objects, "--version-exports-section", "V1", "-o", where/"both.o")
        flags = re.findall(r" \.exports +PROGBITS +(?:\w+ +){4}(.*?) +0 +0 +1$", run("readelf", "-WS", where/"both.o"), re.M)
        require(all("E" not in f for f in flags) and flags, (who, flags))
    reference = bench.linkers["reference"]
    run(reference, "--flavor", "ld.lld", "-shared", *objects, "--version-exports-section=V1", "-o", where/"bad", failure="LLD has no")
    run(bench.linkers["lld"], "-shared", *objects, "--version-exports-section=V1", "-o", where/"bad", failure="version-exports-section")
    run(reference, "-shared", *objects, "--version-exports-section=V1", "--default-symver", "-o", where/"bad", failure="not supported")


# C++ code, and version scripts with extern "C++". The rows are compared with GNU ld. `list` is a dynamic list for a program.
FOREIGN_CODE = """
#include <map>
#include <memory>
#include <string>
#include <vector>
namespace shapes {
struct Shape { virtual ~Shape(); virtual std::string name() const; static int made; Shape(int, char *(*)(const int &)); bool operator<(const Shape &) const; operator bool(); };
Shape::~Shape() {} std::string Shape::name() const { return "x"; } int Shape::made = 1; Shape::Shape(int, char *(*)(const int &)) {}
bool Shape::operator<(const Shape &) const { return false; } Shape::operator bool() { return true; }
template <class T, int... N> struct Box { static T kept; T get(T (&)[3], T Shape::*...); }; template <class T, int... N> T Box<T, N...>::kept{};
template <class T, int... N> T Box<T, N...>::get(T (&a)[3], T Shape::*...) { return a[0]; } template struct Box<std::vector<int>, 1, -2>; template struct Box<unsigned long>;
template <class... T> auto all(T &&...) -> decltype(sizeof...(T)) { return 0; } template unsigned long all<>(); template unsigned long all<int, std::unique_ptr<Shape>>(int &&, std::unique_ptr<Shape> &&);
namespace { struct Inner { virtual ~Inner() {} }; } void *hidden() { static Inner i; static thread_local std::string s; auto f = [](int n) { return n; }; return f(3) ? (void *)&i : &s; } }
__asm__(".globl __dso_handle\\n.hidden __dso_handle\\n__dso_handle = .");
void plain(std::map<std::string, void (*)(shapes::Shape &, ...)>) {} void plain(int) {} extern "C" int c_name(int n) { return n; } int main() { return 0; }
"""
FOREIGN = [
    'V1 { global: extern "C++" { shapes::*; }; local: *; };', 'V1 { global: extern "C++" { "plain(int)"; "vtable for shapes::Shape"; typeinfo*Shape; }; local: *; };',
    'V1 { global: extern "C++" { shapes::Shape::*; }; }; V2 { global: extern "C++" { "shapes::Shape::name[abi:cxx11]() const"; }; local: extern "C++" { *; }; } V1;',
    '{ global: extern "C++" { *Box*; main; c_name }; extern "C" { _ZN6shapes*made*; }; local: *; };', '{ global: extern "C++" { unsigned?long*; plain*; }; local: extern "C++" { shapes*; }; };',
    'V1 { global: extern "C++" { shapes::Shape::?Shape*; plain; }; local: _ZN6shapes*; };', 'V1 { global: _Z5plaini; local: extern "C++" { "plain(int)"; }; }; V2 { global: extern "C++" { plain*; std::*; }; } V1;',
    'list { extern "C++" { shapes::Shape::*; "typeinfo for shapes::Shape"; }; c_name; };',
]


def foreign(bench):
    """Patterns in extern "C++" match the C++ spelling of a name."""
    where = Path("foreign")
    where.mkdir()
    (where/"in.cc").write_text(FOREIGN_CODE)
    run("g++", "-fPIC", "-ftls-model=global-dynamic", "-std=c++17", "-c", where/"in.cc", "-o", where/"in.o")
    renamed = where.resolve()/"ld.bfd"
    renamed.symlink_to(bench.linkers["bald"])
    linkers = [("gnu", bench.linkers["gnu"]), ("reference", bench.linkers["reference"]), ("bald", renamed)]
    libraries = [run("g++", f"-print-file-name={n}").strip() for n in ("libstdc++.so", "libc.so.6", "ld-linux-x86-64.so.2", "libgcc_s.so.1")]
    # A name of each kind for the tool that says what GNU ld compares.
    names = sorted({r.split()[0] for r in run("nm", "--format=posix", where/"in.o").splitlines() if r.startswith("_Z")})
    for n, script in enumerate(FOREIGN):
        (where/"map").write_text(script.removeprefix("list "))
        kind = ["-e", "main", "-dynamic-linker", "/lib64/ld-linux-x86-64.so.2", f"--dynamic-list={where/'map'}"] if script.startswith("list") else ["-shared", f"--version-script={where/'map'}"]
        found = {}
        for who, linker in linkers:
            run(linker, *kind, where/"in.o", *libraries, "-o", where/"out")
            table = run("readelf", "-W", "--dyn-syms", where/"out")
            found[who] = {row for row in re.findall(r"^ *\d+: \w+ +\d+ (\w+ +\w+ +\w+) +(\w+) (\S+)", table, re.M) if row[1] != "UND"}
            # readelf prints the version of an absolute symbol for some files and not for others.
            found[who] = {(kind, name.split("@")[0] if section == "ABS" else name) for kind, section, name in found[who]}
        require(found["gnu"] == found["reference"] == found["bald"] and found["gnu"], (script, *(found["gnu"] ^ found[who] for who in ("reference", "bald"))))
    require(len(names) > 40, names)
    (where/"map").write_text('V1 { extern "C++" { "gone(int)"; "plain(int)"; }; };')
    for who, linker in linkers:
        run(linker, "-shared", where/"in.o", f"--version-script={where/'map'}", "--no-undefined-version", "-o", where/"bad", failure="gone(int)")
    run(bench.linkers["reference"], "--flavor", "ld.lld", "-shared", where/"in.o", f"--version-script={where/'map'}", "-o", where/"bad", failure="in LLD's mode")


def sorted_sections(bench):
    """--sort-section orders the input sections in an output section by name or alignment, and leaves constructors and pieces of functions alone."""
    where = Path("sorted")
    where.mkdir()
    tail = '.section .note.GNU-stack,"",@progbits\n'
    kinds = {".text": '"ax",@progbits', ".data": '"aw",@progbits', ".rodata": '"a",@progbits', ".bss": '"aw",@nobits', ".tdata": '"awT",@progbits', "mine": '"aw",@progbits'}
    aligns = {"in": (4, 64, 16), "more": (8, 128, 32)}
    for file, sizes in aligns.items():
        text = "".join(f'.section {kind}{end if kind != "mine" else ""},{flags}\n.balign {align}\n.globl {file}_{kind.strip(".")}{n}\n{file}_{kind.strip(".")}{n}: .skip 8\n'
                       for kind, flags in kinds.items() for n, (end, align) in enumerate(zip((".b", ".a", ""), sizes)))
        # The program returns 7 if both functions run in this order. The pieces of .init fall through to each other.
        text += f'.section .init_array,"aw"\n.balign 8\n.quad {file}_run\n.section .init,"ax",@progbits\n.p2align {4 if file == "more" else 0}\nnop\n.text\n.globl {file}_run\n{file}_run: '
        text += ("movl $3,state(%rip)\nret\n" if file == "in" else "shll state(%rip)\nincl state(%rip)\nret\n")
        (where/f"{file}.s").write_text(text+(".globl state\n.bss\n.balign 4\nstate: .skip 4\n" if file == "in" else "")+tail)
        run("as", where/f"{file}.s", "-o", where/f"{file}.o")
    (where/"main.c").write_text("extern int state; int main(void) { return state; }\n")
    run("gcc", "-c", where/"main.c", "-o", where/"main.o")
    renamed = where.resolve()/"ld.bfd"
    renamed.symlink_to(bench.linkers["bald"])
    for order in ([], ["--sort-section=name"], ["--sort-section", "alignment"], ["--sort-section=name", "--sort-section=alignment"]):
        found = {}
        for who, linker in (("gnu", bench.linkers["gnu"]), ("reference", bench.linkers["reference"]), ("bald", renamed)):
            run(linker, *order, "-e", "in_run", where/"in.o", where/"more.o", "-o", where/"out")
            names = run("nm", "-n", where/"out").split()
            found[who] = {kind: [n for n in names if re.fullmatch(rf"(in|more)_{kind}\d", n)] for kind in ("text", "data", "rodata", "bss", "tdata", "mine")}
        require(found["gnu"] == found["bald"] and (not order or found["gnu"] == found["reference"]), (order, found))
        require(found["gnu"]["data"][0] == ("more_data1" if "alignment" in " ".join(order) else "in_data2"), (order, found["gnu"]))
        for extra in ([], ["-static"], ["-pie"]):
            bench.link("reference", Path("sorted.out"), "gcc", *extra, where/"main.o", where/"in.o", where/"more.o", *(f"-Wl,{o}" for o in order[-1:] if "=" in o))
            got = subprocess.run([Path("sorted.out").resolve()], timeout=30).returncode
            require(got == 7, (order, extra, got))
    reference = bench.linkers["reference"]
    run(reference, "--sort-section=size", where/"in.o", "-o", where/"bad", failure="expected name or alignment")
    run(reference, "--sort-section=name", "-Ttext=0x500000", "-e", "in_run", where/"in.o", "-o", where/"bad", failure="--sort-section is not supported with a script")


# Inputs and options with --undefined-glob, and the names in the order of their addresses in LLD's mode and in GNU ld's, where Bald
# has the option too. Without a second list, both are the same up to order.
GLOBBED = [
    ("main ab.a cd.a", "p_*", "p_b helper p_d p_a", None), ("main cd.a ab.a", "p_*", "helper p_d p_b p_a", None),
    ("main ab.a cd.a", "p_a p_[bd]", "p_a p_b helper p_d", None), ("main ab.a cd.a", "p_[^b]", "p_a helper p_d", None),
    ("main ab.a cd.a", "p_z", "", None), ("main ab.a cd.a", "p_a --gc-sections", "", "p_a"), ("main weak ab.a", "p_a", "p_a", None),
    ("main weak ab.a", "", "", None), ("main ab.a libs.so", "p_a", "p_a", None),
    ("main ab.a cd.a", "p_a --wrap=other", "p_a", None),
]


def globbed(bench):
    """--undefined-glob loads the archive members that define a matching name."""
    where = Path("globbed")
    where.mkdir()
    data = lambda name, value: f'.globl {name}\n.section .data.{name},"aw",@progbits\n{name}: .quad {value}\n'
    sources = {"main": ".globl _start\n.text\n_start: ret\n", "a": data("p_a", 1), "b": data("p_b", "helper"), "c": data("other", 1),
               "d": data("helper", 1)+data("p_d", 1), "weak": ".weak p_a\n.data\n.quad p_a\n", "s": data("p_s", 1)}
    for name, text in sources.items():
        (where/f"{name}.s").write_text(text+'.section .note.GNU-stack,"",@progbits\n')
        run("as", where/f"{name}.s", "-o", where/f"{name}.o")
    run("ar", "rcs", where/"ab.a", where/"b.o", where/"a.o")
    run("ar", "rcs", where/"cd.a", where/"c.o", where/"d.o")
    run(bench.linkers["gnu"], "-shared", where/"s.o", "-soname", "libs.so", "-o", where/"libs.so")
    for name in ("ld.bfd", "ld.lld"):
        (where/name).symlink_to(bench.linkers["bald"])
    linkers = [("reference", False, [bench.linkers["reference"]]), ("reference", True, [bench.linkers["reference"], "--flavor", "ld.lld"]),
               ("bald", False, [where.resolve()/"ld.bfd"]), ("bald", True, [where.resolve()/"ld.lld"]), ("lld", True, [bench.linkers["lld"]])]
    def link(command, inputs, options, **kw):
        files = [where/(n if "." in n else n+".o") for n in inputs.split()]
        args = [f"--undefined-glob={x}" if x.startswith("p_") else x for x in options.split()]
        run(*command, *files, "-dynamic-linker", "/lib64/ld-linux-x86-64.so.2", *args, "-o", where/"out", **kw)
    for inputs, options, ordered, gnu in GLOBBED:
        for who, lld, command in linkers:
            link(command, inputs, options)
            got = [n for n in re.findall(r" [Dd] (\S+)$", run("nm", "-n", where/"out"), re.M) if n in ordered or n.startswith("p_")]
            expect = (ordered if lld or gnu is None else gnu).split()
            require(got == expect if lld else set(got) == set(expect), (who, lld, inputs, options, got))
    for who, lld, command in linkers:
        # Only in LLD's mode does a pattern make a library needed.
        run(*command, where/"main.o", "--as-needed", where/"libs.so", "--undefined-glob=p_*", "-dynamic-linker", "/lib64/ld-linux-x86-64.so.2", "-o", where/"out")
        require(("[libs.so]" in run("readelf", "-dW", where/"out")) == lld, (who, lld, "needed"))
        if lld:
            link(command, "main", "p_[", failure="undefined-glob")
            link(command, "main", "p_\\", failure="undefined-glob")
    run(bench.linkers["gnu"], where/"main.o", "--undefined-glob=p_*", "-o", where/"bad", failure="undefined-glob")


# Inputs with mistakes, and what the linkers complain about.
FORCED = [("main one", []), ("main one lost", ["missing"]), ("main one two", ["value"]), ("main two one lost", ["missing", "value"])]


def forced(bench):
    """--noinhibit-exec writes a program in spite of undefined names and several definitions, and reports them."""
    where = Path("forced")
    where.mkdir()
    value = lambda n: f".globl value\n.text\nvalue: mov ${n},%edi\n ret\n"
    sources = {"main": ".globl _start\n.text\n_start: call value\n mov $60,%eax\n syscall\n", "one": value(1), "two": value(2),
               "lost": ".text\n call missing\n"}
    for name, text in sources.items():
        (where/f"{name}.s").write_text(text+'.section .note.GNU-stack,"",@progbits\n')
        run("as", where/f"{name}.s", "-o", where/f"{name}.o")
    for name in ("ld.bfd", "ld.lld"):
        (where/name).symlink_to(bench.linkers["bald"])
    linkers = [("reference", False, [bench.linkers["reference"]]), ("reference", True, [bench.linkers["reference"], "--flavor", "ld.lld"]),
               ("bald", False, [where.resolve()/"ld.bfd"]), ("bald", True, [where.resolve()/"ld.lld"]),
               ("gnu", False, [bench.linkers["gnu"]]), ("lld", True, [bench.linkers["lld"]])]
    # The options, and whether GNU ld and LLD write a file with mistakes.
    options = [("", False, False), ("--noinhibit-exec", True, True), ("-noinhibit-exec", True, True), ("--noinhibit-exec --error-unresolved-symbols", True, True),
               ("--fatal-warnings --noinhibit-exec", True, False), ("--noinhibit_exec", True, None)]
    for inputs, names in FORCED:
        objects = [where/f"{n}.o" for n in inputs.split()]
        for option, *writes in options:
            for who, lld, command in linkers:
                (where/"out").unlink(missing_ok=True)
                p = subprocess.run([*command, *objects, *option.split(), "-o", where/"out"], text=True, capture_output=True, timeout=60)
                good = writes[lld] is not None and (not names or writes[lld])
                require((p.returncode == 0) == good, (who, lld, inputs, option, p.stderr))
                require((where/"out").exists() == good, (who, lld, inputs, option, "output"))
                if good:
                    require(all(n in p.stderr for n in names) and bool(p.stderr) == bool(names), (who, lld, inputs, option, p.stderr))
                    status = subprocess.run([(where/"out").resolve()], timeout=30).returncode
                    require(status == {"one": 1, "two": 2}[inputs.split()[1]], (who, lld, inputs, option, status))


# Options before and after --retain-symbols-file, the names that .symtab keeps, and whether debug information stays.
RETAINED = [("", "", "keep data local", True), ("-s", "", "keep data local", True), ("-S", "", "keep data local", True),
            ("-x", "", "keep data", True), ("", "-s", "", False)]


def retained(bench):
    """--retain-symbols-file names the only symbols to keep. -r also keeps those that a relocation needs."""
    where = Path("retained")
    where.mkdir()
    (where/"in.c").write_text("static int __attribute__((noinline)) local(void) { return 1; }\nint data = 3, gone;\n"
                              "int keep(void) { return local(); }\nint go(void) { return keep(); }\n")
    run("gcc", "-g", "-O1", "-fPIC", "-c", str(where/"in.c"), "-o", str(where/"in.o"))
    (where/"names").write_text("\n keep missing\tdata\n\nlocal")
    (where/"empty").write_text("")
    renamed = where.resolve()/"ld.bfd"
    renamed.symlink_to(bench.linkers["bald"])
    for who, linker in (("reference", bench.linkers["reference"]), ("gnu", bench.linkers["gnu"]), ("bald", renamed)):
        def link(*args, linker=linker):
            run(linker, where/"in.o", "-o", where/"out", *args)
            text = run("readelf", "-sSW", where/"out")
            table = text.partition("'.symtab'")[2]
            return (set(re.findall(r" (?:FUNC|OBJECT) .* (\w+)$", table, re.M)), ".debug_info" in text,
                    set(re.findall(r" (?:FUNC|OBJECT) .* (\w+)$", run("readelf", "--dyn-syms", "-W", where/"out"), re.M)))
        for kind in (["-e", "go"], ["-shared"], ["-r"]):
            for before, after, names, debug in RETAINED:
                if kind == ["-r"] and after:
                    continue
                # Debug information refers to every variable.
                expect = set(names.split()) | ({"gone"} if kind == ["-r"] else set())
                got = link(*kind, *before.split(), f"--retain-symbols-file={where/'names'}", *after.split())
                require(got[:2] == (expect, debug), (who, kind, before, after, got))
                require(kind != ["-shared"] or got[2] == {"data", "gone", "keep", "go"}, (who, got))
        require(link("-shared", "--retain-symbols-file", where/"empty")[0] == set(), who)
        run(linker, where/"in.o", "-shared", "-o", where/"out", f"--retain-symbols-file={where/'nofile'}", failure="nofile")
    twice = ["-shared", where/"in.o", "-o", where/"out", *2*[f"--retain-symbols-file={where/'names'}"]]
    for who, reason in (("gnu", "duplicate retain-symbols-file"), ("reference", "given twice")):
        run(bench.linkers[who], *twice, failure=reason)


# In COPY the libraries need each other: one needs two, two needs three, and one_b needs two as well.
# A command for the functions of an object, and which libraries the output needs, or None for an error.
COPY = [
    ("three --copy-dt-needed-entries -lone", "one three"), ("three -lone", None), ("three --add-needed -lone", "one three"),
    ("two --copy-dt-needed-entries -lone", "one two"), ("none --copy-dt-needed-entries -lone", "one"),
    ("weak_three --copy-dt-needed-entries -lone", "one"),
    ("two -lone_b --copy-dt-needed-entries -ltwo -lone", "one_b two one"),
    ("two --copy-dt-needed-entries -lone_b --push-state -lone --pop-state", "one_b one two"),
    ("two --push-state --copy-dt-needed-entries --pop-state -lone", None),
    ("two --copy-dt-needed-entries --no-copy-dt-needed-entries -lone", None),
    ("two --add-needed -lone --no-add-needed", "one two"),
    ("two --push-state --copy-dt-needed-entries -lone --pop-state", "one two"),
    ("two --no-copy-dt-needed-entries --copy-dt-needed-entries -lone", "one two"),
    ("three --copy-dt-needed-entries --as-needed -lone", None),
    ("three --copy-dt-needed-entries --unresolved-symbols=ignore-all -lone", "one three"),
]


def copied(bench):
    """--copy-dt-needed-entries: a program can need a library that only another library names."""
    where = Path("copied")
    where.mkdir()

    def compile_(name, source, *flags):
        (where/f"{name}.c").write_text(source)
        run("gcc", "-fPIC", "-nostdlib", str(where/f"{name}.c"), *flags)
    for name, needs in (("three", []), ("two", ["-lthree"]), ("one", ["-ltwo"]), ("one_b", ["-ltwo"])):
        compile_(name, f"int {name}(void) {{ return 1; }}", "-shared", f"-Wl,-soname,lib{name}.so,--no-as-needed", "-L", where, *needs,
                 "-o", where/f"lib{name}.so")
    for name, source in (("two", "int two(void); int go(void) { return two(); }"), ("none", "int go(void) { return 1; }"),
                         ("three", "int three(void); int go(void) { return three(); }"),
                         ("weak_three", "int three(void) __attribute__((weak)); int go(void) { return three ? three() : 0; }")):
        compile_("use_"+name, source, "-c", "-o", where/f"use_{name}.o")
    renamed = where.resolve()/"ld.bfd"
    renamed.symlink_to(bench.linkers["bald"])
    for command, expect in COPY:
        subject, *options = command.split()
        for kind in (["-e", "go", "-dynamic-linker", "/loader"], ["-shared", "--no-undefined"]):
            for who, linker in (("reference", bench.linkers["reference"]), ("gnu", bench.linkers["gnu"]), ("bald", renamed)):
                p = subprocess.run([linker, *kind, "-L", where, "-rpath-link", where, where/f"use_{subject}.o", *options, "-o", where/"out"],
                                   text=True, capture_output=True, timeout=30)
                got = " ".join(v[v.index("[lib")+4:-4] for t, v in dynamic(where/"out") if t == "NEEDED") if p.returncode == 0 else None
                require(got == expect, (who, command, kind, got, p.stderr))
    args = ["-shared", "-L", where, where/"use_two.o", "--copy-dt-needed-entries", "-lone", "-o", where/"out"]
    # LLD lacks it.
    run(bench.linkers["reference"], "--flavor", "ld.lld", *args, failure="LLD has no option --copy-dt-needed-entries")
    run(bench.linkers["lld"], *args, failure="copy-dt-needed-entries")


# Options before the program and a shared library, and whether that library may join. A -static before
# every input forbids it, unless the output is -shared or a long option says which loader to name. The Lean linker refuses the one with
# None, since a program without a loader is static there.
FIXED = [
    ("-pie", True), ("-static -pie -Bdynamic", False), ("-Bstatic -Bdynamic -pie", False), ("-static -Bdynamic", False),
    ("--dynamic-linker=/x -static -pie -Bdynamic", True), ("-static -pie -dynamic-linker /x -Bdynamic", True),
    ("-static -shared -Bdynamic", True), ("-static --no-dynamic-linker --dynamic-linker=/x -pie -Bdynamic", True),
    ("-static -I /x -pie -Bdynamic", False), ("-I/x -static -Bdynamic", False), ("-static -I /x --no-dynamic-linker -Bdynamic", None),
    ("-static --no-dynamic-linker -I /x -Bdynamic", False), ("-static -dynamic-linker /x -I /y -pie -Bdynamic", True),
]


def fixed(bench):
    where = Path("fixed")
    where.mkdir()
    objects = compile_all("gcc", ["int f(void) { return 1; }", "int f(void); void _start(void) { f(); }"], ["-fPIC"], where)
    run("gcc", "-shared", "-nostdlib", objects[0], "-o", "fixed/libf.so")
    renamed = where.resolve()/"ld.bfd"
    renamed.symlink_to(bench.linkers["bald"])
    for who in (bench.linkers["reference"], bench.linkers["gnu"], renamed):
        for library in ("fixed/libf.so", "-lf"):
            for options, allowed in FIXED:
                p = subprocess.run([who, *options.split(), objects[1], "-Lfixed", library, "-o", "loaded"], text=True, capture_output=True, timeout=30)
                expect = who != bench.linkers["reference"] if allowed is None else allowed
                require((p.returncode == 0) == expect, (who, options, library, p.stdout+p.stderr))
            # After an input, -Bdynamic ends it.
            run(who, "-pie", objects[1], "-static", "-Bdynamic", "-Lfixed", library, "-o", "loaded")


# Long names with one dash, and whether GNU ld takes them for that name. Bald and the reference refuse some that GNU ld
# reads as a short option with a strange value.
DASHES = [
    ("-gc-sections", True), ("-export-dynamic", True), ("-orphan-handling=place", True), ("-orphan-handling place", True),
    ("-version-script=versions -shared", True), ("-version-script versions -shared", True), ("-defsym=a=1", True),
    ("-format default", False), ("-format=default", False), ("-architecture default", False), ("-map-whole-files", False),
    ("-e_start", True), ("-u_start", True), ("-melf_x86_64", True), ("-hx.so -shared", True), ("-hash-style=gnu -shared", True),
    ("-export-dynamic-symbol=a", None), ("-export-dynamic-symbol-list=versions", None), ("-undefined-version", None),
]
# GNU ld completes the first three to a long name, and refuses the others because they could be several.
SHORTENED = ["-eh", "-embed", "-undef x", "-un", "-ex", "-hash"]


def strangers(bench):
    """The claims leave out some names because GNU ld refuses them. None can hide there."""
    text = (ROOT/"verification/LinkReferenceEquivalence.lean").read_text()
    names = re.findall(r'"([^"]+)"', text.split("def refusedByGnu", 1)[1].split("]", 1)[0])
    require(len(names) > 20, names)
    for name in names:
        p = subprocess.run([bench.linkers["gnu"], f"--{name}", "small.o", "-o", "strange"], text=True, capture_output=True, timeout=30)
        require(p.returncode != 0 and "unrecognized option" in p.stderr, (name, p.stderr))


# Options that change nothing, and values that GNU ld takes and refuses.
TUNING = [("--gpsize", ["8", "0x10"], ["x", "8k"]), ("--max-cache-size", ["5", "0"], ["x", "1K"]), ("--hash-size", ["5", "0x10"], ["x", "0"]),
          ("--flto-partition", ["one", "x"], []),
          ("--demangle", ["none", "auto", "gnu-v3", "java", "gnat", "dlang", "rust"], ["x", "gnu", "None"])]


def tuned(bench):
    where = Path("tuned")
    where.mkdir()
    renamed = where.resolve()/"ld.bfd"
    renamed.symlink_to(bench.linkers["bald"])
    for who in (bench.linkers["reference"], bench.linkers["gnu"], renamed):
        for option, good, bad in TUNING:
            for value in good+bad:
                p = subprocess.run([who, "small.o", f"{option}={value}", "-o", where/"out"], text=True, capture_output=True, timeout=30)
                require((p.returncode == 0) == (value in good), (who, option, value, p.stderr))


def dashes(bench):
    where = Path("dashes")
    where.mkdir()
    (where/"versions").write_text("V { global: *; };")
    (where/"start.s").write_text('.globl _start\n_start: ret\n.section .note.GNU-stack,"",@progbits\n')
    run("as", "dashes/start.s", "-o", "dashes/start.o")
    renamed = where.resolve()/"ld.bfd"
    renamed.symlink_to(bench.linkers["bald"])
    for options in SHORTENED:
        p = subprocess.run([bench.linkers["reference"], "start.o", *options.split(), "-o", "out"], text=True, capture_output=True, timeout=30, cwd=where)
        require(p.returncode != 0 and "can stand for a longer option" in p.stdout+p.stderr, (options, p.stdout+p.stderr))
    for who in (bench.linkers["reference"], bench.linkers["gnu"], renamed):
        for options, allowed in DASHES:
            p = subprocess.run([who, "start.o", *options.split(), "-o", "out"], text=True, capture_output=True, timeout=30, cwd=where)
            if allowed is None:
                # GNU ld goes on with another meaning.
                require(who == bench.linkers["gnu"] or p.returncode != 0, (who, options))
            elif not (who == renamed and options == "-map-whole-files"):  # Bald takes this one.
                require((p.returncode == 0) == allowed, (who, options, p.stdout+p.stderr))


# Values, and whether GNU ld takes them. The option comes first, since --format is about the inputs after it.
VALUES = [
    ("--format=default", True), ("--format=elf64-x86-64", True), ("--format=elf", False),
    ("--oformat=default", True), ("--oformat=elf64-x86-64", True), ("--oformat=elf", False),
    ("--architecture=i386:x86-64", True), ("--defsym=.a$b_1=0x10", True), ("--defsym=1a=1", False), ("--defsym=a-b=1", False),
    ("--defsym=a@b=1", False), ("--defsym==1", False), ("--exclude-libs=a:b,,c", True), ("--build-id=uuid", True),
    ("-z start-stop-visibility=hidden", True), ("-soname=", True), ("-soname=a -soname=", True),
]


def values(bench):
    where = Path("values")
    where.mkdir()
    renamed = where.resolve()/"ld.bfd"
    renamed.symlink_to(bench.linkers["bald"])
    for who in (bench.linkers["reference"], bench.linkers["gnu"], renamed):
        for options, allowed in VALUES:
            p = subprocess.run([who, *options.split(), "small.o", "-o", "values/out"], text=True, capture_output=True, timeout=30)
            require((p.returncode == 0) == allowed, (who, options, p.stdout+p.stderr))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reference", type=Path)
    parser.add_argument("--bald", type=Path, required=True)
    args = parser.parse_args()
    bench = Bench(args.reference.resolve(strict=True), args.bald.resolve(strict=True))
    with tempfile.TemporaryDirectory() as tmp, chdir(tmp):
        for d in "abc":
            Path(d).mkdir()
        Path("small.s").write_text('.globl _start\n_start: ret\n.section .note.GNU-stack,"",@progbits\n')
        run("as", "small.s", "-o", "small.o")

        def link(out, *options, fails=False):
            argv = [bench.linkers["reference"], "-shared", "small.o", "-o", out, *options]
            p = subprocess.run(argv, text=True, capture_output=True, timeout=30)
            require((p.returncode != 0) == fails, (options, p.returncode, p.stderr))
            return p.stderr if fails else Path(out).read_bytes()
        with ThreadPoolExecutor(4) as pool:
            for job in [pool.submit(check_list, link), *(pool.submit(f, bench) for f in (symbols, binding, resolvers, aliases, boundaries, walked, threaded, describing, unloaded, tags, metadata, strict, undefined, versioned, scoped, noted, concealed, exported, foreign, sorted_sections, globbed, forced, retained, copied, fixed, tuned, dashes, values, strangers))]:
                job.result()
    print("Lean system links treat every ELF option of Bald as documented")


if __name__ == "__main__":
    main()
