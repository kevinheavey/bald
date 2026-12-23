#!/usr/bin/env python3
"""Check the Lean linker for Mach-O, `MachoLinkMain`.

It has to link the C, C++ and Rust programs of macho_link_programs.py for arm64
and x86-64 from the compilers' own commands, and they have to run if Linux can run them.
They must define, import and export the same names as with LLD, or as with Bald where
LLD lacks something, and each function must unwind in the same way. Further cases check
single options, dylibs that pass on symbols or rename them, errors, and that the audit of the output notices damage.
"""

import argparse
import bisect
from concurrent.futures import ThreadPoolExecutor
import itertools
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

import macho_link_programs as corpus

LEAN = Path(os.environ["LEAN_PATH"]).resolve()
LINKER = (LEAN / "MachoLinkMain").resolve(strict=True)
AUDIT = (LEAN / "MachoLinkAuditReplay").resolve(strict=True)
RUNTIME = (LEAN / "MachoLinkRuntimeMain").resolve(strict=True)
# Other linkers define or ask for these even if nothing uses them.
PRIVATE = {"dyld_stub_binder", "__dyld_private", "__mh_dylib_header"}


def exported(path):
    """The export trie, without addresses."""
    lines = corpus.run(["llvm-objdump", "--macho", "--exports-trie", path]).splitlines()
    return sorted(re.sub(r"^0x\w+ +|=0x\w+", "", line) for line in lines[2:])


def unwinding(image, arch):
    """What the unwinder finds at each named function: the encoding, the program from `__eh_frame`,
    whether there is a handler, and the start of the exception table."""
    rows = [line.split(" ")[1:] for line in corpus.run([RUNTIME, image]).splitlines() if line.startswith("unwind ")]
    starts = [int(r[0]) for r in rows]
    data, sections = image.read_bytes(), {}
    for name, size, address in re.findall(r"^ +\d+ (\S+) +(\w+) (\w+)", corpus.run(["llvm-objdump", "-h", image]), re.M):
        sections[name] = int(address, 16), int(size, 16)
    # UNWIND_ARM64_MODE_DWARF and UNWIND_X86_64_MODE_DWARF.
    dwarf = {"arm64": 3, "x86_64": 4}[arch]
    base = min((a for a, _ in sections.values()), default=0) & ~0xffffffff

    def table(address):
        first, size = sections["__gcc_except_tab"]
        # The call sites come first. Relocated pointers to types follow them.
        return data[address - base:first + size - base][:12]

    out, repeated = {}, set()
    for line in corpus.run(["llvm-nm", "--defined-only", image]).splitlines():
        address, kind, name = line.split(" ", 2)
        address = int(address, 16)
        k = bisect.bisect_right(starts, address) - 1
        if kind not in "tT" or k < 0 or address >= int(rows[k][1]):
            continue
        _, _, encoding, handler, exceptions, program = rows[k]
        encoding = int(encoding) & 0x0fffffff
        if name in out:
            repeated.add(name)
        # The low bits of a DWARF encoding are a place in the image.
        out[name] = ("DWARF" if encoding >> 24 == dwarf else encoding, program, handler != "-",
                     exceptions != "-" and table(int(exceptions)))
    return {name: rule for name, rule in out.items() if name not in repeated}


def programs(work):
    subprocess.run([sys.executable, corpus.__file__, "--keep", work,
                    "--linker", f"lean={LINKER}", "--linkers", "lld,bald,lean"], check=True)
    images = [p for p in work.glob("*/*-lean/*") if p.suffix == ".dylib" or p.name == "out"]
    if len(images) < 100:
        sys.exit(f"found only {len(images)} images")

    def compare(image):
        others = [image.parent.with_name(image.parent.name.replace("-lean", f"-{name}")) / image.name
                  for name in ("lld", "bald")]
        other = next((p for p in others if p.exists()), None)
        if not other:
            return 0, 0
        for kind in ("-gU", "-u", "-U"):
            ours, theirs = (set(corpus.run(["llvm-nm", kind, "-j", p]).split()) - PRIVATE for p in (image, other))
            # Only LLD names its thunks.
            theirs = {name for name in theirs if not re.search(r"\.thunk\.\d+$", name)}
            if ours != theirs:
                sys.exit(f"{image}: llvm-nm {kind} differs from {other} in {sorted(ours ^ theirs)}")
        if exported(image) != exported(other):
            sys.exit(f"{image} exports {exported(image)}, not {exported(other)}")
        ours, theirs = (unwinding(p, image.parent.name.removesuffix("-lean")) for p in (image, other))
        for name in ours.keys() & theirs.keys():
            if ours[name] != theirs[name]:
                sys.exit(f"{image}: {name} unwinds with {ours[name]}, not {theirs[name]}")
        rules = [ours[name] for name in ours.keys() & theirs.keys()]
        return len(rules), sum(rule[0] == "DWARF" for rule in rules)

    with ThreadPoolExecutor() as pool:
        seen, frames = map(sum, zip(*pool.map(compare, images)))
    if seen < 5000 or frames < 1000:
        sys.exit(f"compared only {seen} functions, of which {frames} have DWARF records")
    print(f"{seen} functions unwind as with LLD, {frames} of them by DWARF records")


def damage(work):
    """The audit may only miss changes to bytes that nothing reads."""
    def check(case):
        name, link, arch = case
        where = work / name / f"{arch}-lean"
        lines = (where / f"link-{link}/args").read_text().splitlines()
        seen = corpus.run([AUDIT, "250", *(line[1:-1] for line in lines)], where)
        *missed, last = seen.splitlines()
        noticed = int(re.fullmatch(r"(\d+) of 250 changes noticed", last)[1])
        # Load commands are mostly padding. Slots have unused initial values in the older format.
        allowed = r"header |.* padding |__TEXT,__unwind_info |(chained fixups|bind|rebase|exports|names|function starts) " + \
            (r"|__DATA_CONST,__got |__DATA_CONST,__const |__DATA,__data " if name.endswith("-old") else "")
        if wrong := [m for m in missed if not re.match(allowed, m)]:
            sys.exit(f"{name} {arch}: the audit missed changes to {wrong}")
        if noticed < 190:
            sys.exit(f"{name} {arch}: the audit noticed only {noticed} of 250 changes")

    with ThreadPoolExecutor(2) as pool:
        list(pool.map(check, [(name, link, arch) for arch in corpus.ARCHES
                              for name, link in [("c-basic", 1), ("c-basic-old", 1), ("c-dylib", 2), ("c-reexport-listed-old", 2),
                                                 ("c-alias-library", 2), ("c-resolver", 1), ("c-selectors", 2),
                                                 ("cxx-dwarf", 1)]] +
                      [("c-instructions", 1, "x86_64")]))


OPTIONS = [
    # Options, then what llvm-objdump must and must not print about `out`.
    ("-Wl,-stack_size,0x100000", r"stacksize 1048576", None),
    ("-Wl,-dead_strip_dylibs -Wl,-headerpad,0x2000", r"cmd LC_LOAD_DYLIB\b", None),
    ("-Wl,-rpath,/one -Wl,-rpath,/two", r"path /one .*(?s:.)*path /two ", None),
    ("-Wl,-undefined,dynamic_lookup", r"TWOLEVEL|cmd LC_MAIN", None),
    ("-Wl,-all_load -Wl,-search_paths_first", r"cmd LC_MAIN", None),
    ("-Wl,-O0 -Wl,-O2", r"cmd LC_MAIN", None),
    ("-Wl,-u,_printf", r"cmd LC_MAIN", None),
    ("-Wl,-exported_symbol,_main", r"cmd LC_DYLD_EXPORTS_TRIE", None),
    ("-Wl,-no_fixup_chains", r"LC_DYLD_INFO_ONLY", r"LC_DYLD_CHAINED_FIXUPS"),
    ("-Wl,-ObjC -Wl,-objc_abi_version,2 -Wl,-no_objc_category_merging", r"cmd LC_MAIN", r"__objc_"),
    ("-Wl,-fixup_chains", r"LC_DYLD_CHAINED_FIXUPS", r"LC_DYLD_INFO_ONLY"),
    ("-Wl,-adhoc_codesign", r"LC_CODE_SIGNATURE", None),
    ("-Wl,-no_adhoc_codesign", r"cmd LC_MAIN", r"LC_CODE_SIGNATURE"),
    ("-Wl,-alias,_main,_begin -Wl,-e,_begin -Wl,-dead_strip", r"cmd LC_MAIN", None),
]

# Whole programs, which also call the resolver from its own image.
WHOLE = "cc main.c library.c choose.c -Wl,-dead_strip -o out"
MORE = [
    corpus.Program("resolver-whole", "c_resolver", [WHOLE], "210 1\n11 3\n"),
    corpus.Program("resolver-whole-old", "c_resolver", [WHOLE], "210 1\n11 3\n", minimum="11.0"),
    # Each name leads through others to a definition that may go if nothing needs it.
    corpus.Program("alias-chain", "c_alias", [
        "cc main.c library.c -Wl,-dead_strip -Wl,-alias,_middle,_other -Wl,-alias,_real,_middle "
        "-Wl,-alias,_numbers,_figures -Wl,-alias,_count,_tally -Wl,-alias,_start,_main -Wl,-alias,_same,_also -o out"],
        "6 11 2\n1 1 5\n", 3),
]


def options(setup, linker):
    def check(case):
        arch, i = case
        flags, present, absent = OPTIONS[i]
        name = f"options-{i}"
        setup.check(corpus.Program(name, "c_basic", [f"cc -O1 main.c table.c -o out {flags}"], corpus.BASIC, 3),
                    linker, arch)
        text = corpus.run(["llvm-objdump", "--macho", "--private-headers", setup.root / name / f"{arch}-lean/out"])
        if not re.search(present, text) or absent and re.search(absent, text):
            sys.exit(f"{arch} {flags}: unexpected load commands\n{text}")

    with ThreadPoolExecutor() as pool:
        jobs = [pool.submit(setup.check, p, linker, arch) for p in MORE for arch in corpus.ARCHES]
        list(pool.map(check, [(arch, i) for arch in corpus.ARCHES for i in range(len(OPTIONS))]))
        for job in jobs:
            job.result()


SOURCES = {
    "main.c": "int main(void) { return 0; }",
    "none.c": "int unrelated;",
    "uses.c": "int gone(void); int main(void) { return gone(); }",
    "again.c": "int main(void) { return 1; }",
    "weak.c": "__attribute__((weak)) int gone(void) { return 0; }",
    "list.txt": "# comment\n_main _begin\n_main\n",
    "own.txt": "_main\n",
    "names.txt": "_printf\n_absent\n",
    "send.c": '''extern void *send(void *) __asm__("_objc_msgSend$name"); void *pointer = send;
int main(void) { return send(0) != 0; }''',
    "info.s": ".section __DATA,__objc_imageinfo\n.long 0, 0x50740\n",
    "info2.s": ".section __DATA,__objc_imageinfo\n.long 0, 0x60010750\n",
    "info5.s": ".section __DATA,__objc_imageinfo\n.long 0, 0x640\n",
    "info_long.s": ".section __DATA,__objc_imageinfo\n.long 0, 0, 0\n",
    "info_new.s": ".section __DATA,__objc_imageinfo\n.long 1, 0\n",
    # A tag in the top byte, a distance, and a reference past the end.
    "words.c": """int printf(const char *, ...);
static int row[4] = {1, 2, 3, 4};
int *tagged = (int *)((char *)&row[1] + 0x8000000000000000);
extern int shared[];
int *past = &row[4];
int main(void) { return printf("%d %d %lx\\n", *(int *)((unsigned long)tagged << 1 >> 1), past[-1],
                               (unsigned long)tagged >> 63) != 6; }
""",
}
BASIC = ["-arch", "arm64", "-platform_version", "macos", "13.0", "13.0", "-o", "out"]
INTEL = ["-arch", "x86_64", *BASIC[2:]]
ERRORS = [
    (["main.o", "-frobnicate"], "unsupported option -frobnicate"),
    (["main.o", "-Ox"], "unsupported option -Ox"),
    (["main.o", "-order_file", "x"], "unsupported option -order_file"),
    (["main.o", "-undefined", "suppress"], "unsupported option -undefined suppress"),
    (["main.o", "-e"], "missing argument of -e"),
    (["missing.o"], "missing.o"),
    (["main.o", "-lmissing"], "missing"),
    (["main.o", "-framework", "Missing"], "Missing"),
    (["uses.o"], "undefined symbol: _gone, referenced by uses.o"),
    (["main.o", "again.o"], "again.o: duplicate symbol _main, first defined in main.o"),
    (["none.o"], "_main"),
    (["main.o", "-e", "_other"], "_other"),
    (["main.o", "-exported_symbol", "_x", "-unexported_symbol", "_y"], "not both"),
    (["main.o", "-exported_symbol", "_absent"], "_absent"),
    (["main.o", "-bundle_loader", "main.o"], "-bundle_loader needs -bundle"),
    (["main.o", "-install_name", "x"], "the output is not a dylib"),
    (["main.o", "-stack_size", "0x1001"], "page size"),
    (["main.o", "-headerpad", "wide"], "invalid number wide"),
    (["main.o", "-alias", "_main"], "missing argument of -alias"),
    (["main.o", "-alias", "_absent", "_begin"], "undefined symbol: _absent, referenced by -alias"),
    (["main.o", "-alias", "_one", "_two", "-alias", "_two", "_one"], "referenced by -alias"),
    (["main.o", "none.o", "-alias", "_unrelated", "_main"], "duplicate symbol _main"),
    (["main.o", "-alias_list", "list.txt"], "list.txt: expected a symbol and its alias, not _main"),
    (["main.o", "-reexported_symbols_list", "names.txt"], "only a dylib can pass on symbols"),
    (["main.o", "-dylib", "-syslibroot", "SDK", "-lSystem", "-reexported_symbols_list", "names.txt"], "_absent"),
    (["main.o", "-dylib", "-syslibroot", "SDK", "-lSystem", "-reexported_symbols_list", "own.txt"],
     "_main cannot be passed on, since no library has it"),
    (["send.o"], "undefined symbol: _objc_msgSend, referenced by selector stubs"),
    (["main.o", "info.o", "info5.o"], "different versions of Swift's ABI: 7, 6"),
    (["main.o", "info_long.o"], "__objc_imageinfo has 12 bytes"),
    (["main.o", "info_new.o"], "__objc_imageinfo has an unknown version"),
    (["main.o", "-objc_abi_version", "1"], "unsupported version 1"),
    (["text.o"], "text.o"),
    (["bitcode.o"], "bitcode.o"),
    (["other.o"], "other.o"),
    (["cut.o"], "cut.o"),
]


def errors(work, setup, linker):
    work.mkdir()
    for name, text in SOURCES.items():
        (work / name).write_text(text)

    def cc(source, out, *flags):
        corpus.run(["clang", "--target=arm64-apple-macos13.0", *flags, "-c", source, "-o", out], work)

    for name in SOURCES:
        if name.endswith((".c", ".s")):
            cc(name, Path(name).with_suffix(".o"))
    cc("main.c", "bitcode.o", "-flto")
    intel = ["clang", "--target=x86_64-apple-macos13.0", "-c"]
    corpus.run([*intel, "main.c", "-o", "other.o"], work)
    corpus.run([*intel, "words.c", "-o", "words-x86_64.o"], work)
    os.link(work / "words.o", work / "words-arm64.o")
    (work / "text.o").write_text("not an object")
    (work / "cut.o").write_bytes((work / "main.o").read_bytes()[:-40])

    def link(args, status):
        return corpus.run([LINKER, *args], work, status=status)

    cases = [(BASIC + [setup.sdk if a == "SDK" else a for a in args], message) for args, message in ERRORS]
    cases += [(BASIC[2:] + ["main.o"], "missing -arch"), (BASIC[:2] + ["main.o"], "missing -platform_version"),
              (["-arch", "arm64e", *BASIC[2:], "main.o"], "linking for arm64e is unsupported"),
              (INTEL + ["main.o"], "main.o"),
              (INTEL + ["other.o", "-stack_size", "0x800"], "page size")]
    for args, message in cases:
        text = link(args, 1)
        if message not in text or "internal error" in text or not text.startswith("ld64.lean: error: "):
            sys.exit(f"{args}: expected an error about {message}, not\n{text}")
        if (work / "out").exists() or list(work.glob("*.part")):
            sys.exit(f"{args}: left an output behind")
    # The same inputs without the mistake, and a list of arguments in a file.
    link(BASIC + ["main.o"], 0)
    (work / "list").write_text("uses.o\nweak.o\n")
    link(BASIC + ["@list"], 0)
    link(BASIC + ["uses.o", "-U", "_gone"], 0)
    first = (work / "out").read_bytes()
    link(BASIC + ["uses.o", "-U", "_gone"], 0)
    if (work / "out").read_bytes() != first:
        sys.exit("two links of the same inputs differ")
    # What all files agree on, with the oldest language. A stub also has an address.
    link(BASIC + ["main.o", "info.o", "info2.o"], 0)
    record = corpus.run(["llvm-objdump", "--macho", "--section=__DATA_CONST,__objc_imageinfo", "out"], work)
    if not re.search(r"00000000 00050740\s*$", record):
        sys.exit(f"wrong Objective-C image info\n{record}")
    link(BASIC + ["send.o", "-U", "_objc_msgSend"], 0)
    link(INTEL + ["other.o", "-stack_size", "0x1000"], 0)
    for arch, flag in itertools.product(corpus.ARCHES, ("-fixup_chains", "-no_fixup_chains")):
        link(["-arch", arch, *BASIC[2:], f"words-{arch}.o", "-syslibroot", setup.sdk, "-lSystem", flag], 0)
        output, status, error = setup.start(corpus.Program("words", "", []), arch, work)
        if (output, status) != ("2 4 1\n", 0):
            sys.exit(f"words {arch} {flag} printed {output!r} and exited with {status} {error}")


def frame_source(compact, gap):
    """Three functions whose records in `__eh_frame` state every distance as a number. `gap` bytes that
    nothing reads can move the last two past the 24 bits of a compact row."""
    names = ("first", "second", "third")
    lines = [".text", *(f".globl _{name}\n_{name}: nop\n ret" for name in names),
             ".section __TEXT,__eh_frame,coalesced,no_toc+strip_static_syms+live_support", ".p2align 3",
             ".long 20, 0\n.byte 1\n.asciz \"zR\"\n.byte 1, 120, 30, 1, 16, 12, 31, 0, 0, 0, 0, 0"]
    at = 24
    for i in range(3):
        # The code has 24 bytes, and this section starts after them.
        extra = gap if i == 0 else 0
        length = 4 + 16 + 4 + extra + 2 + 6
        lines.append(f".long {length}, {at + 4}\n.quad {8 * i - (24 + at + 8)}, 8\n"
                     f".byte {extra & 127 | 128}, {extra >> 7 & 127 | 128}, {extra >> 14 & 127 | 128}, {extra >> 21}\n"
                     f".space {extra}\n.byte 14, {16 * i + 16}\n.space 6")
        at += 4 + length
    if compact:
        lines += [".section __LD,__compact_unwind,regular,debug", ".p2align 3",
                  *(f".quad _{name}\n.long 8, 0x3000000\n.quad 0, 0" for name in names)]
    return "\n".join([*lines, ".subsections_via_symbols", ""])


def frames(work):
    """Records without relocations, without compact ones that refer to them, and far from the first."""
    work.mkdir()
    for name, compact, gap in [("plain", True, 0), ("alone", False, 0), ("far", True, 1 << 24)]:
        (work / f"{name}.s").write_text(frame_source(compact, gap))
        corpus.run(["clang", "--target=arm64-apple-macos13.0", "-c", f"{name}.s"], work)
        for flags, wanted in [([], [16, 32, 48]), (["-dead_strip", "-exported_symbol", "_second"], [32])]:
            corpus.run([LINKER, *BASIC, "-dylib", *flags, f"{name}.o"], work)
            rules = unwinding(work / "out", "arm64")
            programs = [rules[f"_{n}"][1] for n, k in (("first", 16), ("second", 32), ("third", 48)) if k in wanted]
            if len(rules) != len(wanted) or not all(re.search(f"0c1f00.*0e{k:02x}", p) for k, p in zip(wanted, programs)):
                sys.exit(f"{name} {flags}: the unwinder finds {rules}")
    # Clang has no compact record for this function on x86-64, but only a frame.
    (work / "main.c").write_text(SOURCES["main.c"])
    corpus.run(["clang", "--target=x86_64-apple-macos13.0", "-O2", "-fomit-frame-pointer", "-c", "main.c"], work)
    corpus.run([LINKER, *INTEL, "main.o"], work)
    if (rule := unwinding(work / "out", "x86_64").get("_main")) is None or rule[0] != "DWARF":
        sys.exit(f"the unwinder finds {rule} for a function without a prologue")


STUB = """--- !tapi-tbd
tbd-version: 4
targets: [ arm64-macos ]
install-name: '{0}'
{1}exports:
  - targets: [ arm64-macos ]
    symbols: [ {2} ]
...
"""
PASSES = """reexported-libraries:
  - targets: [ arm64-macos ]
    libraries: [ {} ]
"""


def homes(work):
    """Which library each name comes from, if stubs pass on others or tell of older homes."""
    work.mkdir()
    old = "/usr/lib/swift/libold.dylib"
    for path, passes, names in [
        ("usr/lib/swift/libouter", ["/usr/lib/libshown.dylib", "/usr/lib/swift/libhidden.dylib"], ["_outer"]),
        ("usr/lib/libshown", [], ["_shown", f"$ld$previous${old}$$1$11.0$14.0$_moved$", "_moved"]),
        ("usr/lib/swift/libhidden", [], ["_hidden"]),
        # Both have the same older home.
        ("usr/lib/swift/libone", [], ["_one", f"$ld$previous${old}$$1$11.0$14.0$$"]),
        ("usr/lib/swift/libtwo", [], ["_two", f"$ld$previous${old}$$1$11.0$14.0$$"]),
    ]:
        stub = work / f"sdk/{path}.tbd"
        stub.parent.mkdir(parents=True, exist_ok=True)
        passes = PASSES.format(", ".join(f"'{p}'" for p in passes)) if passes else ""
        stub.write_text(STUB.format(f"/{path}.dylib", passes, ", ".join(f"'{n}'" for n in names)))
    names = ["outer", "shown", "moved", "hidden", "one", "two"]
    (work / "main.c").write_text("".join(f"void {n}(void); " for n in names) + "int main(void) { " +
                                 "".join(f"{n}(); " for n in names) + "return 0; }")
    corpus.run(["clang", "--target=arm64-apple-macos13.0", "-c", "main.c"], work)
    outer, shown = "/usr/lib/swift/libouter.dylib", "/usr/lib/libshown.dylib"
    split = {"outer": outer, "shown": shown, "moved": old, "hidden": outer, "one": old, "two": old}
    for flags, expected in [([], split), (["-no_implicit_dylibs"], split | {"shown": outer})]:
        corpus.run([LINKER, *BASIC, "main.o", "-syslibroot", work / "sdk", f"-L{work}/sdk/usr/lib/swift", "-louter", "-lone",
                    "-ltwo", *flags], work)
        text = corpus.run(["llvm-nm", "-mu", "out"], work)
        seen = {n: re.search(rf" _{n} \(from (\w+)\)", text)[1] for n in names}
        if seen != {n: Path(p).stem for n, p in expected.items()}:
            sys.exit(f"wrong homes with {flags}: {seen}")
        loaded = re.findall(r"^\t(\S+) ", corpus.run(["llvm-objdump", "--macho", "--dylibs-used", "out"], work), re.MULTILINE)
        if sorted(loaded) != sorted(set(expected.values())):
            sys.exit(f"wrong libraries with {flags}: {loaded}")


def main():
    with tempfile.TemporaryDirectory() as temporary:
        work = Path(temporary).resolve()
        programs(work / "programs")
        (work / "setup").mkdir()
        setup = corpus.Setup(work / "setup", argparse.Namespace(clang="clang"))
        linker = setup.linker("lean", LINKER, True)
        with ThreadPoolExecutor() as pool:
            jobs = [pool.submit(damage, work / "programs"), pool.submit(options, setup, linker),
                    pool.submit(errors, work / "errors", setup, linker), pool.submit(frames, work / "frames"),
                    pool.submit(homes, work / "homes")]
            for job in jobs:
                job.result()
    print(f"checked {len(OPTIONS)} sets of options and {len(ERRORS) + 6} errors, and the audit noticed the damage")


if __name__ == "__main__":
    main()
