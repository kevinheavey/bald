#!/usr/bin/env python3
"""Check the Lean linker for Mach-O, `MachoLinkMain`.

It has to link the programs of macho_link_programs.py for arm64
from Clang's own commands, and they have to run. They must define, import
and export the same names as with LLD. Further cases check single options,
errors, and that the audit of the output notices damage.
"""

import argparse
from concurrent.futures import ThreadPoolExecutor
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
# LLD defines or asks for these even if nothing uses them.
PRIVATE = {"dyld_stub_binder", "__dyld_private"}


def programs(work):
    subprocess.run([sys.executable, corpus.__file__, "--arch", "arm64", "--keep", work,
                    "--linker", f"lean={LINKER}", "--linkers", "lld,lean"], check=True)
    images = [p for p in work.glob("*/arm64-lean/*") if p.suffix == ".dylib" or p.name == "out"]
    if len(images) < 45:
        sys.exit(f"found only {len(images)} images")

    def compare(image):
        other = image.parent.with_name("arm64-lld") / image.name
        for kind in ("-gU", "-u", "-U"):
            ours, theirs = (set(corpus.run(["llvm-nm", kind, "-j", p]).split()) - PRIVATE for p in (image, other))
            if ours != theirs:
                sys.exit(f"{image}: llvm-nm {kind} differs from LLD in {sorted(ours ^ theirs)}")

    with ThreadPoolExecutor() as pool:
        list(pool.map(compare, images))


def damage(work):
    """The audit may only miss changes to bytes that nothing reads."""
    for name, link in [("c-basic", 1), ("c-basic-old", 1), ("c-dylib", 2), ("c-selectors", 2), ("cxx-frames", 1)]:
        where = work / name / "arm64-lean"
        lines = (where / f"link-{link}/args").read_text().splitlines()
        seen = corpus.run([AUDIT, "250", *(line[1:-1] for line in lines)], where)
        *missed, last = seen.splitlines()
        noticed = int(re.fullmatch(r"(\d+) of 250 changes noticed", last)[1])
        # Load commands are mostly padding. Slots have unused initial values in the older format.
        allowed = r"header |__TEXT,__unwind_info |(chained fixups|bind|rebase|exports|names|function starts) " + \
            (r"|__DATA_CONST,__got |__DATA_CONST,__const |__DATA,__data " if name.endswith("-old") else "")
        if wrong := [m for m in missed if not re.match(allowed, m)]:
            sys.exit(f"{name}: the audit missed changes to {wrong}")
        if noticed < 190:
            sys.exit(f"{name}: the audit noticed only {noticed} of 250 changes")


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
]


def options(setup, linker):
    def check(i):
        flags, present, absent = OPTIONS[i]
        name = f"options-{i}"
        setup.check(corpus.Program(name, "c_basic", [f"cc -O1 main.c table.c -o out {flags}"], corpus.BASIC, 3),
                    linker, "arm64")
        text = corpus.run(["llvm-objdump", "--macho", "--private-headers", setup.root / name / "arm64-lean/out"])
        if not re.search(present, text) or absent and re.search(absent, text):
            sys.exit(f"{flags}: unexpected load commands\n{text}")

    with ThreadPoolExecutor() as pool:
        list(pool.map(check, range(len(OPTIONS))))


SOURCES = {
    "main.c": "int main(void) { return 0; }",
    "none.c": "int unrelated;",
    "uses.c": "int gone(void); int main(void) { return gone(); }",
    "again.c": "int main(void) { return 1; }",
    "weak.c": "__attribute__((weak)) int gone(void) { return 0; }",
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
        cc(name, Path(name).with_suffix(".o"))
    cc("main.c", "bitcode.o", "-flto")
    corpus.run(["clang", "--target=x86_64-apple-macos13.0", "-c", "main.c", "-o", "other.o"], work)
    (work / "text.o").write_text("not an object")
    (work / "cut.o").write_bytes((work / "main.o").read_bytes()[:-40])

    def link(args, status):
        return corpus.run([LINKER, *args], work, status=status)

    cases = [(BASIC + args, message) for args, message in ERRORS]
    cases += [(BASIC[2:] + ["main.o"], "missing -arch"), (BASIC[:2] + ["main.o"], "missing -platform_version"),
              (["-arch", "x86_64", *BASIC[2:], "main.o"], "linking for x86_64 is unsupported")]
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
    for flag in ("-fixup_chains", "-no_fixup_chains"):
        link(BASIC + ["words.o", "-syslibroot", setup.sdk, "-lSystem", flag], 0)
        output, status, error = setup.start(corpus.Program("words", "", []), "arm64", work)
        if (output, status) != ("2 4 1\n", 0):
            sys.exit(f"words {flag} printed {output!r} and exited with {status} {error}")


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


def frames(work, setup):
    """Functions that have only a record in __eh_frame, as old compilers gave them."""
    work.mkdir()
    source = corpus.SOURCES / "cxx_frames"
    for name in ("main", "second"):
        corpus.run(["clang++", "--target=arm64-apple-macos13.0", "-std=c++17", "-femit-dwarf-unwind=always", "-c",
                    source / f"{name}.cc", "-o", f"{name}.o"], work)
        corpus.run(["llvm-objcopy", "--remove-section=__LD,__compact_unwind", f"{name}.o"], work)
    corpus.run([LINKER, *BASIC, "main.o", "second.o", "-syslibroot", setup.sdk, "-lSystem", "-lc++"], work)
    output, status, error = setup.start(corpus.Program("frames", "", []), "arm64", work)
    if (output, status) != (corpus.FRAMES, 0):
        sys.exit(f"frames printed {output!r} and exited with {status} {error}")


def main():
    with tempfile.TemporaryDirectory() as temporary:
        work = Path(temporary).resolve()
        programs(work / "programs")
        (work / "setup").mkdir()
        setup = corpus.Setup(work / "setup", argparse.Namespace(clang="clang"))
        linker = setup.linker("lean", LINKER, True)
        with ThreadPoolExecutor() as pool:
            jobs = [pool.submit(damage, work / "programs"), pool.submit(options, setup, linker),
                    pool.submit(errors, work / "errors", setup, linker), pool.submit(homes, work / "homes"),
                    pool.submit(frames, work / "frames", setup)]
            for job in jobs:
                job.result()
    print(f"checked {len(OPTIONS)} sets of options and {len(ERRORS) + 3} errors, and the audit noticed the damage")


if __name__ == "__main__":
    main()
