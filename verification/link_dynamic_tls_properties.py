"""GNU x86-64 properties, protected TLS resolver stubs and their unwind rules."""

import argparse
from contextlib import chdir
from pathlib import Path
import struct
import tempfile

from link_dynamic import sections
from link_dynamic_exceptions import TLS_CLIENT, TLS_LIB, compile_cpp
from link_dynamic_objects import link
from link_dynamic_tls_indirect import build
from link_libc import ARGS, INTERP
from link_libc_throw import execute
from link_reference_frame_audit import without_sections
from link_reference_properties import (ABI_NEEDED, FEATURE, NEEDED, NO_COPY, STACK_SIZE, USED,
                                       annotated, inspect, program_rows)
from link_reference_tools import at, compare_file, named_sections, rela_entries, require, run


NOTE = ".note.gnu.property"
MODES = ["--compare-tls", "--compare-unwind"]
FULL = "-fcf-protection=full"
TLS_WORD = """
    .section .tdata,"awT",@progbits
    .balign 4
    .globl NAME
    .type NAME,@tls_object
    NAME: .long 42
    .size NAME,4
"""
LIB = """
__thread int state = 1;
__attribute__((constructor(101))) static void start(void) { state += 41; }
int value(void) { return state; }
"""
MAIN = """
extern int value(void);
static __thread volatile int penalty;
int main(void) { return value()+penalty; }
"""


def check_note(path, bits):
    inspect(path, [(FEATURE, bits)] if bits else [])


def invalid_input(ref):
    obj = Path("full.o").read_bytes()
    p, _ = sections(obj)[NOTE]
    [header] = named_sections(obj, NOTE)
    for off in [p, p+4, p+8, p+12, p+16, p+20, p+28, header+48]:
        bad = bytearray(obj)
        bad[off] ^= 1
        Path("bad.o").write_bytes(bad)
        run(ref, "-o", "invalid", "-shared", "-soname", "bad.so", "bad.o",
            failure="uncaught exception")
        require(not Path("invalid").exists(), "published damaged note")


def damaged(ref, data, opts, reference, modes=MODES, whole=False):
    sec = sections(data)
    note = sec[NOTE][0]
    cold = sec[".plt"][0]
    entry = sec[".plt.sec"][0]
    [slot] = [at(data, addr) for _, addr, kind, _, _ in rela_entries(data, sec, ".rela.plt")
              if kind == 7]
    ph = [p for kind in (4, 0x6474e553) for p in program_rows(data, kind)
          if struct.unpack_from("<Q", data, p+8)[0] == note]
    require(len(ph) == 2, "missing PT_NOTE or PT_GNU_PROPERTY")
    head = [note+20, note+24, note+28, *[p+48 for p in ph]]
    body = [slot-24, slot-16, slot-8, slot, *[cold+i for i in (2, 8, 16, 20, 21, 25, 26, 30)],
            entry, entry+6]
    stripped = without_sections(data)
    Path("stripped").write_bytes(stripped)
    if whole:
        compare_file(ref, "stripped", *opts)
    for mode in modes:
        run(ref, mode, "stripped", *opts)
    for off in head+body:
        bad = bytearray(stripped)
        bad[off] ^= 1
        Path("bad").write_bytes(bad)
        # Nothing runs the padding after the last jump of a PLT entry.
        if whole and off != cold+30:
            compare_file(ref, "bad", *opts, failure="link-reference: ")
        for mode in modes:
            run(ref, mode, "bad", *opts, failure="uncaught exception")
    if reference:
        [header] = named_sections(data, NOTE)
        for off in [header+48, *head, *body]:
            bad = bytearray(data)
            bad[off] ^= 1
            Path("bad").write_bytes(bad)
            run(ref, "--check", "bad", *opts, failure="uncaught exception")
    else:
        # Replacing lit9 by lit11 selects the classic PLT stack rule.
        p, n = sec[".eh_frame"]
        index = data.index(bytes.fromhex("770880003f1a392a332422"), p, p+n)
        require(stripped[index-6] == 0x46, "missing PLT0 advance")
        for offset, value in [(index+6, 0x3b), (index-6, 0x45), (entry+10, 0x90)]:
            bad = stripped.copy()
            bad[offset] = value
            Path("bad").write_bytes(bad)
            run(ref, "--compare-unwind", "bad", *opts, failure="uncaught exception")


def helpers(ref, cc, tools):
    # A TLS leaf and an ordinary DSO chain share the same startup scope.
    # Only the second hop has a protected PLT and independent PLT frames.
    build(cc, "state.o", [FULL], "__thread int shared = 35;")
    build(cc, "plain.o", [FULL], "int helper(void) { return 5; }")
    build(cc, "call.o", [FULL], "extern int helper(void); int add(void) { return helper()+2; }")
    build(cc, "mix.o", [FULL, "-fPIE"], """
        extern __thread int shared;
        extern int add(void);
        int main(void) { return shared + add(); }
    """)
    state = ["-shared", "-soname", "state.so", "state.o"]
    plain = ["-shared", "-soname", "plain.so", "plain.o"]
    call = ["-shared", "-soname", "call.so", "-rpath", "$ORIGIN", "call.o", "plain.so"]
    pie = [*ARGS, "-rpath", "$ORIGIN", "mix.o", "state.so", "call.so", "--runtime", "plain.so"]
    for tool, driver in tools:
        root = Path("." if tool == ref else "native")
        peers = [root / name for name in ("state.so", "call.so", "plain.so")]
        app = root / "mixed"
        if tool == ref:
            for opts in [state, plain, call]:
                link(ref, opts[2], opts)
            link(ref, app, pie)
            against = []
        else:
            for opts in [state, plain, [*call[:-1], peers[2]]]:
                run(tool, "--eh-frame-hdr", "-o", root / opts[2], *opts)
            run("gcc", driver, "-pie", "-Wl,-rpath,$ORIGIN,-rpath-link,native",
                "-o", app, "mix.o", "../unmarked.o", *peers[:2])
            against = ["--against", *peers]
        execute(app, [42])
        for mode in MODES:
            run(ref, mode, app, *pie, *against)
        for path, opts in [(peers[2], plain), (peers[1], call)]:
            check_note(path, 3)
            data = path.read_bytes()
            stripped = without_sections(data)
            Path("stripped").write_bytes(stripped)
            run(ref, "--compare-unwind", "stripped", *opts)
            bad = stripped.copy()
            bad[sections(data)[NOTE][0]+24] ^= 2
            Path("bad.so").write_bytes(bad)
            run(ref, "--compare-unwind", "bad.so", *opts,
                failure="different GNU properties or split PLT")
            if opts == plain:
                for mode in MODES:
                    run(ref, mode, app, *pie, "--against", *peers[:2], "stripped")
                    run(ref, mode, app, *pie, "--against", *peers[:2], "bad.so",
                        failure="different dependency GNU properties or split PLT")
                    run(ref, mode, app, *pie, "--against", *peers[:2], peers[0],
                        failure="different runtime-only dependencies")
                run(ref, "--compare-unwind", peers[1], *call, "--against", "bad.so",
                    failure="different dependency GNU properties or split PLT")
                continue
            run(ref, "--compare-unwind", "stripped", *opts, "--against", peers[2])
            compare_file(ref, "stripped", *opts)
            run(ref, "--compare-unwind", app, *pie, "--against", peers[0], "bad.so",
                failure="different dependency GNU properties or split PLT")
            damaged(ref, data, opts, tool == ref, ["--compare-unwind"], whole=True)


def providers(ref, cc, tools):
    build(cc, "full.o", [FULL], LIB)
    build(cc, "indirect.o", [FULL, "-fno-plt"], LIB)
    build(cc, "ie.o", [FULL, "-ftls-model=initial-exec"], LIB)
    build(cc, "main.o", [FULL, "-fPIE"], MAIN)
    build(cc, "branch.o", ["-fcf-protection=branch"], LIB)
    build(cc, "return.o", ["-fcf-protection=return"], LIB)
    invalid_input(ref)
    cases = [("full", 3, "lazy"), ("full", 3, "now"), ("ie", 3, "now"),
             ("indirect", 3, "lazy"),
             ("branch", 1, "lazy"), ("return", 2, "lazy")]
    if cc == "gcc":
        build(cc, "desc.o", [FULL, "-mtls-dialect=gnu2"], LIB)
        cases.append(("desc", 3, "lazy"))
    for name, bits, binding in cases:
        lib = Path(f"{Path(cc).name}-{name}-{binding}.so")
        client = lib.with_suffix(".client")
        opts = ["-shared", "-soname", lib, "-z", binding, name+".o"]
        link(ref, lib, opts)
        pie = [*ARGS, "-rpath", "$ORIGIN", "--gc-sections", "main.o", lib]
        link(ref, client, pie)
        check_note(client, 0)
        execute(client, [42])
        for tool, driver in tools:
            if tool == ref:
                path = lib
            else:
                path = Path("native") / lib
                loader = [] if name in ("ie", "desc") else [INTERP]
                run(tool, "--eh-frame-hdr", "-o", path, *opts, *loader)
            data = path.read_bytes()
            check_note(path, bits)
            sec = sections(data)
            require((".plt.sec" in sec) == (bool(bits & 1) and name not in ("ie", "desc", "indirect")),
                    ("incorrect PLT", cc, name, tool))
            for mode in MODES:
                run(ref, mode, path, *opts)
            if name == "full" and binding == "lazy":
                damaged(ref, data, opts, tool == ref)
            if tool != ref:
                run("gcc", driver, "-pie", "-Wl,--gc-sections,-rpath,$ORIGIN/native",
                    "-o", "other", "main.o", "unmarked.o", path)
                execute(Path("other"), [42])
                for mode in MODES:
                    run(ref, mode, "other", *pie, "--against", path)
                if name == "full" and binding == "lazy":
                    for p in [sec[NOTE][0]+24, sec[".plt"][0]+21]:
                        bad = bytearray(data)
                        bad[p] ^= 1
                        Path("bad.so").write_bytes(bad)
                        run(ref, "--compare-unwind", "other", *pie, "--against", "bad.so",
                            failure="different dependency GNU properties or split PLT")


def limits(ref):
    # An explicit zero still needs a descriptor. The marker consumes
    # eight bytes, so the next property begins immediately after it.
    large = (1 << 36) + 8192
    used = (0xc0000000, 0xc0010000)
    needed = (0xc0000001, 0xc0008000)
    keys = sorted(used + needed)
    rows = [(STACK_SIZE, large), (NO_COPY, 0), (ABI_NEEDED, 1)]
    first = annotated("limits", TLS_WORD.replace("NAME", "first"), rows+[(k, 1) for k in keys])
    second = annotated("small", TLS_WORD.replace("NAME", "second"),
                       [(STACK_SIZE, 65536)]+[(k, 2) for k in keys])
    zero = annotated("zero", TLS_WORD.replace("NAME", "none"), [(STACK_SIZE, 0)])
    marker = annotated("marker", TLS_WORD.replace("NAME", "single"), [(NO_COPY, 0)])
    merged = rows+[(k, 3) for k in keys]
    for name, order, expect in [("zero", [zero], [(STACK_SIZE, 0)]),
                                ("marker", [marker], [(NO_COPY, 0)]),
                                ("large", [first, second], merged),
                                ("reverse", [second, first], merged)]:
        lib = Path(name+".so")
        args = ["-shared", "-soname", lib, *order]
        link(ref, lib, args)
        run("ld.bfd", "-o", "native/"+lib.name, *args)
        for path in [lib, Path("native")/lib]:
            inspect(path, expect)
            data = path.read_bytes()
            bare = without_sections(data)
            Path("stripped").write_bytes(bare)
            run(ref, "--compare-tls", "stripped", *args)
            if name == "large":
                for offset in [28, 36, 48]:
                    bad = bare.copy()
                    bad[sections(data)[NOTE][0]+offset] ^= 1
                    Path("bad").write_bytes(bad)
                    run(ref, "--compare-tls", "bad", *args, failure="different GNU properties")
    build("gcc", "value.o", [FULL, "-fPIE"],
          "static __thread volatile int state=42; int main(void){ return state; }")
    # Include baseline ISA explicitly so the expectation is independent
    # of whether the distribution entry object also requests it.
    isa = [(NEEDED[-1], 1)]
    plain = annotated("collected", ".section .text.dead, \"ax\"\n.globl dead\n.hidden dead\ndead: ret",
                      sorted(rows+[(k, 1) for k in keys]+isa))
    args = [*ARGS, "--gc-sections", "value.o", plain]
    link(ref, "limit-client", args)
    # An unextracted archive member contributes neither code nor a note.
    for flags in ["rcs", "rcsT"]:
        archive = flags+"-unused.a"
        run("ar", flags, archive, plain)
        unused = [*args[:-1], archive]
        dormant = Path(flags+"-dormant")
        link(ref, dormant, unused)
        inspect(dormant, [])
        execute(dormant, [42])
        for mode in MODES:
            run(ref, mode, dormant, *args, failure="different GNU properties")
            run(ref, mode, "limit-client", *unused, failure="different GNU properties")
    run("gcc", "-fuse-ld=bfd", "-pie", "-Wl,--gc-sections", "-o", "native/limit-client",
        "value.o", plain, "unmarked.o")
    for path in [Path("limit-client"), Path("native/limit-client")]:
        inspect(path, rows+[(k, 1) for k in needed]+isa)
        require("dead" not in run("readelf", "-Ws", path), "retained stack request code")
        execute(path, [42])
        data = path.read_bytes()
        bad = without_sections(data)
        bad[sections(data)[NOTE][0]+28] ^= 1
        Path("bad").write_bytes(bad)
        for mode in MODES:
            run(ref, mode, path, *args)
            run(ref, mode, "bad", *args, failure="different GNU properties")


def requirements(ref):
    # NEEDED is a union. The synthesized entry stub suppresses
    # FEATURE_1_AND and USED even if every supplied input is marked.
    files = [annotated(name, TLS_WORD.replace("NAME", name),
                       [(FEATURE, bits)] + [(k, mask) for k in NEEDED + USED])
             for name, bits, mask in [("one", 3, 1), ("two", 1, 2)]]
    args = ["-shared", "-soname", "words.so", *files]
    link(ref, "words.so", args)
    run("ld.bfd", "-o", "native/words.so", *args)
    for path in [Path("words.so"), Path("native/words.so")]:
        inspect(path, [(FEATURE, 1)] + [(k, 3) for k in NEEDED + USED])
        run(ref, "--compare-tls", path, *args)
    build("gcc", "program.o", [FULL, "-fPIE"],
          "static __thread volatile int state = 42; int main(void) { return state; }")
    args = [*ARGS, "--gc-sections", "program.o", *files]
    link(ref, "program", args)
    run("gcc", "-fuse-ld=bfd", "-pie", "-Wl,--gc-sections", "-o", "native/program",
        "program.o", *files, "unmarked.o")
    for path in [Path("program"), Path("native/program")]:
        inspect(path, [(k, 3) for k in NEEDED])
        execute(path, [42])
        run(ref, "--compare-unwind", path, *args)


def collected(ref, tools):
    # The unused object is selected before its code and FDE are swept.
    for protection, bits in [("branch", 1), ("none", 0)]:
        build("gcc", "dead.o", ["-fcf-protection="+protection, "-ffunction-sections"],
              '__attribute__((visibility("hidden"))) int dead(void) { return 9; }')
        opts = ["-shared", "-soname", "collected.so", "--gc-sections", "dead.o", "full.o"]
        for i, (tool, _) in enumerate(tools):
            path = Path(f"gc-{protection}-{i}.so")
            if tool == ref:
                link(ref, path, opts)
            else:
                run(tool, "--eh-frame-hdr", "-o", path, *opts, INTERP)
            check_note(path, bits)
            require("dead" not in run("readelf", "-Ws", path), "retained unused code")
            run(ref, "--compare-unwind", path, *opts)


def tickets(ref, cc, tools):
    # Supply the self pointer and frame terminator without startup
    # files whose own FEATURE_1_AND bits depend on the distribution.
    build("gcc", "end.o", [FULL], r"""
__attribute__((visibility("hidden"))) void *__dso_handle = &__dso_handle;
asm(".pushsection .eh_frame, \"a\", @progbits\n .balign 8\n .long 0\n .popsection\n");
""")
    compile_cpp(cc, "tickets.o", TLS_LIB, "-fPIC", "-ffunction-sections", "-fdata-sections", FULL)
    compile_cpp(cc, "caller.o", TLS_CLIENT, "-fPIE", FULL)
    lib = Path("tickets-"+Path(cc).name+".so")
    caller = lib.with_suffix(".client")
    opts = ["-shared", "-soname", lib, "tickets.o"]
    link(ref, lib, opts)
    pie = [*ARGS, "-rpath", "$ORIGIN", "caller.o", "--as-needed", lib]
    link(ref, caller, pie)
    execute(caller, [42])
    for tool, driver in tools:
        path = lib
        if tool != ref:
            path = Path("native") / lib
            run("g++", driver, "-nostartfiles", "-shared", "-Wl,-soname,"+lib.name,
                "-o", path, "tickets.o", "end.o")
            run("g++", driver, "-pie", "-pthread", "-Wl,-rpath,$ORIGIN/native",
                "-o", "control", "caller.o", "unmarked.o", path)
            execute(Path("control"), [42])
            run(ref, "--compare-unwind", "control", *pie, "--against", path)
        check_note(path, 3)
        for mode in MODES:
            run(ref, mode, path, *opts)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("ref", type=Path)
    parser.add_argument("--bald", type=Path)
    parser.add_argument("--clang", default="clang")
    args = parser.parse_args()
    ref = args.ref.resolve()
    tools = [(ref, None), ("ld.bfd", "-fuse-ld=bfd")]
    if args.bald:
        tools.append((args.bald.resolve(), "-B./bin/"))
    with tempfile.TemporaryDirectory() as tmp, chdir(tmp):
        Path("native").mkdir()
        if args.bald:
            Path("bin").mkdir()
            Path("bin/ld").symlink_to(tools[-1][0])
        # Some distributions mark all CRT objects for IBT. Give each
        # external PIE an unmarked input to model the reference startup.
        build("gcc", "unmarked.o", ["-fcf-protection=none"], "")
        limits(ref)
        requirements(ref)
        for cc in ["gcc", args.clang]:
            folder = Path("mixed-"+Path(cc).name)
            folder.mkdir()
            with chdir(folder):
                Path("native").mkdir()
                if args.bald:
                    Path("bin").symlink_to("../bin")
                helpers(ref, cc, tools)
            providers(ref, cc, tools)
            if cc == "gcc":
                collected(ref, tools)
            tickets(ref, "g++" if cc == "gcc" else cc, tools)
    print("Protected TLS and ordinary helpers, split PLTs, collected notes and C++ retry passed")


if __name__ == "__main__":
    main()
