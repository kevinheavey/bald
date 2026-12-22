"""GNU x86-64 properties and protected TLS resolver stubs."""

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
from link_reference_properties import FEATURE, NEEDED, USED, annotated, inspect, program_rows
from link_reference_tools import at, named_sections, rela_entries, require, run


NOTE = ".note.gnu.property"
FULL = "-fcf-protection=full"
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


def damaged(ref, data, opts):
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
    body = [slot, *[cold+i for i in (2, 8, 16, 20, 21, 25, 26, 30)], entry, entry+6]
    [header] = named_sections(data, NOTE)
    for off in [header+48, *head, *body]:
        bad = bytearray(data)
        bad[off] ^= 1
        Path("bad").write_bytes(bad)
        run(ref, "--check", "bad", *opts, failure="uncaught exception")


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
            if tool == ref and name == "full" and binding == "lazy":
                damaged(ref, data, opts)
            if tool != ref:
                run("gcc", driver, "-pie", "-Wl,--gc-sections,-rpath,$ORIGIN/native",
                    "-o", "other", "main.o", path)
                execute(Path("other"), [42])


def requirements(ref):
    # NEEDED is a union. The synthesized entry stub suppresses
    # FEATURE_1_AND and USED even if every supplied input is marked.
    body = """
        .section .tdata,"awT",@progbits
        .balign 4
        .globl NAME
        .type NAME,@tls_object
        NAME: .long 42
        .size NAME,4
    """
    files = [annotated(name, body.replace("NAME", name),
                       [(FEATURE, bits)] + [(k, mask) for k in NEEDED + USED])
             for name, bits, mask in [("one", 3, 1), ("two", 1, 2)]]
    args = ["-shared", "-soname", "words.so", *files]
    link(ref, "words.so", args)
    run("ld.bfd", "-o", "native/words.so", *args)
    for path in [Path("words.so"), Path("native/words.so")]:
        inspect(path, [(FEATURE, 1)] + [(k, 3) for k in NEEDED + USED])
    build("gcc", "program.o", [FULL, "-fPIE"],
          "static __thread volatile int state = 42; int main(void) { return state; }")
    args = [*ARGS, "--gc-sections", "program.o", *files]
    link(ref, "program", args)
    run("gcc", "-fuse-ld=bfd", "-pie", "-Wl,--gc-sections", "-o", "native/program", "program.o", *files)
    for path in [Path("program"), Path("native/program")]:
        inspect(path, [(k, 3) for k in NEEDED])
        execute(path, [42])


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
                "-o", "control", "caller.o", path)
            execute(Path("control"), [42])
        check_note(path, 3)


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
        requirements(ref)
        for cc in ["gcc", args.clang]:
            providers(ref, cc, tools)
            if cc == "gcc":
                collected(ref, tools)
            tickets(ref, "g++" if cc == "gcc" else cc, tools)
    print("Protected TLS, split resolver and bound PLTs, collected notes and C++ retry passed")


if __name__ == "__main__":
    main()
