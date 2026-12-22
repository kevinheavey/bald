"""Follow calls in a replacement library through both application scopes."""

import argparse
from contextlib import chdir
from pathlib import Path
import struct
import tempfile

from link_dynamic import sections
from link_dynamic_objects import link
from link_dynamic_tls_indirect import build
from link_libc import ARGS
from link_libc_callbacks import MODES
from link_libc_routines import tags
from link_libc_throw import execute
from link_reference_frame_audit import without_sections
from link_reference_tools import assemble, at, rela_entries, require, run, symbol_name

SOURCE = """
TLS volatile int state = 2;
TLS volatile int shadow = 19;
int decoy(void) { return shadow; }
void more(void) { state += 3; }
void scale(void) { state *= 4; }
__attribute__((visibility("hidden"))) void twice(void) { state *= 2; }
void check(void) {
    if (state != 40 && state != 22) __builtin_trap();
}
int value(void) { return state; }
"""
CALLS = """
.section .init,"ax",@progbits
  call more@PLT
  call scale@PLT
  call twice
.section .fini,"ax",@progbits
  call check@PLT
"""


def redirected(ref, app, args, data, tls):
    sec = sections(data)
    start, = struct.unpack_from("<Q", data, tags(data)[12])
    pc = start + (4 if data.startswith(b"\xf3\x0f\x1e\xfa", at(data, start)) else 0) + 18
    require(all(data[at(data, pc+5*i)] == 0xe8 for i in range(3)), "expected three startup calls")
    local = pc+15+struct.unpack_from("<i", data, at(data, pc+11))[0]
    if data.startswith(b"\xf3\x0f\x1e\xfa", at(data, local)):
        local += 4
    require(data.startswith(b"\x48\x8b", at(data, local)), "expected a leading MOV")
    [other] = [q for _, q, k, i, _ in rela_entries(data, sec, ".rela.dyn")
               if k == (18 if tls else 6) and symbol_name(data, sec, i, True) == b"shadow"]
    for field, target in ((pc+11, local+1), (local+3, other)):
        bad = without_sections(data)
        struct.pack_into("<i", bad, at(data, field), target-field-4)
        Path("redirected.so").write_bytes(bad)
        for mode in MODES:
            run(ref, mode, app, *args, "--against", "redirected.so",
                failure="different library callback sequence")


def indirect(ref, lib, folder):
    # The changed library is only reachable through its parent. The
    # direct dependency and the executable are identical in both runs.
    build("gcc", "relay.o", [], "extern int value(void); int relay(void) { return value(); }")
    build("gcc", "client.o", ["-fPIE"], """
extern int relay(void);
static __thread volatile int local = 2;
int main(void) { return local+relay(); }
""")
    flags = ["-rpath", "$ORIGIN"]
    link(ref, "relay.so", [*flags, "-shared", "-soname", "relay.so", "relay.o", lib])
    args = [*flags, *ARGS, "client.o", "relay.so", "--runtime", lib]
    link(ref, "client", args)
    execute(Path("client"), [42])
    for name in ["relay.so", "client"]:
        (folder/name).write_bytes(Path(name).read_bytes())
    (folder/"client").chmod(0o700)
    execute(folder/"client", [24])
    for mode in MODES:
        run(ref, mode, "client", *args, "--against", "relay.so", lib)
        run(ref, mode, folder/"client", *args, "--against", folder/"relay.so", folder/lib,
            failure="different library callback binding")


def exercise(ref, drivers, cc, tls):
    src = SOURCE.replace("TLS", "__thread" if tls else "")
    build(cc, "handlers.o", ["-ftls-model=initial-exec", "-ffunction-sections"], src)
    run(cc, "-O2", "-fPIE", "-c", "-x", "c", "-o", "read.o", "-", source="""
extern int value(void);
static __thread volatile int local = 2;
int main(void) { return local+value(); }
""")
    obj = assemble("calls", CALLS)
    inputs = [obj, "handlers.o"]
    lib = "calls.so"
    flags = ["--gc-sections", "-z", "pack-relative-relocs"]
    link(ref, lib, [*flags, "-shared", "-soname", lib, *inputs])
    args = ["-rpath", "$ORIGIN", *ARGS, "read.o"]
    link(ref, "read", [*args, lib])
    execute(Path("read"), [42])
    # Both shared objects have the same exports and both use exactly
    # the same PLT slots by name. Only the order of the calls differs.
    reverse = assemble("reverse", CALLS.replace("more", "temp").replace("scale", "more")
                       .replace("temp", "scale"))
    folder = Path("reversed")
    folder.mkdir()
    link(ref, folder/lib, [*flags, "-shared", "-soname", lib, reverse, "handlers.o"])
    app = folder/"read"
    app.write_bytes(Path("read").read_bytes())
    app.chmod(0o700)
    execute(app, [24])
    if not tls and cc == "gcc":
        indirect(ref, lib, folder)
    for mode in MODES:
        run(ref, mode, app, *args, lib, "--against", folder/lib,
            failure="different library callback binding")
    for i, driver in enumerate(drivers):
        folder = Path(str(i))
        folder.mkdir(exist_ok=True)
        other = folder/lib
        run("gcc", driver, "-Wl,--gc-sections,-soname,"+lib, "-z", "pack-relative-relocs",
            "-shared", "-o", other, *inputs)
        app = folder/"read"
        app.write_bytes(Path("read").read_bytes())
        app.chmod(0o700)
        data = other.read_bytes()
        redirected(ref, app, [*args, lib], data, tls)
        other.write_bytes(without_sections(data))
        execute(app, [42])
        for mode in MODES:
            run(ref, mode, app, *args, lib, "--against", other)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reference", type=Path)
    parser.add_argument("--bald", type=Path)
    parser.add_argument("--clang", default="clang")
    args = parser.parse_args()
    ref = args.reference.resolve()
    bald = args.bald.resolve() if args.bald else None
    for cc in ["gcc", args.clang]:
        for tls in (False, True):
            with tempfile.TemporaryDirectory() as tmp, chdir(tmp):
                drivers = ["-fuse-ld=bfd"]
                if bald:
                    Path("bin").mkdir()
                    Path("bin/ld").symlink_to(bald)
                    drivers.append("-B./bin/")
                exercise(ref, drivers, cc, tls)
    print("Replacement TLS and ordinary provider calls, ordering and redirected GOT checks passed")


if __name__ == "__main__":
    main()
