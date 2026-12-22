"""Read private IE offsets and GNU2 descriptors in a TLS dependency."""

import argparse
from contextlib import chdir
from pathlib import Path
import struct
import subprocess
import tempfile

from link_dynamic import sections
from link_dynamic_objects import link
from link_dynamic_tls_indirect import build
from link_libc import ARGS, exercise
from link_reference_frame_audit import without_sections
from link_reference_tls import tls_header
from link_reference_tools import rela_entries, require, run


LIBRARY = """
static __thread volatile int local = 17;
__attribute__((visibility("hidden"))) __thread volatile int hidden = 3;
__thread volatile int visible = 11;
static __thread int zero __attribute__((aligned(64)));
int *where(void) { return &zero; }
int value(void) { return local + hidden + visible; }
"""
MAIN = """
#include <pthread.h>
extern __thread volatile int visible;
int *where(void);
int value(void);
static int *initial;
static void *worker(void *arg) {
    if (where() == initial || *where() || visible != 11 || value() != 31) return 0;
    visible = 0;
    *where() = 100;
    return value() == 20 ? arg : 0;
}
int main(void) {
    pthread_t t;
    void *p;
    initial = where();
    if (*initial || value() != 31) return 1;
    *initial = 6;
    visible = 16;
    if (pthread_create(&t, 0, worker, &t) || pthread_join(t, &p) || p != &t) return 2;
    return value() + *initial;
}
"""


def mutations(ref, data, args, kind):
    sec = sections(data)
    header, _, _, length, _ = tls_header(data)
    tls = struct.unpack_from("<Q", data, header+16)[0]
    rows = [r for table in [".rela.dyn", ".rela.plt"] if table in sec
            for r in rela_entries(data, sec, table) if r[2] == kind]
    private = [r for r in rows if not r[3]]
    require(private and any(r[3] for r in rows), rows)
    p = private[0][0]
    changes = [(p+16, length), (p+16, 2**64-1), (p, tls)]
    if kind == 18:
        start, size = sec[".dynamic"]
        [flags] = [i+8 for i in range(start, start+size, 16)
                   if struct.unpack_from("<Q", data, i)[0] == 30]
        changes.append((flags, struct.unpack_from("<Q", data, flags)[0] & ~16))
    else:
        # The second word of the descriptor belongs to the same request.
        other = next(r for r in rows if r[3])
        changes.append((other[0], private[0][1]+8))
    for pos, value in changes:
        bad = without_sections(data)
        struct.pack_into("<Q", bad, pos, value)
        Path("broken.so").write_bytes(bad)
        run(ref, "-o", "invalid", *args, "broken.so", failure="uncaught exception")
        require(not Path("invalid").exists(), ("bad private TLS library", pos, value))


def redirects(ref, data, kind, args, out):
    sec = sections(data)
    rows = [r for table in [".rela.dyn", ".rela.plt"] if table in sec
            for r in rela_entries(data, sec, table) if r[2] == kind and not r[3]]
    # Keep all offsets in bounds. Every change must still be rejected
    # when the executable and public symbol table stay byte-identical.
    a = rows[0]
    b = rows[-1]
    length = tls_header(data)[3]
    changes = [[(a[0]+16, (a[4]+4) % length)]]
    if a[4] != b[4]:
        changes.append([(a[0]+16, b[4]), (b[0]+16, a[4])])
    for edits in changes:
        bad = without_sections(data)
        for pos, value in edits:
            struct.pack_into("<Q", bad, pos, value)
        Path("broken.so").write_bytes(bad)
        for mode in ["--compare-tls", "--compare-unwind"]:
            run(ref, mode, out, *args, "private.so", "--against", "broken.so",
                failure="different private TLS dependency")


def providers(ref, tools, cc, flag, kind):
    build(cc, "private.o", [flag, "-ffunction-sections", "-fdata-sections"], LIBRARY)
    build(cc, "main.o", ["-fPIE"], MAIN)
    args = ["-rpath", "$ORIGIN", *ARGS, "main.o"]
    lib = Path("private.so")
    opts = ["-shared", "-soname", lib, "private.o"]
    out = Path("client")
    for i, tool in enumerate(tools):
        run(tool, "--eh-frame-hdr", "-o", lib, *opts)
        data = lib.read_bytes()
        mutations(ref, data, args, kind)
        lib.write_bytes(without_sections(data))
        out.unlink(missing_ok=True)
        link(ref, out, [*args, lib])
        exercise(out, b"")
        redirects(ref, data, kind, args, out)
        if i == 0:
            Path("first.so").write_bytes(lib.read_bytes())
        for mode in ["--compare-tls", "--compare-unwind"]:
            run(ref, mode, out, *args, "first.so", "--against", lib)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("ref", type=Path)
    parser.add_argument("--bald", type=Path)
    parser.add_argument("--clang", default="clang")
    args = parser.parse_args()
    ref = args.ref.resolve()
    tools = ["ld.bfd"] + ([args.bald.resolve()] if args.bald else [])
    with tempfile.TemporaryDirectory() as root, chdir(root):
        for cc in ["gcc", args.clang]:
            providers(ref, tools, cc, "-ftls-model=initial-exec", 18)
            probe = subprocess.run([cc, "-mtls-dialect=gnu2", "-x", "c", "-c", "-o", "/dev/null", "-"],
                                   input=b"", capture_output=True)
            if probe.returncode == 0:
                providers(ref, tools, cc, "-mtls-dialect=gnu2", 36)
    print("Private TLS dependency offsets, descriptors, stripped libraries and pthreads passed")


if __name__ == "__main__":
    main()
