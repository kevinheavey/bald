"""Link rustc codegen units, a C relay and a Rust library with separate TLS."""

import argparse
from contextlib import chdir
from pathlib import Path
import struct
import subprocess
import tempfile

from link_dynamic import sections
from link_dynamic_objects import link
from link_libc_rust import linked
from link_libc_throw import unread_table
from link_libc_unwind_compare import directory
from link_reference_tls import tls_header
from link_reference_tools import (
    compare_linked, named_sections, refuse_flips, rela_entries, require, run, symbol_name, symbols,
)


SOURCE = Path(__file__).with_suffix(".rs").resolve()

RELAY = """
extern int fallible(int);
int relay(int n) { return fallible(n)+1; }
"""


def execute(path):
    for mode in [{}, {"LD_BIND_NOW": "1"}, {"LD_BIND_NOT": "1"}]:
        for i, value in enumerate([57, 42, 44]):
            p = subprocess.run([path.resolve(), *(["arg"]*i)], env={**mode, "RUST_BACKTRACE": "0"},
                               capture_output=True, timeout=10)
            require((p.returncode, p.stdout) == (value, b""), (path, mode, p))
            if i == 2:
                require(b"Rust panic through C" in p.stderr and SOURCE.name.encode() in p.stderr, p)
            else:
                require(not p.stderr, p)


def inspect(ref, path, args, callee_first, mutate):
    data = path.read_bytes()
    sec = sections(data)
    _, template, size, mem, _ = tls_header(data)
    values = (25, 11) if callee_first else (11, 25)
    require(size == mem == 8 and struct.unpack_from("<II", data, template) == values,
            "wrong TLS initializers or object order")
    targets = {}
    pointers = []
    for p, site, kind, idx, addend in rela_entries(data, sec, ".rela.dyn"):
        if kind == 1:
            pointers.append((site, symbol_name(data, sec, idx, True), addend))
        if kind == 8:
            targets[addend] = (p, site)
    # The field of each CIE with a personality, and the pointer that it names.
    fields = {}
    for pc, (_, fde, cie) in directory(data)[2].items():
        if data[cie+9:cie+14] == b"zPLR\0":
            field = pc-struct.unpack_from("<i", data, fde+8)[0]-8-fde+cie+19
            fields[cie+19] = field+struct.unpack_from("<i", data, cie+19)[0]
    require([(site, b"rust_eh_personality", 0) for site in set(fields.values())] == pointers,
            "duplicate Rust personality")
    # Cross-object GOTPCREL calls into regular objects use relative
    # slots. The PLT resolver must never be asked to find those names.
    [h] = named_sections(data, ".got")
    start, _, size = struct.unpack_from("<QQQ", data, h+16)
    names = symbols(path)
    flips = [*fields, sec[".tdata"][0]+4, sec[".gcc_except_table"][0]+1]
    for name in ["reader", "relay"]:
        p, site = targets[names[name][0]]
        require(start <= site < start+size and site%8 == 0, "missing regular GOT slot")
        flips.append(p+16)
    if mutate:
        refuse_flips(ref, path, args, flips)


def malformed(ref, runtime):
    data = Path("driver.o").read_bytes()
    prefix = b"\x7f\0\0\0\x01\x7d"
    (start, size), = [bounds for name, bounds in sections(data).items()
                      if name.startswith(".gcc_except_table") and name.endswith("4main")]
    pos = data.index(prefix, start, start+size)
    # -1 names the empty exception specification, 0 is cleanup and
    # the catch points back to that cleanup. The last byte protected
    # here terminates the negative filter at the encoded type base.
    base = start+3+data[start+2]
    require(data[start+2] < 128 and pos+10 <= base < start+size, "unexpected LSDA encoding")
    for offset, byte in [(pos, 126), (pos+3, 127), (pos+4, 2), (pos+5, 126),
                         (pos+5, 127), (base, 1)]:
        changed = bytearray(data)
        changed[offset] = byte
        unread_table(ref, changed, *linked(runtime, "bad.o", "relay.o", "callee.o"))
    link(ref, "good", linked(runtime, "driver.o", "relay.o", "callee.o"))
    loser = bytearray(Path("callee.o").read_bytes())
    loser[sections(loser)[".rela.data.DW.ref.rust_eh_personality"][0]+16] ^= 1
    Path("bad.o").write_bytes(loser)
    link(ref, "bad", linked(runtime, "driver.o", "relay.o", "bad.o"))
    require(Path("bad").read_bytes() == Path("good").read_bytes(), "used the discarded personality")


def programs(ref, bald, rustc, libdir, runtime, clang):
    flags = ["--edition=2024", "-Copt-level=2", "-Cprefer-dynamic", "-Cpanic=unwind",
             "-Crelocation-model=pie", "--emit=obj", SOURCE]
    run(rustc, *flags, "--crate-name", "driver", "-o", "driver.o")
    run(rustc, *flags, "--crate-name", "callee", "--crate-type=lib", "--cfg", "callee", "-o", "callee.o")
    Path("units").mkdir()
    run(rustc, *flags, "--crate-name", "driver", "-Ccodegen-units=4", "--out-dir", "units")
    units = sorted(Path("units").glob("*.o"))
    require(len(units) > 1, "expected multiple codegen units")
    for k, compiler in enumerate(["gcc", clang]):
        run(compiler, "-c", "-O2", "-fPIE", "-fexceptions", "-x", "c", "-",
            "-o", "relay.o", source=RELAY)
        if k == 0:
            malformed(ref, runtime)
        for i, caller in enumerate([["driver.o"], units]):
            inputs = [*caller, "relay.o", "callee.o"]
            if i != k:
                inputs.reverse()
            args = linked(runtime, "-z", "now" if k else "lazy", "-z", "relro", *inputs)
            path = Path(f"pie-{k}-{i}")
            link(ref, path, args)
            inspect(ref, path, args, i != k, not i and not k)
            execute(path)
            for option in ["-fuse-ld=bfd"] + (["-B./bin/"] if bald else []):
                run("gcc", option, "-pie", "-Wl,-rpath,"+str(libdir), "-o", "other",
                    *inputs, runtime, "-lgcc_s")
                execute(Path("other"))
                compare_linked(ref, "other")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("ref", type=Path)
    parser.add_argument("--bald", type=Path)
    parser.add_argument("--clang", default="clang")
    args = parser.parse_args()
    ref = args.ref.resolve()
    bald = args.bald.resolve() if args.bald else None
    rustc = Path(run("rustc", "--print", "sysroot").strip()) / "bin" / "rustc"
    libdir = Path(run("rustc", "--print", "target-libdir").strip())
    [runtime] = libdir.glob("libstd-*.so")
    with tempfile.TemporaryDirectory() as directory, chdir(directory):
        if bald:
            Path("bin").mkdir()
            Path("bin/ld").symlink_to(bald)
        programs(ref, bald, rustc, libdir, runtime, args.clang)
    print("Lean Rust codegen units, TLS, typed panic payloads and C-unwind cleanup passed")


if __name__ == "__main__":
    main()
