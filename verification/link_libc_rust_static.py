"""Link Rust std, alloc and the panic runtime from rustc's staticlib."""

import argparse
from contextlib import chdir
from pathlib import Path
import struct
import tempfile

from link_dynamic import sections
from link_dynamic_needed import needed
from link_dynamic_objects import link
from link_dynamic_relr import decode
from link_libc_throw import execute
from link_libc_unwind_compare import directory
from link_reference_tools import (
    at, compare_file, compare_linked, hosted, named_sections, refuse_linked, rela_entries, require, run, symbols,
)


SOURCE = Path(__file__).with_suffix(".rs").resolve()
CLIENT = """
#include <pthread.h>
extern int guarded(int);
static void *worker(void *p) { return guarded(1) == 42 ? p : 0; }
int main(void) {
    if (guarded(0) != 42) return 1;
    pthread_t t;
    void *out;
    if (pthread_create(&t, 0, worker, &out) || pthread_join(t, &out) || out != &out) return 2;
    return guarded(1) == 45 ? 42 : 3;
}
"""


def check(ref, path, args, packed):
    link(ref, path, args)
    data = path.read_bytes()
    sec = sections(data)
    require(set(needed(path)) == {"libc.so.6", "libgcc_s.so.1", "ld-linux-x86-64.so.2"}, needed(path))
    require("__dso_handle" not in run("readelf", "-W", "--dyn-syms", path), "exposed handle")
    [h] = named_sections(data, ".text")
    start, _, size = struct.unpack_from("<QQQ", data, h+16)
    target = symbols(path)["rust_eh_personality"][0]
    require(start <= target < start+size, "missing static personality")
    # All CIEs of Rust name one pointer. The addresses of the frames follow from those of their functions.
    slots = {pc-struct.unpack_from("<i", data, fde+8)[0]-8-fde+cie+19+struct.unpack_from("<i", data, cie+19)[0]
             for pc, (_, fde, cie) in directory(data)[2].items() if data[cie+9:cie+14] == b"zPLR\0"}
    require(len(slots) == 1, ("duplicate Rust personality", slots))
    [slot] = slots
    sites = decode(path, packed)
    rows = [(p, kind, i, addend) for p, site, kind, i, addend in
            rela_entries(data, sec, ".rela.dyn") if site == slot]
    if packed:
        position = at(data, slot)
        require(not rows and slot in sites and struct.unpack_from("<Q", data, position) == (target,),
                "missing packed personality relocation")
    else:
        [(p, kind, i, addend)] = rows
        require((kind, i, addend) == (8, 0, target), "wrong personality addend")
        position = p+16
    execute(path, [42])
    # Preserve a valid mapping, symbol and CIE. Change only the addend
    # so the indirect call would enter the middle of the function.
    changed = bytearray(data)
    struct.pack_into("<Q", changed, position, target+1)
    Path("bad").write_bytes(changed)
    compare_file(ref, "bad", *args, failure="link-reference: ")


def compare(ref, path):
    compare_linked(ref, path)
    bad = bytearray(path.read_bytes())
    bad[at(bad, symbols(path)["guarded"][0])] ^= 1
    Path("changed").write_bytes(bad)
    refuse_linked(ref, "changed")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reference", type=Path)
    parser.add_argument("--bald", type=Path)
    args = parser.parse_args()
    ref = args.reference.resolve()
    bald = args.bald.resolve() if args.bald else None
    rustc = Path(run("rustc", "--print", "sysroot").strip()) / "bin" / "rustc"
    with tempfile.TemporaryDirectory() as tmp, chdir(tmp):
        run(rustc, "--edition=2024", "-Copt-level=2", "-Cpanic=unwind", "-Crelocation-model=pie",
            "--crate-type=staticlib", SOURCE, "-o", "std.a")
        run("gcc", "-c", "-O2", "-fPIE", "-x", "c", "-", "-o", "caller.o", source=CLIENT)
        inputs = ["caller.o", "std.a"]
        drivers = ["-fuse-ld=bfd"]
        if bald:
            Path("bin").mkdir()
            Path("bin/ld").symlink_to(bald)
            drivers.append("-B./bin/")
        for driver in drivers:
            run("gcc", driver, "-pie", "-pthread", "-Wl,--gc-sections", *inputs,
                "-ldl", "-lm", "-lgcc_s", "-o", "other")
            execute(Path("other"), [42])
            compare(ref, Path("other"))
        for packed in [False, True]:
            flags = ["-z", "pack-relative-relocs"] if packed else []
            check(ref, Path("packed" if packed else "plain"), hosted("--gc-sections", *flags, *inputs),
                  packed)
    print("Static Rust std, native unwind comparison, typed panics and pthread cleanup passed")


if __name__ == "__main__":
    main()
