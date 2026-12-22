"""Link Rust std, alloc and the panic runtime from rustc's staticlib."""

import argparse
from contextlib import chdir
from pathlib import Path
import struct
import tempfile

from link_dynamic import frame_index, sections
from link_dynamic_code import address
from link_dynamic_needed import needed
from link_dynamic_relr import decode
from link_libc import ARGS
from link_libc_throw import execute
from link_reference_tools import at, rela_entries, require, run


# These commands link the whole Rust staticlib. A packed link can take
# over a minute even on an otherwise idle core.
STD_TIMEOUT = 240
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
    run(ref, "-o", path, *args, timeout=STD_TIMEOUT)
    data = path.read_bytes()
    sec = sections(data)
    require(set(needed(path)) == {"libc.so.6", "libgcc_s.so.1"}, needed(path))
    require("__dso_handle" not in run("readelf", "-W", "--dyn-syms", path), "exposed handle")
    start, size = sec[".text"]
    target = address(path, "rust_eh_personality")
    require(start <= target < start+size, "missing static personality")
    pointer = sec[".eh_frame"][0]+frame_index(data, True)+19
    slot = pointer+struct.unpack_from("<i", data, pointer)[0]
    sites = decode(path, packed)
    rows = [(p, kind, i, addend) for p, site, kind, i, addend in
            rela_entries(data, sec, ".rela.dyn") if site == slot]
    if packed:
        require(not rows and slot in sites and struct.unpack_from("<Q", data, slot) == (target,),
                "missing packed personality relocation")
        position = slot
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
    run(ref, "--check", "bad", *args, failure="uncaught exception", timeout=STD_TIMEOUT)


def compare(ref, path, inputs):
    args = ["--gc-sections", *ARGS, *inputs]
    run(ref, "--compare-unwind", path, *args, timeout=STD_TIMEOUT)
    # Some versions of GNU ld also retain hidden weak definitions
    # shared with libgcc_s. Keep their symbol and FDE, change the body.
    for line in run("readelf", "-Ws", path).splitlines():
        fields = line.split()
        if (len(fields) == 8 and fields[3:6] == ["FUNC", "WEAK", "HIDDEN"] and
                fields[7] in {"__udivti3", "__extendhfsf2", "__truncsfhf2"}):
            bad = bytearray(path.read_bytes())
            bad[at(bad, int(fields[1], 16))] ^= 1
            Path("changed").write_bytes(bad)
            run(ref, "--compare-unwind", "changed", *args,
                failure="unmatched candidate frame", timeout=STD_TIMEOUT)
            break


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
            compare(ref, Path("other"), inputs)
        for packed in [False, True]:
            flags = ["-z", "pack-relative-relocs"] if packed else []
            check(ref, Path("packed" if packed else "plain"), ["--gc-sections", *flags, *ARGS, *inputs],
                  packed)
    print("Static Rust std, native unwind comparison, typed panics and pthread cleanup passed")


if __name__ == "__main__":
    main()
