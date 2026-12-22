"""Follow stripped C++ handler tables and detect redirected catches and actions."""

import argparse
from contextlib import chdir
from pathlib import Path
import struct
import tempfile

from link_dynamic import sections
from link_dynamic_objects import link
from link_libc import ARGS
from link_libc_throw import CATCH, THROW, execute
from link_libc_unwind_compare import directory, main_pc, signed
from link_reference_frame_audit import without_sections
from link_reference_tools import at, rela_entries, require, run, symbol_name


def handler(data, pc, row):
    _, fde, cie = row
    require(data[cie+9:cie+13] == b"zPLR" and data[fde+16] == 4, "expected a handler")
    address = pc-signed(data, fde+8)-8
    lsda = address+17+signed(data, fde+17)
    return address, lsda


def exercise(ref, out, args):
    data = out.read_bytes()
    bare = Path("stripped")
    bare.write_bytes(without_sections(data))
    bare.chmod(0o700)
    execute(bare, [57, 44, 42, 54])
    run(ref, "--compare-unwind", bare, *args)
    _, _, rows = directory(data)
    main = main_pc(data)
    frame, table = handler(data, main, rows[main])
    _, fde, cie = rows[main]
    start = at(data, table)
    # The short GCC table has an explicit type offset, one-byte
    # call-site length and at least one throwing call.
    require(data[start:start+2] == b"\xff\x9b" and data[start+3] == 1 and
            max(data[start+2], data[start+4]) < 128, "unexpected type layout")
    end = start+3+data[start+2]
    actions = start+5+data[start+4]
    require(data[actions:end-12] and data[end-12:end-8] == bytes(4), "missing catch-all")
    sec = sections(data)
    slots = {symbol_name(data, sec, idx, True): (p, site)
             for p, site, kind, idx, _ in rela_entries(data, sec, ".rela.dyn") if kind == 1}
    i, lo = slots[b"_ZTIi"]
    j, hi = slots[b"_ZTIl"]
    fields = {p: table+(p-start)+signed(data, p) for p in [end-8, end-4]}
    require(set(fields.values()) == {lo, hi}, "wrong catch targets")

    def reject(changed, why="different runtime personality"):
        Path("changed").write_bytes(without_sections(changed))
        run(ref, "--compare-unwind", "changed", *args, failure=why)

    # Swap two legitimate type requests without touching a call site.
    changed = bytearray(data)
    changed[i+12:i+16], changed[j+12:j+16] = data[j+12:j+16], data[i+12:i+16]
    reject(changed)
    # Keep both requests and change the signed field or the zero
    # catch-all. Neither changes any relocation, CFA or directory byte.
    for p, value in fields.items():
        changed = bytearray(data)
        struct.pack_into("<i", changed, p, lo+hi-value-(table+p-start))
        reject(changed)
    for p in [end-12, actions, actions+1, start+5, start+6, start+7, start+8]:
        changed = bytearray(data)
        changed[p] ^= 1
        reject(changed)

    # Redirect the personality pointer to a live type slot.
    changed = bytearray(data)
    cie_address = frame+4-struct.unpack_from("<I", data, fde+4)[0]
    struct.pack_into("<i", changed, cie+19, lo-cie_address-19)
    reject(changed)
    # Alias the thrower's cleanup table to main's typed table.
    [other] = [pc for pc, row in rows.items() if pc != main and row[2] == cie]
    addr, _ = handler(data, other, rows[other])
    changed = bytearray(data)
    struct.pack_into("<i", changed, rows[other][1]+17, table-addr-17)
    reject(changed, "overlapping runtime handlers")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("ref", type=Path)
    parser.add_argument("--bald", type=Path)
    args = parser.parse_args()
    ref = args.ref.resolve()
    bald = args.bald.resolve() if args.bald else None
    with tempfile.TemporaryDirectory() as root, chdir(root):
        if bald:
            Path("bin").mkdir()
            Path("bin/ld").symlink_to(bald)
        inputs = ["throw.o", "catch.o"]
        for name, src in zip(inputs, [THROW, CATCH], strict=True):
            run("g++", "-O1", "-fPIC", "-ftls-model=initial-exec", "-ffunction-sections",
                "-fdata-sections", "-x", "c++", "-c", "-", "-o", name, source=src)
        options = ["--gc-sections", "-z", "pack-relative-relocs", *ARGS, *inputs]
        path = Path("reference")
        link(ref, path, options)
        exercise(ref, path, options)
        for option in ["-fuse-ld=bfd"] + (["-B./bin/"] if bald else []):
            run("g++", option, "-pie", "-Wl,--gc-sections,-z,pack-relative-relocs",
                "-o", "other", *inputs)
            exercise(ref, Path("other"), options)
    print("Stripped C++ handlers passed type, action, landing pad, overlap and personality checks")


if __name__ == "__main__":
    main()
