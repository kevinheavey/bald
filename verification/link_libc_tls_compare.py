"""Compare different x86-64 PIE relaxations and thread templates in loaded coordinates."""

import argparse
from contextlib import chdir
from pathlib import Path
import struct
import tempfile

from link_dynamic_objects import link
from link_dynamic_tls_compare import evidence
from link_libc import exercise
from link_libc_tls_relax import DRIVER, STATE, USES, build
from link_reference_frame_audit import without_sections
from link_reference_tls import tls_header
from link_reference_tools import at, compare_file, compare_linked, execute, hosted, refuse_linked, require, run


def observe(ref, path, args):
    compare_linked(ref, path)
    exercise(path, b"")
    raw = path.read_bytes()
    hidden = Path("without-sections")
    hidden.write_bytes(without_sections(raw))
    hidden.chmod(0o700)
    compare_linked(ref, hidden)
    exercise(hidden, b"")
    return raw


def corrupt(ref, image, args, model):
    syms, rows = evidence(image)
    hdr, init, _, _, _ = tls_header(image, reference=False)
    get, size = struct.unpack_from("<QQ", image, syms[b"get"][1]+8)
    start = at(image, get)

    def bad(off, value=None):
        data = bytearray(image)
        if value is None:
            data[off] ^= 1
        else:
            struct.pack_into("<Q", data, off, value)
        path = Path("changed")
        path.write_bytes(data)
        refuse_linked(ref, path)
        return path

    # The loader could copy or clear a byte of padding, but not one less.
    for p in [hdr+32, hdr+40]:
        extent, = struct.unpack_from("<Q", image, p)
        bad(p, extent-1)
    for p in [hdr+48, init, start, start+size-1]:
        bad(p)
    # The same function at the right address and size can still use
    # the wrong element. Change the unrelocated ADD $8 to ADD $9.
    code = image[start:start+size]
    add = code.find(bytes.fromhex("4883c008"))
    if add >= 0:
        altered = bad(start+add+3)
        altered.chmod(0o700)
        execute(altered, 1)
    if model == "ld":
        # The module step and DTPOFF must agree about which one
        # subtracts the executable's aligned size.
        bad(start+12)
        bad(start+size-5)
    elif model == "ie":
        bad(start+2)
        bad(start+3)
        if (b"v", 18) in rows:
            row, _ = rows[b"v", 18]
            bad(row+16)
            bad(syms[b"v"][1]+8)
            bad(syms[b"v"][1]+16, 0)
        elif code[:3] == bytes.fromhex("488b05"):
            # The reference GOT offset is already filled in the file.
            slot = get+7+struct.unpack_from("<i", code, 3)[0]
            bad(at(image, slot))
    else:
        bad(start+16)
    return (get, hdr, init)


def local(ref, bald):
    build("gcc", "data", STATE)
    build("gcc", "driver", DRIVER, "-fPIE")
    for model, flags in [("ie", ["-ftls-model=initial-exec"]),
                         ("ld", ["-ftls-model=local-dynamic"]), ("gd", [])]:
        build("gcc", "uses", USES, *flags)
        files = ["uses.o", "data.o", "driver.o"]
        args = hosted("-z", "now", "--export-dynamic", *files)
        out = Path(model)
        link(ref, out, args)
        images = [observe(ref, out, args)]
        for kind, options in [("gnu", ["-fuse-ld=bfd"])] + ([("bald", ["-B./bin/"])] if bald else []):
            path = Path(model+"-"+kind)
            run("gcc", *options, "-rdynamic", "-pie", "-Wl,--hash-style=both", "-Wl,-z,now",
                "-o", path, *files, "-pthread")
            images.append(observe(ref, path, args))
        coordinates = {corrupt(ref, data, args, model) for data in images}
        require(len(coordinates) >= 2, "expected distinct physical placements")
    build("gcc", "plain", "int main(void) { return 42; }")
    run("gcc", "-fuse-ld=bfd", "-pie", "-o", "plain", "plain.o")
    compare_file(ref, "plain", *args, failure="link-reference: ")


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
        local(ref, bald)
    print("Independent PIE TLS addresses passed placement, relaxation, stripped and mutation checks")


if __name__ == "__main__":
    main()
