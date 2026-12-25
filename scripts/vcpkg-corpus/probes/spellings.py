"""Which decorated symbols link.exe takes for a plain name in a .def file, and which it prefers.

CMake exports a precompiled header's `__@@_PchSym_...` as `__`, which only link.exe finds."""
import os
import struct
import subprocess
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
import facts  # noqa: E402

HERE = Path.cwd()
ALONE = ["n@@8", "n@@_Pch@x", "n@@", "n@@Y", "n@8", "n@", "n@x", "_n@8", "@n@8", "_n", "?n@@YAXXZ", "?n@@3HA", "?n@@Q", "?n@s@@YAXXZ", "?n@", "n$x"]
PAIRS = [("n@@8", "?n@@YAXXZ"), ("n@@8", "?n@@3HA"), ("n@@8", "n@@16"), ("n@@_Pch@x", "n@@8"), ("n@@8", "@n@8"), ("n@@8", "_n@8"), ("n@@8", "n@8")]


def coff(machine, names):
    """An object whose .data holds one byte for each name."""
    strings, symbols = b"", b""
    for at, name in enumerate(names):
        symbols += struct.pack("<IIIhHBB", 0, 4+len(strings), at, 1, 0, 2, 0)
        strings += name.encode()+b"\0"
    head = struct.pack("<HHIIIHH", machine, 1, 0, 60+len(names), len(names), 0, 0)
    section = struct.pack("<8sIIIIIIHHI", b".data", 0, 0, len(names), 60, 0, 0, 0, 0, 0xC0300040)
    return head+section+bytes(range(1, len(names)+1))+symbols+struct.pack("<I", 4+len(strings))+strings


def main():
    failed = 0
    linkers = {"link": os.environ["REAL_LINK"], "lld": os.environ["LLD"], "bald": os.environ["BALD"]}
    for arch, machine in (("x64", 0x8664), ("arm64", 0xAA64), ("x86", 0x14C)):
        # On x86 a C name has an underscore, but a .def file names it without.
        cases = [(name,) for name in ALONE] + [order for pair in PAIRS for order in (pair, pair[::-1])]
        for i, names in enumerate(cases):
            Path("n.obj").write_bytes(coff(machine, names) if arch != "x86" else coff(machine, [*names, "@feat.00"]))
            for kind in ("", " DATA"):
                Path("n.def").write_text(f"EXPORTS\n  n{kind}\n")
                shown = {}
                for linker, path in linkers.items():
                    out = HERE / f"{arch}-{i}-{linker}{kind.strip()}.dll"
                    done = subprocess.run([path, "/nologo", "/dll", "/noentry", f"/machine:{arch}", "/def:n.def", f"/out:{out}", "n.obj",
                                           *(["/safeseh:no"] if arch == "x86" else [])],
                                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=300)
                    if done.returncode:
                        shown[linker] = "refused"
                        continue
                    data = out.read_bytes()
                    pe = struct.unpack_from("<I", data, 0x3C)[0]
                    count, optional = struct.unpack_from("<H", data, pe+6)[0], struct.unpack_from("<H", data, pe+20)[0]
                    rows = [struct.unpack_from("<8sIIII", data, pe+24+optional+40*n) for n in range(count)]
                    value = next(data[r[4]] for r in rows if r[0].startswith(b".data"))
                    where = facts.import_library(out.with_suffix(".lib"))
                    export = facts.image(out)["exports"]
                    shown[linker] = f"{export} library {where} first byte {value}"
                same = shown["link"].replace("-link", "-bald") == shown["bald"]
                # Of two symbols that both fit, Bald takes LLD's. It marks variables as data also without DATA.
                failed += not same and len(names) == 1 and bool(kind)
                print(f"{arch} {' and '.join(names)}{kind}: {'same' if same else 'DIFFERENT'}")
                for linker, row in shown.items():
                    if linker != "bald" or not same:
                        print(f"    {linker}: {row}")
    return failed


if __name__ == "__main__":
    sys.exit(main())
