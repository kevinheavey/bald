"""Follow C++ handler filters to versioned RTTI slots in a glibc PIE."""

import argparse
from contextlib import chdir
from pathlib import Path
import struct
import subprocess
import tempfile

from link_dynamic import damaged, sections
from link_libc import ARGS
from link_libc_cxx import FLAGS, SOURCE
from link_reference_tools import at, rela_entries, require, run, symbol_name


RANGE = b"_ZTISt12out_of_range"
ALLOC = b"_ZTISt9bad_alloc"
BASE = b"_ZTISt9exception"


def exercise(path, chained):
    cases = [([], 57), (["range", "error"], 42)]
    if chained:
        cases.append((["allocation"], 44))
    for args, status in cases:
        for env in [{}, {"LD_BIND_NOW": "1"}, {"LD_BIND_NOT": "1"}]:
            p = subprocess.run([path.resolve(), *args], env=env, capture_output=True, timeout=10)
            require((p.returncode, p.stdout, p.stderr) == (status, b"", b""), (path, args, env, p))


def inspect(ref, obj, path, names):
    data = path.read_bytes()
    sec = sections(data)
    table, size = sec[".gcc_except_table"]
    relocs = run("readelf", "-Wr", path)
    slots = {}
    changes = []
    for p, address, kind, idx, addend in rela_entries(data, sec, ".rela.dyn"):
        name = symbol_name(data, sec, idx, True)
        if name == b"__gxx_personality_v0":
            continue
        require(kind == 1 and addend == 0 and name.decode()+"@GLIBCXX_3.4" in relocs, name)
        require(data[sec[".dynsym"][0]+idx*24+4] == 0x11, "RTTI must be an object")
        require(address not in slots, "duplicate RTTI slot")
        slots[address] = name
        changes.extend([(".rela.dyn", p-sec[".rela.dyn"][0]+d) for d in [0, 8, 12, 16]])
        changes.append((".gnu.version", idx*2))
    require(sorted(slots.values()) == sorted(n for n in names if n), slots)
    # The handler LSDA follows the cleanup LSDA. Positive type
    # filters count in reverse from the end of the handler table.
    for i, expected in enumerate(names, 1):
        off = size-4*i
        p = table+off
        delta, = struct.unpack_from("<i", data, p)
        if expected:
            require(delta and slots[p+delta] == expected, "wrong catch type")
            require(at(data, p+delta) == p+delta, "unmapped RTTI pointer")
        else:
            require(delta == 0, "catch-all type must be null")
        changes.append((".gcc_except_table", off))
    for label, offset in changes:
        damaged(ref, path, [*ARGS, obj], label, offset, "uncaught exception")


def invalid(ref, obj):
    data = obj.read_bytes()
    sec = sections(data)
    lsda = ".gcc_except_table"
    start, n = sec[lsda]
    chain = data.index(bytes([2, 0, 1, 0x7d]), start, start+n) - start
    pointer = ".data.rel.local.DW.ref."+RANGE.decode()
    [(p, _, _, idx, _), (q, _, _, _, _)] = rela_entries(data, sec, ".rela"+lsda)
    require(symbol_name(data, sec, idx, False) == b"DW.ref."+ALLOC, "missing second filter")
    for off in [start+chain, start+chain+1, start+chain+2, start+chain+3, start+n-1,
                sec[pointer][0], sec[".rela"+pointer][0]+16, sec[".symtab"][0]+24*idx+5,
                p, p+8, p+16, q, q+8, q+16]:
        changed = bytearray(data)
        changed[off] ^= 1
        Path("bad.o").write_bytes(changed)
        run(ref, "-o", "bad", *ARGS, "bad.o", failure="uncaught exception")
        require(not Path("bad").exists(), "published invalid exception table")


def replay(ref, bald, name, second, flags):
    src = SOURCE.replace("catch (...)", "catch (const std::out_of_range&)")
    names = [RANGE]
    if second:
        clause, symbol_name = second
        names.append(symbol_name)
        src = src.replace("return v.at(i);", "if (i == 2) std::__throw_bad_alloc(); return v.at(i);")
        src = src.replace("return cleaned;\n    }",
                          "return cleaned;\n    } catch ("+clause+") { return cleaned+2; }")
    obj = Path(name+".o")
    run("g++", *FLAGS, *flags, "-c", "-x", "c++", "-", "-o", obj, source=src)
    path = Path(name)
    run(ref, "-o", path, *ARGS, obj)
    run(ref, "--check", path, *ARGS, obj)
    inspect(ref, obj, path, names)
    exercise(path, bool(second))
    if name == "pair":
        invalid(ref, obj)
        eager = Path(name+"-now")
        run(ref, "-o", eager, "-z", "now", *ARGS, obj)
        run(ref, "--check", eager, "-z", "now", *ARGS, obj)
        exercise(eager, True)
    for linker, extra in [("gnu", ["-fuse-ld=bfd"])] + ([("bald", ["-B./bin/"])] if bald else []):
        other = Path(name+"-"+linker)
        run("g++", *extra, "-pie", "-o", other, obj)
        exercise(other, bool(second))
        run(ref, "--compare-unwind", other, *ARGS, obj)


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
        replay(ref, bald, "typed", None, ["-O1"])
        replay(ref, bald, "pair", ("const std::bad_alloc&", ALLOC), ["-O1"])
        replay(ref, bald, "base", ("const std::exception&", BASE), ["-O2", "-ffunction-sections"])
        replay(ref, bald, "fallback", ("...", None), ["-O1"])
    print("Lean C++ PIEs passed typed catches, chained actions, RTTI and mutation checks")


if __name__ == "__main__":
    main()
