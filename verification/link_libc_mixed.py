"""Check GCC hot and cold code with interleaved ordinary and exception FDEs."""

import argparse
from contextlib import chdir
from pathlib import Path
import struct
import tempfile

from link_dynamic import sections
from link_dynamic_objects import link
from link_libc_cxx import SOURCE, execute
from link_libc_throw import changed_input, compare, unread_table
from link_libc_types import exercise
from link_libc_unwind_compare import directory
from link_reference_tools import hosted, refuse_flips, require, run, symbols


NESTED = """
#include <new>
#include <stdexcept>
__thread volatile int counter = 37;
__attribute__((noinline)) int helper(int n) {
    if (n == 1) return 20;
    if (n == 2) std::__throw_bad_alloc();
    std::__throw_out_of_range_fmt("bad %d", n);
}
struct G { ~G(){counter+=3;} };
int main(int argc, char **argv){
  try {
    G guard;
    try {return helper(argc)+counter;}
    catch(const std::bad_alloc&){counter+=2;throw;}
  }
  catch(const std::bad_alloc&){return counter==42 ? 44 : 1;}
  catch(const std::out_of_range&){return counter==40 ? 42 : 2;}
  catch(...){return 1;}
}
"""


def dormant(ref, bald):
    # The hot path returns without calling anything. GCC still gives
    # it a typed LSDA with a duplicate copy of the cold action graph.
    run("gcc", "-O2", "-fPIE", "-x", "c", "-c", "-", "-o", "entry.o",
        source="extern int answer(int); int main(int n, char **v){return answer(n>1);}")
    for mode in ["-fPIE", "-fPIC"]:
        run("g++", "-O2", mode, "-freorder-blocks-and-partition", "-x", "c++", "-c", "-",
            "-o", "split.o", source='extern "C" int answer(int n) { try { if(n) throw 42; '
            'return 1; } catch(int i) {return i;} }')
        data = Path("split.o").read_bytes()
        here, size = sections(data)[".gcc_except_table"]
        prefix = bytes.fromhex("ff 9b 09 01 00 01 00 00")
        require(size > 12 and data[here:here+8] == prefix, "missing empty typed partition")
        files = ["entry.o", "split.o"]
        out = Path("split"+mode)
        args = hosted(*files)
        compare(ref, bald, out, args, files, [1, 42])
        image = out.read_bytes()
        refuse_flips(ref, out, args, [image.index(prefix, sections(image)[".gcc_except_table"][0])+5])
        for off, v in [(2, 4), (4, 1), (5, 0), (6, 127), (8, 1)]:
            bad = bytearray(data)
            bad[here+off] = v
            unread_table(ref, bad, *hosted("entry.o", "bad.o"))


def nested(ref, bald):
    for mode in ["-O1", "-O2"]:
        obj = Path("nested.o")
        run("g++", mode, "-std=c++17", "-fPIE", "-fcf-protection=none",
            "-c", "-x", "c++", "-", "-o", obj, source=NESTED)
        out = Path("nested"+mode)
        args = hosted(obj)
        link(ref, out, args)
        exercise(out, True)
        require("__cxa_rethrow@CXXABI_1.3" in run("readelf", "-Wr", out), "missing rethrow")
        for extra in ["-fuse-ld=bfd"] + (["-B./bin/"] if bald else []):
            run("g++", extra, "-pie", "-o", "other", obj)
            exercise(Path("other"), True)
        if mode == "-O1":
            # The first call enters at 9. A rethrow enters at 7,
            # through the cleanup and the outer catch filters.
            data = obj.read_bytes()
            table, width = sections(data)[".gcc_except_table"]
            pairs = bytes([3, 0, 2, 125, 1, 125, 0, 125, 1, 125])
            pos = data.index(pairs, table, table+width)
            require(data[table+8] == 9 and data[table+12] == 7, "wrong call-site roots")
            for off, value in [(8, 8), (12, 127), (12, 255), (pos-table, 4),
                               (pos-table+1, 125), (pos-table+3, 127), (pos-table+5, 124),
                               (pos-table+7, 1), (pos-table+9, 255)]:
                bad = bytearray(data)
                bad[table+off] = value
                unread_table(ref, bad, *hosted("bad.o"))
            image = out.read_bytes()
            refuse_flips(ref, out, args, [image.index(pairs, sections(image)[".gcc_except_table"][0])+6])


def frame(image, p, tag):
    aug = 4 if tag == b"zPLR" else 0
    require(image[p+16] == aug, ("bad augmentation", tag, p))
    width, = struct.unpack_from("<I", image, p)
    # The assembler and each linker align a frame with their own number of trailing DW_CFA_nop.
    return tag, struct.unpack_from("<I", image, p+12)[0], image[p+17+aug:p+4+width].rstrip(b"\0")


def scan(image):
    start, n = sections(image)[".eh_frame"]
    end = start + n
    cies = {}
    records = []
    p = start
    while p < end:
        width, back = struct.unpack_from("<II", image, p)
        require(width >= 16 and p+4+width <= end, ("bad frame extent", width))
        if back:
            group = p+4-back
            records.append((p, group, frame(image, p, cies[group])))
        else:
            cies[p] = image[p+9:p+14].split(b"\0", 1)[0]
        p += 4+width
    require(p == end and sorted(cies.values()) == [b"zPLR", b"zR"], cies)
    return cies, records


def inspect(ref, obj, out, args):
    original = obj.read_bytes()
    cies, inputs = scan(original)
    image = out.read_bytes()
    # The startup files have frames too.
    names = {name for name, (_, kind) in symbols(obj).items() if kind in "tTwW"}
    own = {pc for name, (pc, _) in symbols(out).items() if name in names}
    records = []
    for pc, (_, p, cie) in directory(image)[2].items():
        if pc in own:
            records.append((p, frame(image, p, image[cie+9:cie+14].split(b"\0", 1)[0])))
    require(sorted(r for _, r in records) == sorted(r for _, _, r in inputs), "lost or changed CFA program")
    sec = sections(image)
    table, width = sec[".gcc_except_table"]
    targets = []
    for pos, (tag, _, _) in records:
        if tag == b"zPLR":
            field = pos+17
            targets.append(field+struct.unpack_from("<i", image, field)[0])
    require(len(targets) == len(set(targets)) and all(table <= p < table+width for p in targets),
            "wrong LSDA after regrouping")
    refuse_flips(ref, out, args, [p+4 for p, _ in records])
    # A valid earlier CIE can still have the wrong augmentation, and makes another frame.
    for p, group, _ in inputs:
        for other in cies:
            if group != other and other < p:
                bad = bytearray(original)
                struct.pack_into("<I", bad, p+4, p+4-other)
                changed_input(ref, out, bad, *hosted("bad.o"))
                if cies[other] == b"zPLR":
                    # The header announces a pointer to an exception table, which this record does not have.
                    unread_table(ref, bad, *hosted("bad.o"))
    return list(cies.values()), any(group < max(cies) < p for p, group, _ in inputs)


def check(ref, bald):
    flags = ["-O2", "-std=c++17", "-fPIE", "-fcf-protection=none"]
    body = SOURCE.replace("int main(", "int run(") + """
        int main(int argc, char **argv) { return run(argc, argv); }
    """
    initial = "__attribute__((noinline)) int add(int n) {return n+1;}\n"
    seen = set()
    interleaved = False
    for i, src in enumerate([body, initial+body.replace("return 15;", "return add(14);")]):
        if i:
            src = src.replace("catch (...)", "catch (const std::out_of_range&)")
        options = [] if i == 0 else ["-ffunction-sections", "-fdata-sections"]
        obj = Path(f"mixed{i}.o")
        run("g++", *flags, *options, "-c", "-x", "c++", "-", "-o", obj, source=src)
        out = Path(f"mixed{i}")
        args = hosted(obj)
        link(ref, out, args)
        execute(out)
        order, crossed = inspect(ref, obj, out, args)
        seen.add(tuple(order))
        interleaved |= crossed
        for extra in ["-fuse-ld=bfd"] + (["-B./bin/"] if bald else []):
            run("g++", extra, "-pie", "-o", "other", obj)
            execute(Path("other"))
    require(len(seen) == 2 and interleaved, "missing GCC frame order or interleaved FDE")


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
        check(ref, bald)
        nested(ref, bald)
        dormant(ref, bald)
    print("Lean C++ mixed CIE orders, non-adjacent FDEs, cold partitions and rethrows passed")


if __name__ == "__main__":
    main()
