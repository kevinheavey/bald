"""Pthread TLS across translation units, callbacks, ordinary BSS and cross-file code."""

import argparse
from contextlib import chdir
from pathlib import Path
import shutil
import struct
import tempfile

from link_dynamic import damaged, sections
from link_dynamic_objects import link
from link_dynamic_tls import shorten
from link_dynamic_tls_use import refuse_object
from link_libc import exercise
from link_reference_tls import tls_header
from link_reference_tools import assemble, at, compare_linked, hosted, refuse_flips, rela_entries, require, run, symbols


MAIN = """
#include <pthread.h>
#include <stdlib.h>
extern __thread int seed, calls, bonus, turns;
extern int step(void);
static int ready;

__attribute__((constructor)) static void init(void) {
    seed += 2;
    ready = 1;
}

__attribute__((destructor)) static void done(void) {
    if (seed != 32 || calls != 1 || bonus != 7 || turns != 2) abort();
}

static void *worker(void *p) {
    if (seed != 30 || calls != 0 || bonus != 7 || turns != 0) return 0;
    if (step() != 38 || calls != 1 || turns != 2) return 0;
    seed = 77;
    return p;
}

int main(void) {
    if (!ready || seed != 32 || calls != 0 || turns != 0 || step() != 40) return 1;
    pthread_t t;
    void *answer;
    if (pthread_create(&t, 0, worker, &t) || pthread_join(t, &answer) || answer != &t) return 2;
    return seed + calls + bonus + turns;
}
"""
STATE = """
__thread int seed = 30;
__thread int calls __attribute__((aligned(64)));
extern int extra(void);
int step(void) { return seed + ++calls + extra(); }
"""
EXTRA = """
__thread int bonus __attribute__((aligned(32))) = 7;
__thread int turns;
int extra(void) { turns += 2; return bonus; }
"""


def compare(ref, bald, objects):
    for option in ["-fuse-ld=bfd"] + (["-B./bin/"] if bald else []):
        run("gcc", option, "-o", "other", "-pie", *objects, "-pthread")
        exercise(Path("other"), b"")
        compare_linked(ref, "other")


def offsets_in_got(image, length, align):
    """The words of the GOT that are offsets from the thread pointer, which are negative, as offsets in the template."""
    got, size = sections(image)[".got"]
    end = (length+align-1)//align*align
    words = {got+8*i: word for i, (word,) in enumerate(struct.iter_unpack("<q", image[got:got+size]))}
    return {p: end+word for p, word in words.items() if -end <= word < 0}


def programs(ref, bald, cc):
    for model in ["local-exec", "initial-exec"]:
        flags = ["-ftls-model="+model] if model == "local-exec" else ["-fno-plt"]
        for stem, body in [("main", MAIN), ("state", STATE), ("extra", EXTRA)]:
            run(cc, "-fPIE", "-O2", "-ffunction-sections", "-fdata-sections", *flags,
                "-x", "c", "-c", "-o", stem+".o", "-", source=body)
        objects = ["state.o", "main.o", "extra.o"]
        compare(ref, bald, objects)
        for i, order in enumerate([objects, objects[::-1]]):
            out = Path(f"{model}-{i}")
            args = hosted("-z", ["lazy", "now"][i], *order)
            link(ref, out, args)
            exercise(out, b"")
            image = out.read_bytes()
            sec = sections(image)
            ph, start, size, length, align = tls_header(image)
            require(align == 64 and size < length, (size, length, align))
            require(".bss" in sec and ".tbss" in sec and ".init_array" in sec and
                    ".fini_array" in sec and ".eh_frame_hdr" in sec, sec)
            require("R_X86_64_TPOFF" not in run("readelf", "-Wr", out), "runtime fixup")
            require(" TLS " not in run("readelf", "--dyn-syms", out), "exported private TLS")
            slots = offsets_in_got(image, length, align)
            if model == "initial-exec":
                offsets = set(slots.values())
                require(len(slots) == len(offsets) == 4, (slots, "expected one offset for each of four TLS objects"))
                initializers = {struct.unpack_from("<i", image, start+d)[0]
                                for d in offsets if d < size}
                require(initializers == {7, 30}, (offsets, initializers))
            else:
                require(not slots, "unnecessary TLS slots")
            refuse_flips(ref, out, args, [
                *slots, *(sec[label][0] for label in [".tdata", ".eh_frame_hdr", ".rela.dyn"]), ph+33, ph+48])
            shorten(ref, image, ph)


def fields(ref, bald):
    data = assemble("defs", """
.section .tdata,"awT",@progbits
.long 7
.globl item
.type item,@tls_object
item: .long 30,5
.size item,8
""")
    main = assemble("uses", """
.text
.globl main
.type main,@function
main:
    mov item@gottpoff(%rip),%r8
    mov %fs:(%r8),%eax
    add %fs:item@tpoff+4,%eax
    mov prev(%rip),%rcx
    add %fs:(%rcx),%eax
    ret
.p2align 3
prev: .quad item@tpoff-4
.size main,.-main
""")
    args = hosted(main, data)
    link(ref, "offsets", args)
    exercise(Path("offsets"), b"")
    compare(ref, bald, [main, data])
    image = Path("offsets").read_bytes()
    sec = sections(image)
    start = symbols("offsets")["main"][0]
    base = at(image, start)
    _, _, _, length, align = tls_header(image)
    [(slot, offset)] = offsets_in_got(image, length, align).items()
    require(offset == 4 + -length % align, (slot, offset))
    raw = Path(main).read_bytes()
    source = sections(raw)
    seen = set()
    for row, off, kind, _, _ in rela_entries(raw, source, ".rela.text"):
        if kind == 2:
            continue
        seen.add(kind)
        p = base+off
        word, = struct.unpack_from("<q" if kind == 18 else "<i", image, p)
        if kind == 22:
            require(at(image, start+off+4+word) == slot, "wrong TLS slot")
        else:
            require(word == {18: -12, 23: -4}[kind], (kind, word))
        damaged(ref, "offsets", args, ".text", p-sec[".text"][0], "link-reference: ")
        if kind == 22:
            broken = bytearray(raw)
            broken[row+16] ^= 1
            Path("broken.o").write_bytes(broken)
            refuse_object(ref, *hosted("broken.o", data))
    require(seen == {22, 23, 18}, seen)
    wrong = assemble("wrong", ".data\n.globl item\n.type item,@object\nitem: .long 1")
    run(ref, "-o", "bad", *hosted(main, wrong), failure="disagrees about whether item is thread-local")
    run(ref, "-o", "bad", *hosted(main, data, data), failure="multiple definition of `item'")
    require(not Path("bad").exists(), "published rejected executable")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reference", type=Path)
    parser.add_argument("--bald", type=Path)
    parser.add_argument("--clang", default=shutil.which("clang-22") or "clang")
    args = parser.parse_args()
    ref = args.reference.resolve()
    bald = args.bald.resolve() if args.bald else None
    for cc in ["gcc", args.clang]:
        with tempfile.TemporaryDirectory() as tmp, chdir(tmp):
            if bald:
                Path("bin").mkdir()
                Path("bin/ld").symlink_to(bald)
            programs(ref, bald, cc)
            if cc == "gcc":
                fields(ref, bald)
    print("Lean multi-object TLS passed initial-exec, local-exec, callbacks and pthread checks")


if __name__ == "__main__":
    main()
