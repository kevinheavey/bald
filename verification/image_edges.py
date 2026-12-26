"""Check the four relocated words as well as symbol values in ordinary x86-64 links."""

from pathlib import Path
import struct
import sys
import tempfile

from link_reference_tools import at, require, run, symbols
from system_link_placed import loads, sections

START = ".global _start\n_start: ret\n.quad _end,etext,_edata,__bss_start\n"
DATA = ".data\n.byte 1,2,3\n"
ALIGN = ".bss\n.balign 256\n"
CASES = {
    "gap": DATA + ALIGN + ".space 5\n",
    "empty": DATA + ALIGN,
    "tail": DATA + ALIGN + '.space 5\n.section .tail,"aw",@nobits\n.balign 512\n',
    "missing": DATA,
    "relro": '.section .init_array,"aw",@init_array\n.quad _start\n',
    "pad": '.section .pad,"ax"\n.balign 512\n' + DATA,
    "zeros": ALIGN + ".space 5\n",
    "bare": "",
    "ro": '.section .rodata,"a"\n.byte 1,2\n',
}


def check(path, case, driver, bald):
    syms = symbols(path)
    end, text, data, bss = values = tuple(syms[n][0] for n in ("_end", "etext", "_edata", "__bss_start"))
    raw = path.read_bytes()
    context = (case, driver, bald, values)
    require(struct.unpack_from("<4Q", raw, at(raw, syms["_start"][0])+1) == values, context)
    sec = sections(path)
    live = [(addr+size) for name, (addr, size) in sec.items()
            if name in {".text", ".data", ".bss", ".rodata", ".init_array"} and size]
    segments = loads(path)
    memory = max(addr+size for addr, _, _, size, _ in segments if size)
    code = max(addr+size for addr, _, _, size, flags in segments if size and "E" in flags)
    last = max(live)
    gnu = driver == "ld.bfd"
    require(text == (code if not gnu and not bald else sum(sec[".text"])), context)
    require(sum(sec[".text"]) <= text <= code, context)
    if case in ("gap", "empty", "pad", "tail"):
        require(data == sum(sec[".data"]) and data <= bss, context)
    if case in ("gap", "zeros", "tail"):
        require(bss == sec[".bss"][0] and data <= bss, context)
    if case == "gap":
        require(data < bss and bss % 256 == 0, context)
    if case == "empty":
        require(bss % 256 == 0 and bss > data, context)
    if case == "pad" and bald:
        require(text < code, context)
    if case == "tail" and bald:
        require(end < memory, context)
    if case == "missing":
        require(".bss" not in sec and data == last and bss == (last if gnu else 0), context)
    if case == "relro":
        require(data == (sum(sec[".init_array"]) if bald and not gnu else bss), context)
    if gnu:
        if case in ("bare", "zeros", "ro", "pad"):
            require(data == bss and data >= sum(sec[".text"]), context)
        require(end == (max(last, bss)+7)//8*8, context)
    elif bald:
        require(end == (last if case in ("gap", "zeros", "tail", "missing") else bss), context)
        if case != "missing":
            require(bss == sec[".bss"][0], context)
        if case in ("bare", "ro", "zeros"):
            require(data == sum(sec[".data"]), context)
    elif case == "missing":
        require(end == memory == last, context)
    else:
        require(end == max(memory, sum(sec[".bss"])), context)
        require((data, bss) == (sum(sec[".data"]), sec[".bss"][0]), context)
    # LLD may keep an empty writable description after RELRO, past
    # every nonempty LOAD. Its symbol must still equal that cursor.
    if case == "relro" and not bald and not gnu:
        require(last <= end == bss == data == sec[".bss"][0], context)
    else:
        spare = 4096 if case in ("bare", "ro") else 0
        require(last <= end and max(end, data, bss) <= (memory+4095)//4096*4096 + spare, context)


def main(bald):
    with tempfile.TemporaryDirectory() as work:
        root = Path(work)
        for case, extra in CASES.items():
            obj = root/(case+".o")
            run("as", "--64", "-o", obj, source=START+extra)
            if case == "missing":
                run("objcopy", "-R", ".bss", obj)
            for driver in ("ld.bfd", "ld.lld"):
                for command in ([driver], [bald, "--flavor", driver]):
                    path = root/"out"
                    run(*command, "-o", path, obj)
                    check(path, case, driver, len(command) > 1)
    print(f"Image edges: {len(CASES)} cases with GNU ld, LLD and both Bald modes")


if __name__ == "__main__":
    main(sys.argv[1])
