"""Compare static i386 and ARM files of other linkers with the plan of the Lean linker.

The programs have no C library, so they check the addends in the fields of these machines,
calls between ARM and Thumb code, and the unwind table of ARM. Each file of GNU
ld, LLD, Bald and this linker has to compare equal. Then one bit at a time changes in the headers, code,
data and symbols, and every change that matters has to be rejected.
"""

import argparse
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import shutil
import struct
import subprocess
import tempfile

from link_reference_tools import require, run

# Addends below, inside and far beyond the table.
X86 = {
    "start.S": """
.text
.globl _start
.type _start,@function
_start:
  call compute@PLT
  mov %eax,%ebx
  mov $1,%eax
  int $0x80
.size _start,.-_start
.data
.globl edges
.type edges,@object
edges: .long table-4, table+0x7fffffff, table+0x80000000, table+0xffffffff, compute-.
.size edges,.-edges
.section .note.GNU-stack,"",@progbits
""",
    "work.c": """
extern const unsigned table[2];
extern unsigned delta;
extern unsigned calc(const unsigned *);
unsigned kept[4];
unsigned compute(void) { unsigned n = calc(&table[1]) + delta; kept[1] = delta = n; return n; }
""",
    "values.c": """
const unsigned table[2] = {23, 35};
unsigned delta = 7;
const unsigned *ptr = &table[0];
unsigned calc(const unsigned *p) { return *p; }
unsigned other(const unsigned *p) { return *p + 1; }
""",
}
SET = """
.syntax unified
.text
.globl NAME
.type NAME,%function
#ifdef __thumb__
.thumb
.thumb_func
#else
.arm
#endif
NAME:
"""
ARM = {
    "start.S": SET.replace("NAME", "_start") + """
  bl invoke
  movs r7,#1
  svc #0
.size _start,.-_start
@ The unwinder is not here, but its tables name these functions.
.globl __aeabi_unwind_cpp_pr0, __aeabi_unwind_cpp_pr1
.set __aeabi_unwind_cpp_pr0,_start
.set __aeabi_unwind_cpp_pr1,_start
.section .note.GNU-stack,"",%progbits
""",
    "bridge.S": SET.replace("NAME", "invoke") + """
  push {r4,lr}
  bl compute
  pop {r4,pc}
.size invoke,.-invoke
.data
.globl callback
.type callback,%object
callback: .word compute, invoke
.size callback,.-callback
.section .note.GNU-stack,"",%progbits
""",
    # Both pairs of functions do the same. `outer` only jumps, so it must not save its return address.
    "compute.c": """
volatile unsigned delta = 7;
unsigned kept[4];
const unsigned table[2] = {23, 35};
const unsigned *ptr = &table[1];
__attribute__((noinline)) unsigned inner(unsigned n) { return *ptr + delta + n; }
__attribute__((noinline)) unsigned twin(unsigned n) { return *ptr + delta + n; }
__attribute__((noinline)) unsigned outer(unsigned n) { return inner(n); }
unsigned compute(void) { unsigned n = outer(kept[2]); kept[1] = delta = n; return n; }
""",
}
# With these, a compiler describes the frames of its functions in `.ARM.exidx`.
UNWIND = ["-funwind-tables"]
FLAGS = ["-O2", "-ffreestanding", "-fno-pic", "-fno-stack-protector", "-fno-unwind-tables", "-fno-asynchronous-unwind-tables"]


class Kit:
    def __init__(self, options, arch, compiler, more=()):
        self.arch = arch
        self.more = more
        i386 = arch == "i386"
        self.sources = X86 if i386 else ARM
        triple = "i686-linux-gnu" if i386 else "arm-linux-gnueabihf"
        self.cc = {"gcc": [f"{triple}-gcc", *([] if i386 else ["-march=armv7-a+fp"])],
                   "clang": [options.clang, f"--target={'i386-linux-gnu' if i386 else 'armv7-linux-gnueabi'}"]}[compiler]
        if i386:
            self.cc.append("-fcf-protection=none")
        self.qemu = shutil.which(f"qemu-{arch}") or shutil.which(f"qemu-{arch}-static")
        self.linkers = {"reference": [options.reference], "gnu": [f"{triple}-ld"], "lld": [options.lld], "bald": [options.bald]}
        self.compare = [options.reference.with_name("LinkReferenceCompare")]
        self.args = ["-m", "elf_i386" if i386 else "armelf_linux_eabi", "-static", "-e", "_start"]

    def build(self, where, thumb=(False, False, False), sources=None, only=None):
        out = []
        for (name, text), short in zip((sources or self.sources).items(), thumb):
            path = where/name
            made = path.with_suffix(".o")
            out.append(str(made))
            if only is None or name in only:
                path.write_text(text)
                run(*self.cc, *FLAGS, *self.more, *([] if self.arch == "i386" else ["-mthumb" if short else "-marm"]), "-c", str(path), "-o", str(made))
        return out

    def link(self, who, out, objects, *more, env=None):
        name = "ld.lld" if who == "bald" else None
        cmd = [*map(str, self.linkers[who]), *more, *self.args, "-o", str(out), *objects]
        done = subprocess.run([name or cmd[0], *cmd[1:]], executable=shutil.which(cmd[0]), capture_output=True, text=True,
                              env={**os.environ, **(env or {})})
        require(done.returncode == 0, (who, done.stderr))
        return done.stderr

    def check(self, path, objects, damaged=False):
        """The error of the comparison, or nothing. It may refuse to plan a link of damaged inputs."""
        done = subprocess.run([*self.compare, path, *self.args, "-o", "out", *objects], capture_output=True, text=True)
        require(done.returncode in ((0, 1, 2) if damaged else (0, 1)), done.stderr)
        return done.stderr if done.returncode else None

    def start(self, path):
        return subprocess.run([self.qemu, path]).returncode


class File:
    """Where things are in an ELF32 file."""
    def __init__(self, data):
        self.data = data
        phoff, shoff = struct.unpack_from("<II", data, 28)
        phnum, _, shnum, shstr = struct.unpack_from("<HHHH", data, 44)
        rows = [struct.unpack_from("<10I", data, shoff+40*i) for i in range(shnum)]
        name = lambda table, at: data[rows[table][4]+at:data.index(0, rows[table][4]+at)].decode()
        self.sections = {name(shstr, r[0]): r for r in rows[1:]}
        self.segments = [(phoff+32*i, struct.unpack_from("<8I", data, phoff+32*i)) for i in range(phnum)]
        table = self.sections[".symtab"]
        self.symbols = {}
        for at in range(table[4], table[4]+table[5], 16):
            n, value, size, info, _, _ = struct.unpack_from("<IIIBBH", data, at)
            self.symbols[name(table[6], n)] = (at, value, size, info)

    def place(self, address):
        return next(s[1]+address-s[2] for _, s in self.segments if s[0] == 1 and s[2] <= address < s[2]+s[4])

    def segment(self, kind):
        return next(at for at, s in self.segments if s[0] == kind)


def flips(file):
    """Name and position of each byte that a change of one bit can damage."""
    for at in range(24, 28):
        yield "entry", at
    for at in range(28):
        if at not in range(7, 16) and at not in range(24, 28):
            yield "ELF header", at
    # More headers than there are can be empty ones.
    for at in (42, 43, 45):
        yield "program header size and count", at
    for where, s in file.segments:
        if s[0] == 1 and any(r[2] & 2 and s[1] <= r[4] < s[1]+s[4] for r in file.sections.values()):
            # The offset, address and sizes. Physical addresses and alignment mean nothing here.
            for at in [*range(where, where+12), *range(where+16, where+20)]:
                yield "load segment", at
    for name, s in file.sections.items():
        # The build ID and the like are the linker's own.
        if s[2] & 2 and s[1] not in (7, 8) and name != ".ARM.exidx":
            for at in range(s[4], s[4]+s[5]):
                yield name, at
    for name, (at, _, _, info) in file.symbols.items():
        if name and info % 16 in (1, 2):
            for n in range(12):
                # The name leads to a string, whose end can be shared.
                if n > 3:
                    yield f"symbol {name}", at+n


def padding(file):
    """Bytes of sections that are in no function or object."""
    used = set()
    for name, (_, value, size, info) in file.symbols.items():
        if info % 16 in (1, 2) and size:
            address = value & ~1 if info % 16 == 2 and file.data[18] == 40 else value
            for s in file.sections.values():
                if s[1] != 8 and s[2] & 2 and s[3] <= address < s[3]+s[5]:
                    used.update(range(s[4]+address-s[3], s[4]+address-s[3]+size))
    return {at for s in file.sections.values() if s[2] & 2 and s[1] not in (7, 8) for at in range(s[4], s[4]+s[5])}-used


def rejects(kit, pool, image, objects, where, changes):
    """`changes` has a name and new contents for each damaged file."""
    def one(item):
        i, (name, data) = item
        path = where/f"bad{i}"
        path.write_bytes(data)
        error = kit.check(path, objects)
        path.unlink()
        if error is None:
            return f"accepted {name}"
        # The file is wrong. It is not something that the comparison does not know.
        return f"{name}: {error}" if "unsupported" in error else None
    failed = [r for r in pool.map(one, enumerate(changes)) if r]
    require(not failed, (image.name, len(failed), failed[:12]))


def patched(data, *edits):
    out = bytearray(data)
    for at, new in edits:
        out[at:at+len(new)] = new
    return bytes(out)


def word(data, at):
    return struct.unpack_from("<I", data, at)[0]


def exact(kit, file):
    """Damage that takes more than one bit."""
    data, symbol = file.data, file.symbols
    p32 = lambda n: struct.pack("<I", n % 2**32)
    stack, load = file.segment(0x6474e551), file.segment(1)
    yield "executable stack", patched(data, (stack+24, p32(7)))
    yield "no stack header", patched(data, (stack, p32(0)))
    yield "one program header", patched(data, (44, b"\1"))
    yield "endless segment", patched(data, (load+20, p32(-1)))
    text = next(at for at, s in file.segments if s[0] == 1 and s[6] & 1)
    yield "code without permission to run", patched(data, (text+24, p32(4)))
    yield "writable code", patched(data, (text+24, p32(7)))
    if kit.arch == "i386":
        # Call another function with the same type everywhere, then exchange the names too.
        call = file.place(symbol["compute"][1])
        call = next(at for at in range(call, call+symbol["compute"][2])
                    if data[at] == 0xe8 and word(data, at+1) == (symbol["calc"][1]-symbol["compute"][1]-(at+5-call)) % 2**32)
        delta = symbol["other"][1]-symbol["calc"][1]
        forged = patched(data, (call+1, p32(word(data, call+1)+delta)))
        yield "another callee", forged
        yield "another callee with its name", patched(forged, (symbol["calc"][0]+4, p32(symbol["other"][1])),
                                                      (symbol["other"][0]+4, p32(symbol["calc"][1])))
        return
    # `outer` would lose its return address, or does the same by another function.
    at = file.place(symbol["outer"][1] & ~1)
    if not symbol["outer"][1] & 1:
        yield "call in place of a jump", patched(data, (at+3, bytes([data[at+3] ^ 1])))
        ahead = (symbol["twin"][1]-symbol["outer"][1]-8)//4
        yield "jump to a twin", patched(data, (at, p32(0xea000000 | ahead % 2**24)))
    # A wrong instruction set, consistently.
    invoke = symbol["invoke"]
    start = file.place(symbol["_start"][1] & ~1)
    thumb = symbol["_start"][1] & 1
    top = bytes([data[start+3] ^ 0x10]) if thumb else bytes([0xeb if invoke[1] & 1 else 0xfa])
    yield "wrong instruction set", patched(data, (invoke[0]+4, p32(invoke[1] ^ 1)), (start+3, top),
                                          (file.place(symbol["callback"][1])+4, p32(invoke[1] ^ 1)))
    # The unwind table says that no function here can be unwound.
    index = file.sections[".ARM.exidx"]
    segment = file.segment(0x70000001)
    entries = range(index[4], index[4]+index[5], 8)
    # The last one is for what comes after the code.
    for at in entries[:-1]:
        now = word(data, at+4)
        yield f"unwinding in entry at {at:#x}", patched(data, (at+4, p32(1 if now != 1 else 0x80b0b0b0)))
    if kit.more:
        require(any(word(data, at+4) >= 2**31 for at in entries), "no entry describes a frame")
        # The table ends too early, inside the last function.
        last = entries[-1]
        require(word(data, last+4) == 1, "the table has no end")
        yield "early end of the unwind table", patched(data, (last, p32(word(data, last)-4 & 0x7fffffff)))
    # GNU ld joins equal entries, and a single one that stops the search can be anywhere.
    if index[5] > 8:
        yield "address in the unwind table", patched(data, (index[4], p32(word(data, index[4]) ^ 0x40000000)))
    yield "size of the unwind segment", patched(data, (segment+16, p32(index[5]+8)))


def broken(kit, objects, where):
    """Damaged inputs. A linker cannot read them, or they no longer fit the file."""
    # The object with data that refers to other files.
    n = 0 if kit.arch == "i386" else 1
    data = Path(objects[n]).read_bytes()
    shoff = struct.unpack_from("<I", data, 32)[0]
    count, names = struct.unpack_from("<HH", data, 48)
    rows = [struct.unpack_from("<10I", data, shoff+40*i) for i in range(count)]
    text = lambda r: data[rows[names][4]+r[0]:data.index(0, rows[names][4]+r[0])].decode()
    by_name = {text(r): (i, r) for i, r in enumerate(rows) if i}
    index, rel = by_name[".rel.data"]
    source = by_name[".data"][1]
    p32 = lambda v: struct.pack("<I", v)
    yield n, "relocation type", patched(data, (rel[4]+4, b"\xff"))
    yield n, "relocation symbol", patched(data, (rel[4]+7, b"\xff"))
    yield n, "overlapping relocations", patched(data, (rel[4]+8, p32(word(data, rel[4])+1)))
    yield n, "relocation past the end", patched(data, (rel[4]+rel[5]-8, p32(source[5]-1)))
    yield n, "changed addend", patched(data, (source[4], bytes([data[source[4]] ^ 1])))
    for field, value in (("offset", 16), ("size", 20), ("link", 24), ("info", 28), ("entry size", 36)):
        yield n, f"relocation section {field}", patched(data, (shoff+40*index+value, p32(0xfffffff0)))
    for end in (*range(0, len(data), 61), len(data)-1):
        yield n, f"first {end} bytes", data[:end]


def exercise(kit, root, name, thumb=(False, False, False)):
    where = root/name
    where.mkdir()
    objects = kit.build(where, thumb)
    images = {}
    for who in kit.linkers:
        images[who] = out = where/who
        kit.link(who, out, objects, "--build-id=none")
        require(kit.start(out) == 42, (name, who, "does not run"))
        require((error := kit.check(out, objects)) is None, (name, who, error))
    return where, objects, images


def damage(kit, root, pool, name, thumb=(False, False, False), who="bald"):
    where, objects, images = exercise(kit, root, name, thumb)
    image = images[who]
    data = image.read_bytes()
    file = File(data)
    skip = padding(file)
    changes = [(f"bit {at%8} of byte {at-file.sections[what][4] if what in file.sections else at:#x} in {what}",
                patched(data, (at, bytes([data[at] ^ 1 << at % 8])))) for what, at in flips(file) if at not in skip]
    changes += exact(kit, file)
    changes += [(f"first {end} bytes", data[:end]) for end in (*range(0, len(data), max(97, len(data)//99)), len(data)-1)]
    rejects(kit, pool, image, objects, where, changes)

    def input_(item):
        i, (n, what, new) = item
        path = where/f"input{i}.o"
        path.write_bytes(new)
        error = kit.check(image, [*objects[:n], str(path), *objects[n+1:]], damaged=True)
        return None if error else f"accepted {what}"
    failed = [r for r in pool.map(input_, enumerate(broken(kit, objects, where))) if r]
    require(not failed, (name, failed))
    return len(changes)


def edits(kit, root):
    """Files that Bald has patched in place compare equal to a new plan, and the ones before do not."""
    where = root/f"{kit.arch}-edits"
    where.mkdir()
    code, data = ("work.c", "values.c") if kit.arch == "i386" else ("bridge.S", "compute.c")
    previous = None
    for delta, switch in ((7, False), (11, False), (11, True), (13, True), (13, False)):
        sources = dict(kit.sources)
        sources[data] = sources[data].replace("delta = 7", f"delta = {delta}")
        if switch and kit.arch == "i386":
            sources[code] = sources[code].replace("calc", "other")
        objects = kit.build(where, (False, kit.arch != "i386" and switch, False), sources, {code, data} if previous else None)
        out = where/"out"
        kit.link("bald", out, objects, "--no-fork", "--incremental", "--threads=1", "--build-id=none",
                 env={"BALD_CACHE": str(where/"cache")})
        require(kit.start(out) == 35+delta+(kit.arch == "i386" and switch), (kit.arch, delta, switch))
        require((error := kit.check(out, objects)) is None, (kit.arch, delta, switch, error))
        if previous:
            old = where/"old"
            old.write_bytes(previous)
            error = kit.check(old, objects)
            require(error and "unsupported" not in error, (kit.arch, delta, switch, "stale file", error))
        previous = out.read_bytes()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reference", type=Path, help="LinkReferenceLinker, with LinkReferenceCompare beside it")
    parser.add_argument("--bald", type=Path, required=True)
    parser.add_argument("--clang", default="clang")
    parser.add_argument("--lld", default="ld.lld")
    options = parser.parse_args()
    options.reference, options.bald = options.reference.resolve(), options.bald.resolve()
    with tempfile.TemporaryDirectory(prefix="system-plain-") as d, ThreadPoolExecutor(min(4, os.cpu_count() or 1)) as pool:
        root = Path(d)
        for compiler in ("gcc", "clang"):
            n = damage(Kit(options, "i386", compiler), root, pool, f"i386-{compiler}", who="bald" if compiler == "gcc" else "lld")
            print(f"i386 with {compiler}: rejected {n} damaged files", flush=True)
        arm = Kit(options, "arm", "clang")
        for mask in range(8):
            sets = tuple(mask >> i & 1 == 1 for i in range(3))
            name = "arm-"+"".join("AT"[s] for s in sets)
            # Different linkers for the damage, and both sets for each file.
            if mask in (0, 5, 7):
                n = damage(arm, root, pool, name, sets, {0: "bald", 5: "lld", 7: "gnu"}[mask])
                print(f"{name}: rejected {n} damaged files", flush=True)
            else:
                exercise(arm, root, name, sets)
        n = damage(Kit(options, "arm", "gcc", UNWIND), root, pool, "arm-gcc", (True, False, True))
        print(f"arm with unwind tables: rejected {n} damaged files", flush=True)
        for kit in (Kit(options, "i386", "clang"), arm):
            edits(kit, root)
    print("Files of every linker for i386 and ARM compared equal to the plan")


if __name__ == "__main__":
    main()
