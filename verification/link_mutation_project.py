"""Mutate shared bytes and partial aliases below an unchanged PIE."""
from pathlib import Path
import struct
import sys

from link_dynamic import sections
from link_dynamic_capture import Options
from link_dynamic_chain import START
from link_dynamic_writes import DATA, LEAF, WRAPPER
from link_reference_tools import require, run, symbol_name


# Each check starts a new loader. Verify the whole return value and both
# names after the call, independently of the PIE's eight-bit exit code.
INSPECT = """
from ctypes import CDLL, addressof, c_uint64
from sys import argv
lib = CDLL(argv[1])
cells = (c_uint64 * 2).in_dll(lib, "cells")
tail = c_uint64.in_dll(lib, "tail")
lib.wrapper.restype = c_uint64
off = addressof(tail) - addressof(cells)
before = tuple(cells)
value = lib.wrapper()
print(off, *before, value, *cells, tail.value)
"""


def inspect(before, after, index):
    def check(app):
        result = run(sys.executable, "-c", INSPECT, app.parent / "lib3.so")
        expected = (8*index, *before, after[index], *after, after[index])
        require(tuple(map(int, result.split())) == expected, (app, result, expected))
    return check


def assign(value):
    return LEAF.replace("BODY", f"movq $99,8(%rdi); movq ${value},8(%rdi); mov $42,%eax")


def controls(p, tool, replay, data, leaf, wrapper, app):
    # Limit both source roles to binding checks. Only the downstream
    # execution should reject these changed providers.
    prefix = p.records[:4]
    prefix[0] = prefix[0].replace("scalars ", "scope ")
    prefix[1] = prefix[1].replace("provider ", "scope ")

    def change(paths, altered, reason):
        original = paths[0].read_bytes()
        require(all(x.read_bytes() == original for x in paths), "different native snapshots")
        require(altered != original, "ineffective store mutation")
        try:
            for path in paths:
                path.write_bytes(altered)
            replay(tool, prefix, f"{app}: {reason}")
        finally:
            for path in paths:
                path.write_bytes(original)

    code = [leaf / "warm", wrapper / "inputs/lib2.so", wrapper / "obs-unit-1", app / "inputs/lib2.so"]
    body = code[0].read_bytes()
    # Change an overwritten byte, a high byte invisible to the caller's
    # exit status and a destination outside the object, respectively.
    for old, new, reason in [(99, 100, "different scalar read"),
                             (42, 298, "different scalar read"),
                             (99, None, "write outside writable object")]:
        original = struct.pack("<4Bi", 0x48, 0xc7, 0x47, 8, old)
        update = struct.pack("<4Bi", 0x48, 0xc7, 0x47, 16 if new is None else 8,
                             old if new is None else new)
        require(body.count(original) == 1, "ambiguous store instruction")
        change(code, body.replace(original, update), reason)

    # Move tail over the first word. That word already contains 42,
    # so every read, return and final data byte would still agree.
    files = [data / "warm", wrapper / "inputs/lib1.so", wrapper / "obs-unit-2", app / "inputs/lib1.so"]
    raw = bytearray(files[0].read_bytes())
    sec = sections(raw)
    base, size = sec[".dynsym"]
    [offset] = [base+24*i+8 for i in range(size//24) if symbol_name(raw, sec, i, True) == b"tail"]
    old = struct.unpack_from("<Q", raw, offset)[0]
    struct.pack_into("<Q", raw, offset, old-8)
    change(files, raw, "different scalar read")

    # A real unaliased write and a call with no write both satisfy
    # the scalar read role. Neither satisfies the stronger role.
    for length in (len(p.records)-2, len(p.records)):
        records = p.records[:length]
        records[-1] = records[-1].replace("read-", "write-")
        replay(tool, records, "expected an executed write through overlapping object names")


def history(p, tool, replay, repaired):
    options = Options(path="$ORIGIN")
    args = dict(libs=(3,), runtime=(2, 1), options=options)
    original = None

    def caller(before, after, index=1, role="write"):
        nonlocal original
        status = after[index] % 256
        snap = p.step(0, f"{role}-{status}", START, **args, expect=status,
                      load=inspect(before, after, index), routes=("null" if original else "full",))
        if original is None:
            original = snap
        for name in ("warm", "fresh"):
            require((snap / name).read_bytes() == (original / name).read_bytes(),
                    "transitive write changed executable bytes")
        return snap

    data = p.step(1, "scalars", DATA)
    leaf = p.step(2, "provider", assign(42))
    wrapper = p.step(3, "scope", WRAPPER, libs=(2, 1), options=options)
    app = caller((42, 40), (42, 42))
    # An edit to the next byte changes the stored value, not the status.
    for n in (298, 42):
        p.step(2, "provider", assign(n), routes=("patch",))
        caller((42, 40), (42, n))
    split = ("lea 8(%rdi),%rcx; movq $0,(%rcx); movw $258,(%rcx); "
             "movb $42,(%rcx); movzwl (%rcx),%eax")
    p.step(2, "provider", LEAF.replace("BODY", split), routes=("patch",))
    caller((42, 40), (42, 298))
    add = LEAF.replace("BODY", "addq $2,8(%rdi); mov 8(%rdi),%rax")
    p.step(2, "provider", add, routes=("full",))
    caller((42, 40), (42, 42))
    for n in (40 + (1 << 56), 65, 40):
        p.step(1, "scalars", DATA.replace(".quad 40", f".quad {n}"), routes=("patch",))
        caller((42, n), (42, n+2))
    # A conflicting data definition must leave the preceding alias live.
    p.step(1, "scalars", DATA, more=(DATA,), reject="duplicate symbol")
    caller((42, 40), (42, 42))
    # Retarget both the alias and the write to the first word.
    other = DATA.replace("cells: .quad 42\ntail:", "tail:\ncells: .quad 42\n")
    p.step(1, "scalars", other)
    p.step(2, "provider", add.replace("8(%rdi)", "(%rdi)"))
    caller((42, 40), (44, 40), 0)
    p.step(2, "provider", add)
    caller((42, 40), (42, 42), 0, "read")
    p.step(2, "provider", LEAF.replace("BODY", "mov $42,%eax"))
    caller((42, 40), (42, 40), 0, "read")
    controls(p, tool, replay, data, leaf, wrapper, app)
    replay(tool, p.records)
    repaired(p)
    print(f"Checked {len(p.records)} mutable project edits, routes {dict(p.routes)}.")
