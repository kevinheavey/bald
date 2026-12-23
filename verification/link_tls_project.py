"""Replay edited TLS templates and calls using each tree's own providers."""
from pathlib import Path
import struct
import sys

from link_dynamic_capture import Options
from link_dynamic_tls_compare import PROBE, SOURCE, evidence
from link_reference_tools import at, require, run


def template(value, align=64, *, initialized_only=False):
    start = f"""
.section .tdata,"awT",@progbits
.balign 8
.globl x
.type x,@tls_object
x: .quad {value}
.size x,.-x
"""
    if initialized_only:
        return start
    return start + f"""
.section .tbss,"awT",@nobits
.balign {align}
.globl y
.type y,@tls_object
y: .skip 8
.size y,.-y
"""


def caller(name, add):
    options = {"gd": "-fplt", "ie": "-ftls-model=initial-exec", "desc": "-mtls-dialect=gnu2"}
    code = SOURCE.replace("MODEL", name).replace("x + y;", f"x + y + {add};")
    return run("gcc", "-O2", "-ffunction-sections", "-fdata-sections", "-fPIC", options[name],
               "-S", "-x", "c", "-o", "-", "-", source=code)


def consume(p, value, *, models=("gd", "ie", "desc"), libs=(1,), add=0, routes=()):
    def check(image):
        run("env", f"LD_LIBRARY_PATH={image.parent}", f"LD_PRELOAD={image}", sys.executable,
            "-c", PROBE, image, str(value+add), *models)

    sources = [caller(name, add) for name in models]
    loader = Path("/lib64/ld-linux-x86-64.so.2") if "gd" in models else None
    return p.step(2, "consumer", sources[0], more=sources[1:], libs=libs, routes=routes,
                  options=Options(now=True, relro=True), load=check, loader=loader)


def resolver(p, tool, replay, initial):
    # Both copies agree. Check that the loader supplies the versioned
    # resolver with a nonempty body, independently of capture equality.
    files = [initial / "inputs/ld-linux-x86-64.so.2", initial / "obs-unit-4"]
    original = files[0].read_bytes()
    require(files[1].read_bytes() == original, "different loader snapshots")
    syms, _ = evidence(original)
    altered = bytearray(original)
    size = syms[b"__tls_get_addr"][1]+16
    require(any(original[size:size+8]), "empty glibc resolver")
    struct.pack_into("<Q", altered, size, 0)
    try:
        for path in files:
            path.write_bytes(altered)
        replay(tool, p.records[:int(initial.name)+1], "missing versioned glibc resolver")
    finally:
        for path in files:
            path.write_bytes(original)


def controls(p, replay, tool, first, initial, patch, updated, failure):
    def tamper(snap, part, change, reason):
        path = snap / part
        old = path.read_bytes()
        changed = change(old)
        require(changed != old, "ineffective TLS control")
        try:
            path.write_bytes(changed)
            replay(tool, p.records[:int(snap.name)+1], reason)
        finally:
            path.write_bytes(old)

    def body(image):
        syms, _ = evidence(image)
        addr, size = struct.unpack_from("<QQ", image, syms[b"gd_x"][1]+8)
        data = bytearray(image)
        data[at(image, addr)+size-1] ^= 1
        return data

    def stale(plan):
        require(plan.endswith(struct.pack("<Q", 43)), "expected the initializer in the patch")
        return plan[:-8] + struct.pack("<Q", 37)

    resolver(p, tool, replay, initial)
    tamper(initial, "warm", body, "main.o:(.text.gd_x): changed caller instructions")
    tamper(initial, "obs-unit-4", lambda b: b[:-1], "different glibc inputs")
    tamper(patch, "obs-patch-plan", stale, "main.o:(.tdata): changed contents")
    tamper(patch, "warm", lambda _: (first / "warm").read_bytes(), "different native publication")
    tamper(updated, "inputs/lib1.so", lambda _: (first / "warm").read_bytes(), "stale input DSO or runtime snapshot")
    tamper(failure, "before", lambda b: b[:-1], "inconsistent dynamic refusal or rollback")


def history(p, tool, replay, repaired):
    first = p.step(1, "provider", template(37))
    initial = consume(p, 37)
    p.step(1, "provider", template(37), routes=("null",))
    consume(p, 37, routes=("null",))
    patch = p.step(1, "provider", template(43), routes=("patch",))
    updated = consume(p, 43)
    fail = p.step(1, "provider", template(51), more=(template(77),), reject="duplicate symbol")
    consume(p, 43, routes=("null",))
    p.step(1, "provider", template(43))
    for add in (3, 5, 5, 0):
        consume(p, 43, add=add)
    # Change the winning module for x while keeping y in the first
    # module. Move y inside its block without changing either caller.
    p.step(3, "provider", template(73, initialized_only=True))
    consume(p, 43, libs=(1, 3))
    consume(p, 73, libs=(3, 1))
    p.step(1, "provider", template(47, 128))
    consume(p, 73, libs=(3, 1))
    consume(p, 47, libs=(1, 3))
    for models in (("ie", "desc"), ("desc",), ("gd",), ("gd", "desc", "ie")):
        consume(p, 47, models=models)
    controls(p, replay, tool, first, initial, patch, updated, fail)
    replay(tool, p.records)
    repaired(p)
    print(f"Checked {len(p.records)} TLS edits, three live threads and seven negative controls, "
          f"routes {dict(p.routes)}.")
