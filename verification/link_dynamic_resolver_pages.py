"""Compare resolver and delayed-slot writes with glibc's actual RELRO page boundaries."""

import ctypes as ct
import os
from pathlib import Path
import struct

from dyn_ifunc import bias
from dyn_lazy import writable
from link_dynamic_objects import link
from link_dynamic_resolvers import PROVIDER, slots, trace
from link_reference_tools import assemble, require, run


def relro(data):
    phoff, = struct.unpack_from("<Q", data, 32)
    count, = struct.unpack_from("<H", data, 56)
    row, = [p for p in range(phoff, phoff+56*count, 56) if struct.unpack_from("<I", data, p)[0] == 0x6474e552]
    return row, struct.unpack_from("<QQQQQ", data, row+8)


def protected_counter(ref):
    lib = Path("sealed.so")
    source = PROVIDER.replace(".data\n", '.section .data.rel.ro,"aw",@progbits\n', 1)
    run("ld.bfd", "-z", "relro", "-o", lib, "-shared", "-soname", lib, assemble("sealed", source))
    # Start PT_GNU_RELRO eight bytes later. The counter just before
    # that start still lies on the first page protected by glibc.
    raw = bytearray(lib.read_bytes())
    p, (off, addr, phys, n, m) = relro(raw)
    require((addr+8)//4096 == addr//4096 and min(n, m) > 8, "expected an interior RELRO boundary")
    struct.pack_into("<QQQQQ", raw, p+8, off+8, addr+8, phys+8, n-8, m-8)
    lib.write_bytes(raw)
    obj = ct.CDLL(str(lib.absolute()))
    cell = ct.addressof(ct.c_uint64.in_dll(obj, "counter"))
    require(cell == bias(obj)+addr and not writable(cell), "glibc left the counter writable")

    # Only the interpreter attempts this store. Never call the native resolver.
    caller = assemble("sealed-call", ".text\n.globl run\nrun: jmp alpha@PLT")
    for mode in ["lazy", "now"]:
        path = Path("sealed-"+mode+".so")
        args = ["-z", mode, "-shared", "-soname", path, caller, lib]
        link(ref, path, args)
        for cache in [True, False]:
            trace(ref, args, lib, cache=cache, failure="incomplete "+("eager" if mode == "now" else mode))


def protected_jump(ref):
    provider, lib, path = map(Path, ["page-target.so", "page-stub.so", "page-caller.so"])
    caller = assemble("stub", """
.text
.globl get
.type get,@function
get: jmp alpha@PLT
.size get,.-get
.data
.zero 8192
""")
    outer = assemble("page-start", ".text\n.globl run\nrun: jmp get@PLT")
    run("ld.bfd", "-shared", "-soname", provider, "-o", provider, assemble("page-target", PROVIDER))
    run("ld.bfd", "-shared", "-z", "lazy", "-z", "relro", "-soname", lib, "-o", lib,
        "-rpath", "$ORIGIN", caller, provider)
    site = slots(lib)[7, "alpha"]
    original = lib.read_bytes()
    p, (_, addr, _, _, n) = relro(original)
    end = (site//4096+1)*4096
    require(addr+n <= site and site+8 < end, "expected a lazy slot on the next page")
    args = ["-shared", "-soname", path, "-rpath-link", ".", outer, lib]
    link(ref, path, args)
    baseline = trace(ref, args, lib, provider)
    require(len(baseline) == 1 and baseline[0][:2] == ("lazy", (1 << 32)+site), baseline)

    # Extend the range past the slot, then to the end of its page.
    # Observe both mappings without making a native call through the slot.
    for stop in (site+8, end):
        raw = bytearray(original)
        struct.pack_into("<QQ", raw, p+32, stop-addr, stop-addr)
        lib.write_bytes(raw)
        sample = Path(f"page-{stop}.so")
        sample.write_bytes(raw)
        obj = ct.CDLL(str(sample.absolute()), mode=os.RTLD_LAZY)
        require(writable(bias(obj)+site) == (stop < end), (stop, site))
        if stop < end:
            require(trace(ref, args, lib, provider) == baseline, "incomplete final page was sealed")
        else:
            trace(ref, args, lib, provider, failure="protected lazy slot")
