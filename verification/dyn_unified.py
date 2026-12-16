"""Drive IFUNC races, dynamic TLS, nested callbacks and ID reuse in one process."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import ctypes as ct
import os
from pathlib import Path
import struct
import subprocess
import sys
import tempfile
import time

from dyn_concurrent import CLIENT, PROVIDER as IFUNC
from dyn_native import LinkMap, sections
from dyn_tls import PROVIDER as TLS, ACCESS

BRIDGE = """
.text
.globl event
event:
    jmp *slot(%rip)
.data
.balign 8
.globl receive
receive:
slot: .quad 0
"""

HOOKS = """
.text
.globl init
.hidden init
init:
    mov ${initial},%edi
    jmp *event@GOTPCREL(%rip)
.globl fini
.hidden fini
fini:
    mov ${final},%edi
    jmp *event@GOTPCREL(%rip)
"""

TP = """
.text
.globl thread_pointer
thread_pointer:
    mov %fs:0,%rax
    ret
"""


def build(linker, root):
    def link(name, code, *deps):
        obj = root / (name + ".o")
        lib = root / (name + ".so")
        subprocess.run(["as", "--64", "-o", obj], text=True, input=code, check=True)
        hooks = ["-init", "init", "-fini", "fini"] if deps else []
        subprocess.run([linker, "-shared", "-soname", lib.name, "--hash-style=both",
                        "-z", "lazy", "-o", lib, obj, *hooks, *deps], check=True)
        return lib

    bridge = link("bridge", BRIDGE)
    lib = link("owner", IFUNC + TLS.format(first="init", second="zero", marker="bald_race_control",
                                          value=141) + ".zero 8192\n")
    access = ACCESS.split(".globl ie_")[0] + ".globl desc_" + ACCESS.split(".globl desc_")[1]
    link("client", CLIENT + TP + access.format(name="init") + HOOKS.format(initial=11, final=12),
         lib, bridge)
    link("side", HOOKS.format(initial=21, final=22), bridge)


def observe(root):
    glibc = ct.CDLL(None)
    glibc.dlopen.argtypes = [ct.c_char_p, ct.c_int]
    glibc.dlopen.restype = ct.c_void_p
    glibc.dlclose.argtypes = [ct.c_void_p]
    glibc.dlsym.argtypes = [ct.c_void_p, ct.c_char_p]
    glibc.dlsym.restype = ct.c_void_p
    glibc.dlinfo.argtypes = [ct.c_void_p, ct.c_int, ct.c_void_p]
    glibc.dlerror.restype = ct.c_char_p

    def load(name, mode=os.RTLD_LAZY):
        handle = glibc.dlopen(os.fsencode(root / (name+".so")), mode)
        if not handle:
            raise RuntimeError(glibc.dlerror())
        return handle

    def close(handle):
        if glibc.dlclose(handle):
            raise RuntimeError(glibc.dlerror())

    def query(handle, request):
        out = ct.c_size_t()
        if glibc.dlinfo(handle, request, ct.byref(out)):
            raise RuntimeError("failed dlinfo")
        return out.value

    def bias(handle):
        return LinkMap.from_address(query(handle, 2)).bias

    def word(address):
        return ct.c_uint64.from_address(address)

    def func(name):
        return ct.CFUNCTYPE(ct.c_uint64)(glibc.dlsym(client, name.encode()))

    @ct.CFUNCTYPE(None, ct.c_int)
    def callback(value):
        try:
            tape.append(value)
            if value == 21:
                copy = load("client")
                tape.append(1)
                nested.extend(local(2))
                close(copy)
                tape.append(1)
            elif value == 12:
                # The client finalizer runs before glibc retires its TLS dependency.
                address = desc()
                tape.extend([address, word(address).value])
        except Exception:
            os._exit(2)

    bridge = load("bridge")
    word(glibc.dlsym(bridge, b"receive")).value = ct.cast(callback, ct.c_void_p).value
    headers = sections(root / "client.so")
    got = headers[".got"][0]
    site = headers[".got.plt"][0] + 32
    with ThreadPoolExecutor(max_workers=2) as pool:
        for turn in (0, 1, 2):
            tape, nested = [], []
            client = load("client")
            tape.append(1)
            a = bias(client)
            owner = load("owner", os.RTLD_NOLOAD | os.RTLD_LAZY)
            b = bias(owner)
            ident = query(owner, 9)
            counter = (ct.c_uint64 * 9).from_address(glibc.dlsym(client, b"bald_race_control"))
            tp, gd, desc, call = map(func, ["thread_pointer", "gd_init", "desc_init", "bald_race_call"])

            def local(i):
                start = query(owner, 10)
                first = (desc if i % 2 else gd)()
                base = query(owner, 10)
                second = (gd if i % 2 else desc)()
                value = word(first).value
                word(first).value = 1000 + 10*turn + i
                return [tp(), start, base, first, second, value, word(base).value,
                        sum(ct.string_at(base+16, 8200))]

            def worker(i):
                baseline = local(i)
                result = call()
                return [*baseline, result, gd(), desc(), word(desc()).value]

            # Both resolvers are deliberately in flight across the nested load.
            futures = []
            observed = [word(a+site).value, word(a+site-8).value, glibc.dlsym(None, b"__tls_get_addr")]
            for i in (0, 1):
                futures.append(pool.submit(worker, i))
                deadline = time.monotonic()+8
                while counter[0] != i+1:
                    if time.monotonic() > deadline or futures[i].done():
                        os._exit(3)
                    time.sleep(0.001)
                observed.extend([counter[0], word(a+site).value, word(a+site-8).value])
            side = load("side")
            d = bias(side)
            tape.append(1)
            close(side)
            tape.append(1)
            fields = struct.unpack("<4Q", ct.string_at(a+got, 32))
            if fields[0] != ident or fields[1] != 8 or not 4096 < fields[3] < 2**63:
                raise RuntimeError(f"expected dynamic TLS descriptor {fields}")
            argument = struct.unpack("<3Q", ct.string_at(fields[3], 24))
            print(a, b, bias(bridge), d, ident, site, got, *fields, *argument, *observed)
            print(*nested)
            for i in (turn % 2, 1-turn % 2):
                counter[1+i] = 1
                result = futures[i].result(timeout=8)
                print(i, *result, counter[0], word(a+site).value)
                if i == turn % 2:
                    # A third caller can hit the slot before the other resolver publishes.
                    intermediate = (call(), counter[0], word(a+site).value)
            print(call(), counter[0], word(a+site).value, word(desc()).value, *intermediate)
            close(owner)
            close(client)
            tape.append(1)
            for name in ("client", "owner", "side"):
                if glibc.dlopen(os.fsencode(root / (name+".so")), os.RTLD_NOLOAD | os.RTLD_LAZY):
                    raise RuntimeError("mapping still resident")
            print(*tape)
    close(bridge)


def run(linker, root):
    build(linker, root)
    env = dict(os.environ, LD_LIBRARY_PATH=str(root), GLIBC_TUNABLES="glibc.rtld.optional_static_tls=0")
    for name in ("LD_BIND_NOW", "LD_BIND_NOT", "LD_DYNAMIC_WEAK"):
        env.pop(name, None)
    with (root / "trace").open("w") as f:
        subprocess.run([sys.executable, __file__, "--observe", root], stdout=f, env=env,
                       check=True, timeout=30)
    subprocess.run(["lean", "-DwarningAsError=true", "--run", "verification/DynUnifiedReplay.lean",
                    root], check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--linker", type=Path)
    mode.add_argument("--observe", type=Path, help=argparse.SUPPRESS)
    args = parser.parse_args()
    if args.observe:
        observe(args.observe)
    else:
        with tempfile.TemporaryDirectory() as work:
            run(args.linker.resolve(), Path(work))
