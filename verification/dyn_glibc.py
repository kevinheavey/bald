"""Compare glibc _dl_fixup instruction replay with real Bald lazy PLT calls."""

import argparse
import ctypes as ct
import hashlib
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import threading

from dyn_ifunc import INDIRECT, ORDINARY, VERSIONS
from dyn_native import LinkMap, sections


PIN = "c8438e4fde1934e61c88311633f00949ff645d5c04cdb8671fa3d78164d2f307"
SYSTEM = Path("/lib64/ld-linux-x86-64.so.2")
CLIENT = """
.text
.globl oldf,modernf
oldf: jmp prev@PLT
modernf: jmp dyn_choose@PLT
.symver prev,dyn_choose@OLD
"""
# Read the thread's own multiple_threads and gscope_flag in a single word.
TCB = """
.globl thread_flags
thread_flags: mov %fs:0x18,%rax
ret
"""


def build(linker, root, indirect, private):
    (root / "v.map").write_text(VERSIONS)
    for name, text, args in [
            ("provider", INDIRECT if indirect else ORDINARY, ["--version-script", "v.map"]),
            ("client", CLIENT + (TCB if private else ""), ["provider.so"])]:
        subprocess.run(["as", "--64", "-o", name + ".o"], input=text, cwd=root,
                       text=True, check=True)
        subprocess.run([linker, "-shared", "-soname", name + ".so", "--hash-style=both",
                        "-z", "lazy", "-o", name + ".so", name + ".o", *args],
                       cwd=root, check=True)


def observe(root, private, multi):
    if private and hashlib.sha256(SYSTEM.read_bytes()).hexdigest() != PIN:
        raise RuntimeError("private offsets require the exact pinned loader")
    lib = ct.CDLL(None)
    lib.dlopen.argtypes = [ct.c_char_p, ct.c_int]
    lib.dlopen.restype = ct.c_void_p
    lib.dlsym.argtypes = [ct.c_void_p, ct.c_char_p]
    lib.dlsym.restype = ct.c_void_p
    lib.dlinfo.argtypes = [ct.c_void_p, ct.c_int, ct.POINTER(ct.POINTER(LinkMap))]
    path = root / "client.so"
    client = lib.dlopen(os.fsencode(path), os.RTLD_LAZY)
    link = ct.POINTER(LinkMap)()
    if not client or lib.dlinfo(client, 2, ct.byref(link)):
        raise RuntimeError("missing client map")
    r, d = link.contents, link.contents.next.contents
    if Path(d.name.decode()).name != "provider.so":
        raise RuntimeError("wrong provider")
    slot = r.bias + sections(path)[".got.plt"][0] + 24
    slots = (ct.c_uint64 * 2).from_address(slot)

    def function(name, result):
        addr = lib.dlsym(client, name)
        if not addr:
            raise RuntimeError(f"missing function {name}")
        return ct.CFUNCTYPE(result)(addr)

    fns = [function(n, ct.c_int) for n in (b"oldf", b"modernf")]
    flags = (function(b"thread_flags", ct.c_uint64)
             if private else lambda: multi)
    print(r.bias, d.bias, ct.addressof(r), ct.addressof(d), slot, *slots)
    if private:
        # Only the matching Debian binary has these private field offsets.
        # Restrict reads to the two objects linked by this fixture.
        def field(off):
            return ct.c_uint64.from_address(ct.addressof(r) + off).value

        print(field(0x68), field(0x70), field(0xf8), field(0x208), field(0x320),
              field(0x378), field(0x3c8), ct.c_ubyte.from_address(ct.addressof(r)+0x356).value)
        for off in (0x68, 0x70, 0xf8, 0x208):
            print(ct.c_uint64.from_address(field(off)+8).value)
        for index in (2, 3):
            print(ct.c_uint32.from_address(field(0x320)+24*index+8).value)
        base = ct.addressof(d)
        print(*(ct.c_uint32.from_address(base+off).value for off in (0x32c, 0x330, 0x334)),
              *(ct.c_uint64.from_address(base+off).value for off in (0x338, 0x340, 0x348)))
    for i in (1, 0, 1, 0):
        before = flags()
        result = fns[i]()
        print(i, before, result, *slots, flags())


def run(args, tmp):
    pinned = hashlib.sha256(SYSTEM.read_bytes()).hexdigest() == PIN
    if args.loader and not pinned:
        raise RuntimeError("live loader has different layout. Run without --loader for ABI-only inputs")
    if args.loader and not args.loader.samefile(SYSTEM):
        raise RuntimeError("--loader must name the system runtime loader")
    private = pinned
    for indirect in (0, 1):
        root = tmp / str(indirect)
        root.mkdir()
        build(args.linker.resolve(), root, indirect, private)
        for multi in (0, 1):
            for cache in (0, 1):
                env = dict(os.environ, LD_LIBRARY_PATH=str(root))
                for key in ("LD_PRELOAD", "LD_AUDIT", "LD_BIND_NOW", "LD_BIND_NOT", "LD_DYNAMIC_WEAK"):
                    env.pop(key, None)
                if not cache:
                    env["LD_BIND_NOT"] = "1"
                trace = subprocess.check_output(
                    [sys.executable, __file__, "--observe", root, str(int(private)), str(multi)],
                    env=env, text=True, timeout=15)
                (root / f"{multi}-{cache}").write_text(trace)
    subprocess.run(["lean", "-DwarningAsError=true", "--run", "verification/DynGlibcReplay.lean",
                    tmp, SYSTEM if private else "listing"], check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--linker", type=Path)
    mode.add_argument("--observe", nargs=3, help=argparse.SUPPRESS)
    parser.add_argument("--loader", type=Path)
    args = parser.parse_args()
    if args.observe:
        directory, private, multi = args.observe
        params = (Path(directory), int(private), int(multi))
        if int(multi):
            t = threading.Thread(target=observe, args=params)
            t.start()
            t.join()
        else:
            observe(*params)
    else:
        with tempfile.TemporaryDirectory() as tmp:
            run(args, Path(tmp))
