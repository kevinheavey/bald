"""Check glibc TLS allocation, original release pointers and initialized blocks."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import ctypes as ct
import _ctypes
import hashlib
import os
from pathlib import Path
import subprocess
import sys
import tempfile
from threading import Barrier

from dyn_tls import ACCESS, PROVIDER

ALIGNMENTS = (8, 16, 32, 64, 256, 4096, 65536)
THREADS = 4
PIN = "09fe86e6b2bdfb7d203d78026e640379856c4ba00e2148cc454f792ea9735649"


def build(work, linker):
    for align in ALIGNMENTS:
        body = PROVIDER.format(first="init", second="zero", marker=align, value=77)
        body = body.replace(".balign 16", f".balign {align}", 1)
        body = body.replace(".balign 16\n.globl baldtls_zero", ".balign 8\n.globl baldtls_zero")
        body += ".zero 8192\n.text\n.globl self_tp\nself_tp: mov %fs:0,%rax\nret\n"
        body += ACCESS.split(".globl ie_")[0].format(name="init")
        name = f"block{align}.so"
        subprocess.run(["as", "-o", "block.o"], input=body, text=True, cwd=work, check=True)
        subprocess.run([linker, "-shared", "-z", "now", "--hash-style=both",
                        "-soname", name, "-o", name, "block.o"], cwd=work, check=True)


def observe(work):
    # glibc x86-64 uses two pointer words per DTV entry, including
    # the malloc pointer that may differ from the rounded user address.
    info = ct.CDLL(None).dlinfo
    info.argtypes = [ct.c_void_p, ct.c_int, ct.POINTER(ct.c_size_t)]
    barrier = Barrier(THREADS, timeout=20)

    def query(lib, key):
        out = ct.c_size_t()
        if info(lib._handle, key, ct.byref(out)):
            raise RuntimeError("dlinfo failed")
        return out.value

    with ThreadPoolExecutor(max_workers=THREADS) as pool:
        list(pool.map(lambda _: barrier.wait(), range(THREADS)))
        for epoch, align in enumerate(ALIGNMENTS, 1):
            lib = ct.CDLL(str(work / f"block{align}.so"))
            ident = query(lib, 9)
            for f in (lib.gd_init, lib.self_tp):
                f.restype = ct.c_size_t
                f.argtypes = []

            def worker(t):
                tp = lib.self_tp()
                first = lib.gd_init()
                base = query(lib, 10)
                dtv = ct.c_size_t.from_address(tp + 8).value
                value, raw = (ct.c_size_t * 2).from_address(dtv + 16 * ident)
                if first != base + 8 or value != base or not raw:
                    raise RuntimeError("bad dynamic TLS pointer")
                if ct.string_at(value, 8216) != (align.to_bytes(8, "little")
                                                 + (77).to_bytes(8, "little") + bytes(8200)):
                    raise RuntimeError("allocation image mismatch")
                barrier.wait()
                tag = epoch * 100 + t
                ct.c_uint64.from_address(first).value = tag
                barrier.wait()
                if lib.gd_init() != first or ct.c_uint64.from_address(first).value != tag:
                    raise RuntimeError("TLS storage not isolated")
                return tp, ident, epoch, align, 8216, raw, value

            for row in pool.map(worker, range(THREADS)):
                print(*row)
            _ctypes.dlclose(lib._handle)


def reference(work, source):
    from dyn_alloc_source import verify
    src = source.read_bytes()
    if hashlib.sha256(src).hexdigest() != PIN:
        raise ValueError("expected glibc-2.41 elf/dl-tls.c")
    code = src.decode()
    i = code.index("allocate_dtv_entry (size_t alignment")
    snippet = code[code.rindex("static struct dtv_pointer", 0, i):code.index("\n}", i)+2]
    verify(work, snippet)
    pre = """
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <sys/param.h>
struct dtv_pointer { void *val; void *to_free; };
static size_t observed, raw;
#define malloc(n) (observed = (n), (void *) raw)
#define _dl_tls_allocate_begin()
#define _dl_tls_allocate_end()
"""
    test = r"""
int main(void) {
  size_t aligns[] = {1, 2, 3, 4, 8, 12, 16, 32, 64, 256, 4096, 65536};
  size_t sizes[] = {1, 15, 16, 8216, SIZE_MAX-15, SIZE_MAX};
  for (size_t i=0; i<12; i++) for (int j=0; j<6; j++) for (int k=0; k<4; k++) {
    size_t a=aligns[i], n=sizes[j];
    raw=k?0x100000+k*16:0;
    observed=0;
    struct dtv_pointer out=allocate_dtv_entry(a,n);
    printf("%zu %zu %zu %zu %zu %zu\n",a,n,raw,observed,(size_t)out.val,(size_t)out.to_free);
  }
}
"""
    prog = work / "alloc"
    subprocess.run(["cc", "-x", "c", "-", "-o", prog], input=pre+snippet+test, text=True, check=True)
    return subprocess.check_output([prog])


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--source", type=Path)
    mode = ap.add_mutually_exclusive_group(required=True)
    mode.add_argument("--linker", type=Path)
    mode.add_argument("--observe", type=Path, help=argparse.SUPPRESS)
    args = ap.parse_args()
    if args.observe:
        observe(args.observe)
        return
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        build(work, args.linker.resolve())
        out = subprocess.check_output([sys.executable, __file__, "--observe", tmp],
                                      env={**os.environ, "GLIBC_TUNABLES": "glibc.rtld.optional_static_tls=0"})
        flags = []
        if args.source:
            out += reference(work, args.source)
            flags = ["source"]
        subprocess.run(["lean", "-DwarningAsError=true", "--run",
                        "verification/DynAllocReplay.lean", *flags], check=True, input=out)


if __name__ == "__main__":
    main()
