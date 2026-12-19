#!/usr/bin/env python3
"""Check XZ 5.4.1's version map, library and clients of default and compatibility symbols."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import io
import os
from pathlib import Path
import subprocess
import tarfile

from script_support import load_script
from static_elf_verification import require

shared = load_script("verify-validator-shared-zlib.py")
# deb.debian.org/debian/pool/main/x/xz-utils/xz-utils_5.4.1.orig.tar.xz
SHA256 = "5d9827aa1875b21c288f78864bb26d2650b436ea8d2cad364e4921eb6266a5a5"
SONAME = "liblzma.so.5"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("linker", "snapshot", "validator", "xz", "destination"):
        parser.add_argument(f"--{name}", type=Path, required=True)
    parser.add_argument("--generic", action="store_true", help="omit the Linux compatibility aliases")
    args = parser.parse_args()
    version_map = "liblzma_generic.map" if args.generic else "liblzma_linux.map"
    data = args.xz.read_bytes()
    require(hashlib.sha256(data).hexdigest() == SHA256, "wrong XZ source archive")
    root = args.destination.resolve()
    root.mkdir()
    with tarfile.open(fileobj=io.BytesIO(data)) as archive:
        archive.extractall(root, filter="data")
    src = root / "xz-5.4.1"
    work = src / "src/liblzma"
    env = dict(shared.checks.environment(), CC="gcc", CFLAGS="-O2 -fno-merge-constants -fno-tree-slp-vectorize")
    versions = "--disable-symbol-versions" if args.generic else "--enable-symbol-versions"
    jobs = str(min(4, os.cpu_count() or 2))
    for cmd in (["./configure", "--disable-doc", "--disable-nls", "--disable-static",
                 "--disable-clmul-crc", versions], ["make", f"-j{jobs}", "-C", "src/liblzma"]):
        subprocess.run(cmd, cwd=src, env=env, stdout=subprocess.DEVNULL, check=True, timeout=120)
    (root / "ld.bfd").symlink_to(args.linker.resolve(strict=True))
    shim = root / "shim"
    shim.mkdir()
    wrapper = shim / "ld.bfd"
    wrapper.write_text('#!/bin/sh\nexec "$SNAPSHOT" run "$DEST" "$DRIVER" "$@" >"$DEST.pin"\n')
    wrapper.chmod(0o700)
    snapshot = str(args.snapshot.resolve())

    def link_only(stage, target, *flags):
        dest = root / stage
        cmd = ["gcc", f"-B{shim}/", "-fuse-ld=bfd", "-fno-use-linker-plugin", "-O2",
               "-Wl,--no-incremental,--no-fork,--build-id=0x1234abcd", *flags, "-o", target]
        subprocess.run(cmd, cwd=work, check=True, timeout=90,
                       env=dict(env, DRIVER=str(root / "ld.bfd"), SNAPSHOT=snapshot, DEST=str(dest)))
        return dest

    capture = link_only("library", SONAME, "-fPIC", "-shared", f"-Wl,--version-script={version_map},-soname,{SONAME}",
                        *sorted(Path(".libs") / obj.name for obj in (work / ".libs").glob("*.o")), "-pthread")
    (work / "client.c").write_text("""
#include <lzma.h>
int main(void) {
    lzma_filter filters[] = {{LZMA_VLI_UNKNOWN, 0}};
    lzma_filters_free(filters, 0);
    return lzma_version_number() != LZMA_VERSION || lzma_cputhreads() == 0;
}
""")
    runtime = {"LD_LIBRARY_PATH": str(work), "LD_BIND_NOW": "1"}

    def build_and_check_client(stage, target, source):
        dest = link_only(stage, target, "-Iapi", "-fPIE", "-pie", source, f"./{SONAME}")
        with ThreadPoolExecutor(max_workers=2) as subpool:
            f_val = subpool.submit(shared.checks.validate, args.validator, dest, [])
            f_run = subpool.submit(subprocess.run, [work / target], cwd=work, check=True, timeout=10, env=runtime)
            f_run.result()
            return f_val.result()

    if not args.generic:
        (work / "compat.c").write_text("""
#include <lzma.h>
extern uint32_t threads(void);
extern uint64_t usage(const lzma_mt *);
__asm__(".symver threads,lzma_cputhreads@XZ_5.2.2");
__asm__(".symver usage,lzma_stream_encoder_mt_memusage@XZ_5.1.2alpha");
int main(void) {
    lzma_mt options = {.threads = 1, .preset = 1};
    return threads() == 0 || usage(&options) == UINT64_MAX;
}
""")

    with ThreadPoolExecutor(max_workers=4) as pool:
        f_lib = pool.submit(shared.checks.validate, args.validator, capture, [])
        f_reparent = pool.submit(shared.reject_reparented, args.validator, capture, version_map,
                                 b"} XZ_5.2;", b"} XZ_5.0;", quiet=True)
        f_client = pool.submit(build_and_check_client, "client", "app", "client.c")
        f_compat = (pool.submit(build_and_check_client, "compat", "legacy", "compat.c")
                    if not args.generic else None)
        print("library", f_lib.result(), flush=True)
        print("  changed ancestry", f_reparent.result(), flush=True)
        print("client", f_client.result(), flush=True)
        if f_compat is not None:
            print("compat", f_compat.result(), flush=True)


if __name__ == "__main__":
    main()
