#!/usr/bin/env python3
"""Check XZ 5.4.1's version map, library and clients of default and compatibility symbols."""
import argparse
import hashlib
import io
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
    for cmd in (["./configure", "--disable-doc", "--disable-nls", "--disable-static",
                 "--disable-clmul-crc", versions], ["make", "-j2", "-C", "src/liblzma"]):
        subprocess.run(cmd, cwd=src, env=env, stdout=subprocess.DEVNULL, check=True, timeout=120)
    (root / "ld.bfd").symlink_to(args.linker.resolve(strict=True))
    shim = root / "shim"
    shim.mkdir()
    wrapper = shim / "ld.bfd"
    wrapper.write_text('#!/bin/sh\nexec "$SNAPSHOT" run "$DEST" "$DRIVER" "$@" >"$DEST.pin"\n')
    wrapper.chmod(0o700)

    def link(stage, target, *flags):
        dest = root / stage
        cmd = ["gcc", f"-B{shim}/", "-fuse-ld=bfd", "-fno-use-linker-plugin", "-O2",
               "-Wl,--no-incremental,--no-fork,--build-id=0x1234abcd", *flags, "-o", target]
        subprocess.run(cmd, cwd=work, check=True, timeout=90,
                       env=dict(env, DRIVER=str(root / "ld.bfd"), SNAPSHOT=str(args.snapshot.resolve()), DEST=str(dest)))
        print(stage, shared.checks.validate(args.validator, dest, []), flush=True)
        return dest

    capture = link("library", SONAME, "-fPIC", "-shared", f"-Wl,--version-script={version_map},-soname,{SONAME}",
                   *sorted(Path(".libs") / obj.name for obj in (work / ".libs").glob("*.o")), "-pthread")
    shared.reject_reparented(args.validator, capture, version_map, b"} XZ_5.2;", b"} XZ_5.0;")
    (work / "client.c").write_text("""
#include <lzma.h>
int main(void) {
    lzma_filter filters[] = {{LZMA_VLI_UNKNOWN, 0}};
    lzma_filters_free(filters, 0);
    return lzma_version_number() != LZMA_VERSION || lzma_cputhreads() == 0;
}
""")
    link("client", "app", "-Iapi", "-fPIE", "-pie", "client.c", f"./{SONAME}")
    runtime = {"LD_LIBRARY_PATH": str(work), "LD_BIND_NOW": "1"}
    subprocess.run([work / "app"], cwd=work, check=True, timeout=10, env=runtime)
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
        link("compat", "legacy", "-Iapi", "-fPIE", "-pie", "compat.c", f"./{SONAME}")
        subprocess.run([work / "legacy"], cwd=work, check=True, timeout=10, env=runtime)


if __name__ == "__main__":
    main()
