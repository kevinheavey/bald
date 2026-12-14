#!/usr/bin/env python3
"""Check XZ 5.4.1's generic version map, library and a client using all three version nodes."""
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
MAP = "liblzma_generic.map"
SONAME = "liblzma.so.5"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("linker", "snapshot", "validator", "xz", "destination"):
        parser.add_argument(f"--{name}", type=Path, required=True)
    args = parser.parse_args()
    data = args.xz.read_bytes()
    require(hashlib.sha256(data).hexdigest() == SHA256, "wrong XZ source archive")
    root = args.destination.resolve()
    root.mkdir()
    with tarfile.open(fileobj=io.BytesIO(data)) as archive:
        archive.extractall(root, filter="data")
    src = root / "xz-5.4.1"
    work = src / "src/liblzma"
    env = dict(shared.checks.environment(), CC="gcc", CFLAGS="-O2 -fno-merge-constants -fno-tree-slp-vectorize")
    # Suppress Linux-only compatibility aliases in the objects. Apply the
    # upstream generic map explicitly when relinking those same PIC objects.
    for cmd in (["./configure", "--disable-doc", "--disable-nls", "--disable-static",
                 "--disable-clmul-crc", "--disable-symbol-versions"], ["make", "-j2", "-C", "src/liblzma"]):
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

    capture = link("library", SONAME, "-fPIC", "-shared", f"-Wl,--version-script={MAP},-soname,{SONAME}",
                   *sorted(Path(".libs") / obj.name for obj in (work / ".libs").glob("*.o")), "-pthread")
    shared.reject_reparented(args.validator, capture, MAP, b"} XZ_5.2;", b"} XZ_5.0;")
    (work / "client.c").write_text("""
#include <lzma.h>
int main(void) {
    lzma_filter filters[] = {{LZMA_VLI_UNKNOWN, 0}};
    lzma_filters_free(filters, 0);
    return lzma_version_number() != LZMA_VERSION || lzma_cputhreads() == 0;
}
""")
    link("client", "app", "-Iapi", "-fPIE", "-pie", "client.c", f"./{SONAME}")
    subprocess.run([work / "app"], cwd=work, check=True, timeout=10,
                   env={"LD_LIBRARY_PATH": str(work), "LD_BIND_NOW": "1"})


if __name__ == "__main__":
    main()
