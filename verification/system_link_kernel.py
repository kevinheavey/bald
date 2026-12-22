"""Relink a Linux kernel for x86-64 with its own linker script, and boot it.

This needs the build tree of a kernel, made with `make O=BUILD vmlinux`. The
test repeats the last link of that build with the reference and GNU ld. With
--qemu it boots both images until a small init program has run threads."""

import argparse
import os
from pathlib import Path
import re
import shlex
import shutil
import subprocess
import tempfile

from link_reference_tools import require, run

INIT = r"""
#include <fcntl.h>
#include <pthread.h>
#include <stdio.h>
#include <sys/mount.h>
#include <sys/reboot.h>
#include <sys/stat.h>
#include <sys/sysmacros.h>
#include <unistd.h>
static __thread long own = 20;
static void *work(void *p) { return (void *)(own += (long)p); }
int main(void) {
    mkdir("/dev", 0755);
    mknod("/dev/console", S_IFCHR | 0600, makedev(5, 1));
    int fd = open("/dev/console", O_RDWR);
    for (int i = 0; i < 3; i++) dup2(fd, i);
    long sum = 0;
    for (long i = 0; i < 4; i++) {
        pthread_t t;
        void *result = 0;
        if (!pthread_create(&t, 0, work, (void *)i)) pthread_join(t, &result);
        sum += (long)result;
    }
    printf("INIT %d %ld\n", getpid(), sum);
    fflush(stdout);
    sync();
    reboot(RB_AUTOBOOT);
    for (;;) pause();
}
"""


def command(build):
    """The arguments of the final link, as scripts/link-vmlinux.sh passes them."""
    saved = (build/".vmlinux.cmd").read_text().splitlines()[0]
    words = shlex.split(saved.split(":=", 1)[1].split(";")[0])
    at = next(i for i, w in enumerate(words) if w.endswith("link-vmlinux.sh"))
    ld, flags, more = words[at+1:at+4]
    extra = [p for p in (".vmlinux.export.o", "init/version-timestamp.o") if (build/p).exists()]
    libs = [p for p in ("lib/lib.a", "arch/x86/lib/lib.a") if (build/p).exists()]
    tables = sorted(build.glob(".tmp_vmlinux[0-9].kallsyms.o"))[-1:]
    return shutil.which(ld), [*flags.split(), *more.split(), "--script=arch/x86/kernel/vmlinux.lds", "--whole-archive",
        "vmlinux.a", *extra, "--no-whole-archive", "--start-group", *libs, "--end-group", *(p.name for p in tables)]


def boot(qemu, image, initrd):
    log = subprocess.run([*qemu, "-m", "256", "-smp", "2", "-nographic", "-nic", "none", "-no-reboot", "-kernel", image,
                          "-initrd", initrd, "-append", "console=ttyS0 panic=-1"],
                         capture_output=True, text=True, timeout=180, stdin=subprocess.DEVNULL).stdout
    require("INIT 1 86" in log, log[-3000:])


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("reference", type=Path)
    parser.add_argument("--build", type=Path, required=True)
    parser.add_argument("--qemu", help="command that runs qemu-system-x86_64")
    options = parser.parse_args()
    reference, build = options.reference.resolve(), options.build.resolve()
    gnu, argv = command(build)
    with tempfile.TemporaryDirectory(prefix="system-link-kernel-") as root:
        where = Path(root)
        os.chdir(build)
        loads = {}
        for who, linker in (("reference", reference), ("gnu", gnu)):
            image = where/who
            run(linker, *argv, "-o", str(image), timeout=600)
            rows = re.findall(r"LOAD +\S+ (\S+) (\S+) \S+ \S+ (.{3}) (\S+)", run("readelf", "-lW", str(image)))
            loads[who] = rows
        require(loads["reference"] == loads["gnu"], loads)
        names = [sorted(row.split()[-1] for row in run("nm", str(where/who)).splitlines()) for who in loads]
        require(names[0] == names[1] and len(names[0]) > 1000, "different symbols")
        # A relocatable kernel moves every symbol that is not absolute.
        fixed = [{row.split()[-1] for row in run("nm", str(where/who)).splitlines() if row.split()[-2] in "aA"} for who in loads]
        # GNU ld also makes `ABSOLUTE(x) + __per_cpu_load` absolute, although
        # that sum is an address.
        other = {n for n in fixed[1]-fixed[0] if not n.startswith("init_per_cpu__")} | fixed[0]-fixed[1]
        require(not other, sorted(other))
        if options.qemu:
            (where/"init.c").write_text(INIT)
            run("gcc", "-O2", "-static", str(where/"init.c"), "-o", str(where/"init"))
            packed = subprocess.run(["cpio", "-o", "-H", "newc", "--quiet"], input=b"init\n", capture_output=True, check=True, cwd=where)
            (where/"initrd").write_bytes(packed.stdout)
            for who in loads:
                boot(shlex.split(options.qemu), where/who, where/"initrd")
    print("the kernel has the segments and symbols of GNU ld's" + (" and boots" if options.qemu else ""))


if __name__ == "__main__":
    main()
