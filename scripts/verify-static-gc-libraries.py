#!/usr/bin/env python3
"""Compare static incremental links using installed zlib and Brotli archives with GNU BFD."""
import argparse
import os
from pathlib import Path
import subprocess
import tempfile

from elf_facts import Elf
from static_elf_verification import require, section
from static_relink_benchmark import timings

ENTRY = """.globl _start
.type _start,@function
_start:
.cfi_startproc
call probe
mov %eax,%edi
mov $60,%eax
syscall
.cfi_endproc
.size _start,.-_start
.section .note.GNU-stack,"",@progbits
"""

ADLER = """
extern unsigned long adler32(unsigned long, const unsigned char *, unsigned int);
static int check(void) { return adler32(1, (const unsigned char *)"abc", 3) == 0x024d0127ul; }
"""

BROTLI = """
struct BrotliTransforms;
extern const struct BrotliTransforms *BrotliGetTransforms(void);
extern int BrotliTransformDictionaryWord(unsigned char *, const unsigned char *, int,
                                         const struct BrotliTransforms *, int);
static int check(void) {
    unsigned char dst[16];
    int n = BrotliTransformDictionaryWord(dst, (const unsigned char *)"abc", 3, BrotliGetTransforms(), 0);
    return n == 3 && dst[0] == 'a' && dst[1] == 'b' && dst[2] == 'c';
}
"""


def global_definitions(path):
    elf = Elf(path.read_bytes())
    return {s["name"]: (s["bind"], s["type"], s["size"]) for s in elf.symbols(section(elf, ".symtab"))
            if s["bind"] != 0 and s["shndx"] != 0}


def history(work, linker, cc, archive, source, api, baseline, pairs):
    run = lambda args, **kw: subprocess.run(args, cwd=work, check=True, capture_output=True, text=True, **kw)
    env = dict(os.environ, BALD_CACHE=str(work / "cache"))
    run(["as", "-o", "entry.o"], input=ENTRY)
    rows = run(["nm", "-g", "--defined-only", str(archive)]).stdout.splitlines()
    library_names = {row.split()[-1] for row in rows if len(row.split()) >= 3}
    variants = []
    for stage, delta in enumerate([0, 1, 2]):
        program = source + f"\nint probe(void) {{ return (check() ? 17 : 90) + {delta}; }}\n"
        run([cc, "-x", "c", "-", "-O2", "-ffunction-sections", "-fdata-sections", "-fno-stack-protector",
             "-fno-pie", "-fno-pic", "-c", "-o", "probe.o"], input=program)
        variants.append(("probe.o", (work / "probe.o").read_bytes()))
        args = ["-static", "--gc-sections", "--eh-frame-hdr", "-e", "_start", "entry.o", "probe.o", archive]
        linked = run([linker, "--incremental", "--stats", "--no-fork", "--threads=1", "-o", "out", *args], env=env)
        run(["ld.bfd", "-o", "fresh", *args])
        if stage:
            require("bald: patch-link:" in linked.stderr or "bald: replace-link:" in linked.stderr, linked.stderr)
        observed = []
        for image in ("out", "fresh"):
            require(subprocess.run([work / image]).returncode == 17 + delta, f"{archive.name} stage {stage}: {image}")
            observed.append({k: v for k, v in global_definitions(work / image).items() if k in library_names})
        require(api in observed[1] and observed[0] == observed[1], f"{archive.name}: {observed}")

    if baseline:
        stages = [("cold", 0, ()), ("null", None, ("null-link",)), ("byte edit", 1, ("patch-link", "replace-link")),
                  ("second edit", 2, ("patch-link", "replace-link"))]
        timings(work, (baseline, linker), ["--incremental", "--no-fork", "--threads=1", "-o", "out", *args],
                variants, stages, pairs, archive.name)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("linker", type=Path)
    parser.add_argument("--cc", default="cc")
    parser.add_argument("--benchmark-against", type=Path)
    parser.add_argument("--pairs", type=int, default=60)
    args = parser.parse_args()
    if args.pairs < 1:
        parser.error("pairs must be positive")
    baseline = args.benchmark_against.resolve(strict=True) if args.benchmark_against else None
    linker = args.linker.resolve(strict=True)
    for name, source, api in [("libz.a", ADLER, "adler32"), ("libbrotlicommon.a", BROTLI, "BrotliGetTransforms")]:
        result = subprocess.check_output([args.cc, "-print-file-name=" + name], text=True).strip()
        archive = Path(result).resolve(strict=True)
        with tempfile.TemporaryDirectory() as directory:
            history(Path(directory), linker, args.cc, archive, source, api, baseline, args.pairs)
    print("Verified zlib and Brotli calls, six executable images and four incremental patches.")


if __name__ == "__main__":
    main()
