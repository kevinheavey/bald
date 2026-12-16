#!/usr/bin/env python3
"""Versioned diamond with COPY of relocated pointers, two TLS blocks and lazy IFUNCs."""

import argparse
import os
from pathlib import Path
import subprocess
import tempfile

LOADER = os.environ.get("BALD_FREESTANDING_LOADER", "/lib64/ld-linux-x86-64.so.2")

LEAF = """
.data
.balign 8
.global common
.type common,@object
common: .quad 0x1234567890abcdef, __ehdr_start
.size common,16
"""

PROVIDER = """
.text
.globl choose{n}
.type choose{n},@gnu_indirect_function
choose{n}:
    lea implementation(%rip),%rax
    ret
implementation:
    lea implementation(%rip),%rdx
    lea __ehdr_start(%rip),%rcx
    mov ${n},%eax
    ret
.data
.balign 8
.globl item{n}
.type item{n},@object
item{n}:
    .quad item{n}, common, local
.size item{n},24
local: .quad {n}
.section .tdata,"awT",@progbits
.balign 8
.globl tls{n}
.type tls{n},@tls_object
tls{n}: .quad 0xaaaabbbbccccddd{n},item{n}
.size tls{n},16
"""

START = """
.section .init_array,"aw",@init_array
.balign 8
init_table: .quad init
.section .fini_array,"aw",@fini_array
.balign 8
fini_table: .quad fini
.bss
.balign 8
obs: .zero 296
.text
.globl _start
_start:
    mov %rdx,%r12
    mov %fs:0,%rax
    mov %rax,obs(%rip)
    mov init_table(%rip),%rax
    mov %rax,obs+8(%rip)
    call *%rax
    mov fini_table(%rip),%rax
    mov %rax,obs+16(%rip)
    call *%r12
    mov $1,%eax
    mov $1,%edi
    lea obs(%rip),%rsi
    mov $296,%edx
    syscall
    mov $60,%eax
    xor %edi,%edi
    syscall
fini:
    movq $1,obs+24(%rip)
    ret
init:
    push %rbp
"""

OBSERVE = """
    lea choose{n}@PLT(%rip),%rcx
    movslq 2(%rcx),%rax
    lea 6(%rcx,%rax),%rbp
    mov %rbp,obs+{offset}+0(%rip)
    mov (%rbp),%rax
    mov %rax,obs+{offset}+8(%rip)
    call choose{n}@PLT
    mov %rdx,obs+{offset}+16(%rip)
    mov %rcx,obs+{offset}+24(%rip)
    mov (%rbp),%rax
    mov %rax,obs+{offset}+32(%rip)
    lea item{n}(%rip),%rax
    mov %rax,obs+{offset}+40(%rip)
    mov (%rax),%rcx
    mov %rcx,obs+{offset}+48(%rip)
    mov 8(%rax),%rcx
    mov %rcx,obs+{offset}+56(%rip)
    mov 8(%rcx),%r9
    mov %r9,obs+272(%rip)
    mov (%rcx),%rcx
    mov %rcx,obs+{offset}+64(%rip)
    mov 16(%rax),%rcx
    mov %rcx,obs+{offset}+72(%rip)
    mov (%rcx),%rcx
    mov %rcx,obs+{offset}+80(%rip)
    mov tls{n}@GOTTPOFF(%rip),%rax
    add %fs:0,%rax
    mov %rax,obs+{offset}+88(%rip)
    mov (%rax),%rcx
    mov %rcx,obs+{offset}+96(%rip)
    mov 8(%rax),%rcx
    mov %rcx,obs+272+{n}*8(%rip)
"""

REPEAT = """
    call choose{n}@PLT
    mov %rax,obs+{offset}+104(%rip)
    mov obs+{offset}(%rip),%rcx
    mov (%rcx),%rax
    mov %rax,obs+{offset}+112(%rip)
"""


def produce(linker, tmp):
    def assemble(name, source):
        subprocess.run(["as", "--64", "-o", name + ".o"], cwd=tmp, input=source, text=True, check=True)

    def library(name, source, version, symbols, *deps):
        assemble(name, source)
        (tmp / "exports.map").write_text(f"{version} {{ global: {symbols} }};\n")
        subprocess.run([linker, "-shared", "-z", "pack-relative-relocs", "--hash-style=both",
                        "-soname", name + ".so",
                        "--version-script", "exports.map", "-o", name + ".so", name + ".o",
                        *deps], cwd=tmp, check=True)

    library("leaf", LEAF, "SHARED", "common;")
    for n in (1, 2):
        library(f"p{n}", PROVIDER.format(n=n), f"GROUP{n}",
                f"item{n}; choose{n}; tls{n};", "leaf.so")
    # Four startup observations, 15 per provider, the shared leaf bias
    # and two pointers copied from the relocated TLS initialization images.
    def observe(pattern, n):
        return pattern.format(n=n, offset=32 + 120 * (n - 1))

    for a, b in [(1, 2), (2, 1)]:
        source = (START + observe(OBSERVE, b) + observe(OBSERVE, a)
                  + observe(REPEAT, a) + observe(REPEAT, b) + "    pop %rbp\n    ret\n")
        assemble("consumer", source)
        exe = f"consumer{a}"
        subprocess.run([linker, "--flavor", "ld.bfd", "-rpath-link=.", "-z", "lazy",
                        "-z", "mark-plt", "--hash-style=both", "--dynamic-linker", LOADER,
                        "-o", exe, "consumer.o", f"p{a}.so", f"p{b}.so"], cwd=tmp, check=True)
        for policy, env in [("lazy", {}), ("now", {"LD_BIND_NOW": "1"}),
                            ("uncached", {"LD_BIND_NOT": "1"})]:
            trace = subprocess.check_output([LOADER, "--library-path", ".", "./" + exe], cwd=tmp, env=env)
            if len(trace) != 296 or trace[24] != 1:
                raise ValueError("missing finalizer")
            (tmp / f"{exe}.{policy}").write_bytes(trace)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linker", required=True, type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as root:
        produce(args.linker.resolve(), Path(root))
        subprocess.run(["lean", "-DwarningAsError=true", "--run",
                        "verification/DynRuntimeReplay.lean", root], check=True)
