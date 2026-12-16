#!/usr/bin/env python3
"""Replay one freestanding Bald ET_EXEC startup and teardown against glibc ld.so."""

import argparse
import os
from pathlib import Path
import struct
import subprocess
import tempfile


LOADER = os.environ.get("BALD_FREESTANDING_LOADER", "/lib64/ld-linux-x86-64.so.2")

# The implementation returns its address and the DSO load bias in extra
# registers. Both are independent of the slot observations in the caller.
PROVIDER = """
.text
.globl choose
.type choose,@gnu_indirect_function
choose:
    lea implementation(%rip),%rax
    ret
.type implementation,@function
implementation:
    lea implementation(%rip),%rdx
    lea __ehdr_start(%rip),%rcx
    mov $0x13579b,%eax
    ret
.data
.globl item
.type item,@object
item:
    .quad 0xdeadbeef01020304,0x5555666677778888
.size item,16
.section .tdata,"awT",@progbits
.balign 8
.globl tlsitem
.type tlsitem,@tls_object
tlsitem:
    .quad 0x123456789abcdef0
.size tlsitem,8
"""

# The executable has one constructor and destructor. The startup stub does
# the constructor dispatch a libc crt would normally perform. On shutdown
# it calls the loader's actual finalizer (entry %rdx) before writing stdout.
# Decode the RIP-relative jmp *disp32(%rip) at choose@PLT to read its slot
# without referencing choose@GOTPCREL, which would force eager binding.
CONSUMER = """
.section .init_array,"aw",@init_array
.balign 8
init_table: .quad init
.section .fini_array,"aw",@fini_array
.balign 8
fini_table: .quad fini
.bss
.balign 8
obs: .zero 144
.text
init:
    push %rbp
    lea choose@PLT(%rip),%rcx
    movslq 2(%rcx),%rax
    lea 6(%rcx,%rax),%rbp
    mov %rbp,obs+88(%rip)
    mov (%rbp),%rax
    mov %rax,obs+96(%rip)
    call choose@PLT
    mov %rax,obs+120(%rip)
    mov %rdx,obs+64(%rip)
    mov %rcx,obs+56(%rip)
    mov (%rbp),%rax
    mov %rax,obs+104(%rip)
    pop %rbp
    ret
fini:
    movq $1,obs+136(%rip)
    ret
main:
    sub $8,%rsp
    call choose@PLT
    mov %rax,obs+128(%rip)
    mov obs+88(%rip),%rbp
    mov (%rbp),%rax
    mov %rax,obs+112(%rip)
    add $8,%rsp
    ret
.global _start
_start:
    mov %rdx,%r12
    mov init_table(%rip),%rax
    mov %rax,obs+72(%rip)
    call *%rax
    mov fini_table(%rip),%rax
    mov %rax,obs+80(%rip)
    lea item(%rip),%rax
    mov %rax,obs(%rip)
    movq $16,obs+8(%rip)
    mov (%rax),%rcx
    mov %rcx,obs+16(%rip)
    mov 8(%rax),%rcx
    mov %rcx,obs+24(%rip)
    mov %fs:0,%rcx
    mov %rcx,obs+32(%rip)
    mov tlsitem@GOTTPOFF(%rip),%rax
    add %rcx,%rax
    mov %rax,obs+40(%rip)
    mov (%rax),%rcx
    mov %rcx,obs+48(%rip)
    call main
    call *%r12
    mov $1,%eax
    mov $1,%edi
    lea obs(%rip),%rsi
    mov $144,%edx
    syscall
    mov $60,%eax
    xor %edi,%edi
    syscall
"""


def produce(linker, tmp):
    for obj, source in (("provider.o", PROVIDER), ("consumer.o", CONSUMER)):
        subprocess.run(["as", "--64", "-o", obj], cwd=tmp, input=source, text=True, check=True)
    (tmp / "exports.map").write_text("MIXED { global: item; tlsitem; choose; };\n")
    subprocess.run([linker, "-shared", "--hash-style=both", "-soname", "provider.so",
                    "--version-script", "exports.map", "-o", "provider.so", "provider.o"],
                   cwd=tmp, check=True)
    subprocess.run([linker, "-z", "lazy", "--hash-style=both", "--dynamic-linker", LOADER,
                    "-o", "consumer", "consumer.o", "provider.so"], cwd=tmp, check=True)

    def observe(env):
        # No inherited LD_BIND_NOW, LD_BIND_NOT or LD_PRELOAD.
        return subprocess.check_output([LOADER, "--library-path", ".", "./consumer"], cwd=tmp, env=env)

    live = observe({})
    (dst, size, low, high, tp, tls, initial, bias, target, init, fini, site,
     before, after_init, after_main, first, second, finished) = struct.unpack("<18Q", live)
    if not (dst and size == 16 and low == 0xdeadbeef01020304 and high == 0x5555666677778888
            and tp == tls + 8 and initial == 0x123456789abcdef0
            and bias and bias % 4096 == 0 and target > bias
            and init and fini and init != fini and site and before and before != target
            and target == after_init == after_main and first == second == 0x13579b and finished == 1):
        raise ValueError(f"unexpected mixed native trace {live.hex()}")
    (tmp / "live").write_bytes(live)
    for index in range(18):
        altered = bytearray(live)
        altered[index * 8] ^= 1
        (tmp / f"bad-{index}").write_bytes(altered)

    # Real glibc controls with unchanged ELF inputs. Eager binding skips
    # the trampoline. Disabling the cache leaves it in place on both calls.
    for index, mode in enumerate(("LD_BIND_NOW", "LD_BIND_NOT"), start=18):
        control = observe({mode: "1"})
        words = struct.unpack("<18Q", control)
        new_tp, new_bias = words[4], words[7]
        new_target = new_bias + (target - bias)
        slot = new_target if mode == "LD_BIND_NOW" else before
        expected = (dst, size, low, high, new_tp, new_tp - 8, initial, new_bias, new_target,
                    init, fini, site, slot, slot, slot, first, second, finished)
        if words != expected:
            raise ValueError(f"unexpected {mode} trace {control.hex()}")
        (tmp / f"bad-{index}").write_bytes(control)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linker", required=True, type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as root:
        produce(args.linker.resolve(), Path(root))
        subprocess.run(["lean", "-DwarningAsError=true", "--run",
                        "verification/DynMixedReplay.lean", root], check=True)
    print("Checked mixed COPY, TLS, IFUNC and lifecycle traces with 18 mutations and 2 policy controls")
