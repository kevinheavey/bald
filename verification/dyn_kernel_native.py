"""Compare every PT_LOAD byte of actual Linux execve images with the mapper."""
import argparse
from pathlib import Path
import subprocess
import tempfile

# At the ELF entry, before any libc or ld.so code. Only the initial
# process stack is modified. Echo the bias followed by every load byte.
START = """
.global _start
.text
_start:
    lea __ehdr_start(%rip),%r12
    lea _start(%rip),%r13
    sub 24(%r12),%r13
    push %r13
    mov %rsp,%rsi
    mov $8,%edx
    call output
    movzwl 56(%r12),%r14d
    add 32(%r12),%r12
next:
    cmpl $1,(%r12)
    jne skip
    mov 40(%r12),%rdx
    test %rdx,%rdx
    jz skip
    mov 16(%r12),%rsi
    add %r13,%rsi
    call output
skip:
    add $56,%r12
    dec %r14
    jnz next
    xor %edi,%edi
    jmp done
output:
    mov $1,%edi
    mov $1,%eax
    syscall
    test %rax,%rax
    jle failed
    add %rax,%rsi
    sub %rax,%rdx
    jne output
    ret
failed:
    mov $1,%edi
done:
    mov $60,%eax
    syscall
.section .rodata
    .fill 199,1,0x8e
.section .data
    .fill {n},1,0xbd
.section .bss
    .zero {bss}
"""


def run(linker, root):
    files = []
    for n, bss in [(1, 37), (4096, 1), (0, 12289), (4097, 8192)]:
        subprocess.run(["as", "-o", "start.o"], text=True, input=START.format(n=n, bss=bss),
                       cwd=root, check=True)
        for args in ([], ["-pie"]):
            exe = root / str(len(files))
            subprocess.run([linker, *args, "--no-dynamic-linker", "-o", exe, "start.o"],
                           cwd=root, check=True)
            observed = subprocess.check_output([exe], timeout=10)
            exe.with_suffix(".live").write_bytes(observed)
            files.append(exe)
    subprocess.run(["lean", "-DwarningAsError=true", "--run",
                    "verification/DynKernelNative.lean", *files], check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linker", required=True, type=Path)
    with tempfile.TemporaryDirectory() as temp:
        run(parser.parse_args().linker.resolve(), Path(temp))
