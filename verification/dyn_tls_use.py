"""Replay imported TLS references, including repeated and mixed-model uses."""
import argparse
from pathlib import Path
import subprocess
import tempfile

from dyn_flow_file import LOADER
from relr_encode_mir import ROOT


def build(linker, path, mode, uses, shared, lazy, first):
    provider = '.section .tdata,"awT",@progbits\n.balign 16\n'
    consumer = '.text\n'
    # Reverse provider order so consumer slot selection cannot use that order.
    for key in reversed(list(dict.fromkeys(key for key, _ in uses))):
        symbol = f"object_{key}"
        provider += f".global {symbol}\n.type {symbol},@tls_object\n{symbol}: .quad {100+key}\n.size {symbol},8\n"
    for i, (key, desc) in enumerate(uses):
        symbol = f"object_{key}"
        if desc:
            consumer += f"""ref_{i}:
    lea {symbol}@tlsdesc(%rip), %rax
    sub $8, %rsp
    call *{symbol}@tlscall(%rax)
    add $8, %rsp
"""
        else:
            consumer += f"ref_{i}: mov {symbol}@gottpoff(%rip), %rax\n"
        consumer += "    add %fs:0,%rax\n    ret\n"
    consumer += ".global _start\n_start:\n"
    for i, (key, _) in enumerate(uses):
        consumer += f"    call ref_{i}\n    cmpq ${100+key}, (%rax)\n    jne failed\n"
    consumer += """
    xor %edi,%edi
    jmp finish
failed: mov $1,%edi
finish: mov $60,%eax
    syscall
.section .note.GNU-stack,"",@progbits
"""
    if first:
        consumer += ".data\n.balign 8\nlocal_pointer: .quad local_pointer\n"
    for obj, source in (("data", provider), ("root", consumer)):
        subprocess.run(["as", "--64", "-o", obj + ".o"], input=source, cwd=path,
                       text=True, check=True)
        args = [linker, "--flavor", mode, "--hash-style=both", "-z", "lazy" if lazy else "now",
                "-o", obj + ".so", obj + ".o"]
        if shared or obj == "data":
            args.extend(["-shared", "-soname", obj + ".so"])
        else:
            args.extend(["--dynamic-linker", LOADER])
        if obj == "root":
            args.extend(["-e", "_start", "data.so"])
        subprocess.run(args, cwd=path, check=True)
    subprocess.run([LOADER, "--library-path", path, path / "root.so"], cwd=path, check=True)


def cases():
    for shared in (False, True):
        for a, b in ((False, False), (True, True), (True, False), (False, True)):
            yield [(7, a), (7, b), (7, a)], shared, False, False
        # Keep one pure descriptor, one IE and two names merging in opposite orders.
        yield [(9, True), (7, True), (3, False), (4, False), (7, False),
               (3, True), (4, False), (9, True), (7, True)], shared, True, shared
        for n in (63, 64, 65):
            first = [(i, i % 2 == 0) for i in range(n)]
            again = [(i, False) for i in reversed(range(n))]
            yield first + again, shared, False, shared


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linker", type=Path, required=True)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as work:
        dirs = []
        for i, options in enumerate(cases()):
            uses, shared, _, _ = options
            modes = ["ld.lld"]
            # GNU places retained descriptors in .rela.plt. Exercise its
            # second TLS scan when every descriptor can relax into .got.
            if shared and {k for k, d in uses if d} <= {k for k, d in uses if not d}:
                modes.append("ld.bfd")
            for mode in modes:
                path = Path(work) / f"{i}-{mode}"
                path.mkdir()
                dirs.append(path)
                build(args.linker.resolve(), path, mode, *options)
        subprocess.run(["lean", "-DwarningAsError=true", "--run",
                        "verification/DynTlsUseReplay.lean", *dirs], cwd=ROOT, check=True)


if __name__ == "__main__":
    main()
