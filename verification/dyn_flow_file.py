"""Reconstruct linked TLS tables independently from code and symbol tables."""
import argparse
from pathlib import Path
import struct
import subprocess
import tempfile

from dyn_ifunc import sections
from relr_encode_mir import ROOT, check


LOADER = "/lib64/ld-linux-x86-64.so.2"


def build(linker, temp, n, shared, mixed, lazy, first):
    provider = '.section .tdata,"awT",@progbits\n.balign 16\n'
    consumer = '.text\n'
    for i in range(n):
        symbol = f"object_{i}"
        provider += f".global {symbol}\n.type {symbol},@tls_object\n{symbol}: .quad {100+i}\n.size {symbol},8\n"
        if mixed and i % 2 == 1:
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
    for i in range(n):
        consumer += f"    call ref_{i}\n    cmpq ${100+i}, (%rax)\n    jne failed\n"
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
        subprocess.run(["as", "--64", "-o", obj + ".o"], input=source, cwd=temp,
                       text=True, check=True)
        args = [linker, "--hash-style=both", "-z", "lazy" if lazy else "now",
                "-o", obj + ".so", obj + ".o"]
        if shared or obj == "data":
            args.extend(["-shared", "-soname", obj + ".so"])
        else:
            args.extend(["--dynamic-linker", LOADER])
        if obj == "root":
            args.extend(["-e", "_start", "data.so"])
        subprocess.run(args, cwd=temp, check=True)


def symbols(data, sections, table, string):
    _, start, size = sections[table]
    strings = sections[string][1]
    values = {}
    for i, p in enumerate(range(start, start+size, 24)):
        key, address = struct.unpack_from("<I4xQ", data, p)
        s = strings + key
        values[data[s:data.index(0, s)].decode()] = (i, address)
    return values


def inputs(temp, n, mixed):
    path = temp / "root.so"
    sec, raw = sections(path), path.read_bytes()
    dyn = symbols(raw, sec, ".dynsym", ".dynstr")
    syms = symbols(raw, sec, ".symtab", ".strtab")
    text, offset, _ = sec[".text"]
    got = sec[".got"][0]
    entries = []
    for i in range(n):
        pc = syms[f"ref_{i}"][1]
        p = offset + pc - text
        desc = mixed and i % 2 == 1
        opcode = b"\x48\x8d\x05" if desc else b"\x48\x8b\x05"
        check(raw[p:p+3] == opcode, "TLS reference was relaxed")
        slot = pc + 7 + struct.unpack_from("<i", raw, p+3)[0]
        check(got <= slot, "slot below GOT")
        entries.append((slot - got, dyn[f"object_{i}"][0], int(desc), pc, i))
    entries.sort()
    return raw, sec, entries


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linker", type=Path, required=True)
    args = parser.parse_args()
    cases = [
        # Number of entries, shared object, mixed IE/descriptors, lazy, preceding RELATIVE
        (1, False, False, False, 0),
        (63, False, False, False, 0),
        (64, False, False, False, 0),
        (65, True, False, False, 1),
        (5, True, True, True, 0),
        (65, True, True, False, 1),
    ]
    with tempfile.TemporaryDirectory() as work:
        dirs = []
        total = 0
        for i, (n, shared, mixed, lazy, first) in enumerate(cases):
            path = Path(work) / str(i)
            path.mkdir()
            dirs.append(path)
            build(args.linker.resolve(), path, n, shared, mixed, lazy, first)
            raw, sec, entries = inputs(path, n, mixed)
            _, p, size = sec[".rela.dyn"]
            check(size == 24*(first+n), "unexpected dynamic relocation count")
            head = [sec[".got"][0], p + 24*first, first, int(shared), int(n >= 64 and not mixed)]
            with (path / "trace").open("w") as f:
                for row in [head, *entries]:
                    print(*row, file=f)
            # Execute the actual linked image on glibc. Each accessor reads
            # the TLS address produced by the linker and checks the value.
            subprocess.run([LOADER, "--library-path", path, path / "root.so"], cwd=path, check=True)
            total += len(raw)
        subprocess.run(["lean", "-DwarningAsError=true", "--run",
                        "verification/DynFlowFileReplay.lean", *dirs], cwd=ROOT, check=True)
        rows = sum(c[0] for c in cases)
        print(f"ELF publication: {len(cases)} full-file matches ({total} bytes), "
              f"{rows} predicted TLS rows and live glibc accesses")


if __name__ == "__main__":
    main()
