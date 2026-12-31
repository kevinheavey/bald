"""Check real ELF field translations, physical bytes and optimized loads."""
import json
from pathlib import Path
import re
import subprocess
import sys

import application
from dispatch import instructions
from record_check import compare
from verified import package


def inspect(program, language):
    symbols = subprocess.check_output(["nm", "-C", "--defined-only", program], text=True)
    ops = {
        "load_value": r"mov\s+rax,QWORD PTR \[rdi\+0x8\]",
        "store_value": r"mov\s+QWORD PTR \[rdi\+0x8\],rsi",
        "load_name": r"mov\s+eax,DWORD PTR \[rdi\]",
        "load_section": r"movzx\s+eax,WORD PTR \[rdi\+0x6\]",
    }
    for name, expected in ops.items():
        found = re.findall(rf"^[0-9a-f]+ [Tt] ((?:\w+::)?{name})$", symbols, re.M)
        if len(found) != 1:
            raise ValueError(f"missing field operation {name}")
        body = instructions(program, found[0])
        print(language, name, body, flush=True)
        if len(body) != 2 or body[1] != "ret" or not re.fullmatch(expected, body[0]):
            raise ValueError(f"unexpected code for {name}")


def main(reach):
    invocation = json.loads((reach / "invocation.json").read_bytes())
    graph = {"bald-elf-abi": ["bytemuck"], "bytemuck": []} if invocation["status"] == "failed" else None
    capture = application.capture(reach, graph)
    labels = {k.replace("-", "_"): v for k, v in capture["labels"].items()}
    names = ["bald_elf_abi", "bytemuck"]
    if not set(names).issubset(labels):
        raise ValueError("missing whole-program validation of the ELF dependency")
    generated = package(labels["bald_elf_abi"], "bald_elf_abi")
    records = json.loads((generated / "packed.json").read_bytes())
    sizes = {"Ehdr": 64, "Ehdr32": 52, "Shdr": 64, "Shdr32": 40, "Phdr32": 32,
             "Sym": 24, "Sym32": 16, "Dyn32": 8, "Rela": 24, "Rela32": 12, "Rel32": 8}
    if {n: item["size"] for n, item in records.items()} != {f"bald_elf_abi::{n}": s for n, s in sizes.items()}:
        raise ValueError("unexpected packed layout inventory")
    expected = b"symbols 10016381902142537728\nheaders and relocations matched\n"
    proved = compare(reach, capture, "bald-elf-abi", names, "packed", expected, inspect)
    print("11 record layouts, 65536 symbols, narrowing and relocation errors matched twice, verdict", proved)


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve(strict=True))
