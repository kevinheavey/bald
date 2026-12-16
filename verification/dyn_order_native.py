"""Replay the Rust runtime relocation sorter and ELF outputs in both modes."""
import argparse
import os
from pathlib import Path
import subprocess
import tempfile

from dyn_abi import object_file
from link_probe import build_probe, HERE


CHOICES = """
.text
.globl choose,hidden,second
.hidden hidden
.type choose,@gnu_indirect_function
.type hidden,@gnu_indirect_function
.type second,@gnu_indirect_function
choose: ret
hidden: ret
second: ret
.data
.globl pointers
.type pointers,@object
pointers:
.quad hidden
.quad choose
.quad external
.quad second
.quad external2
.quad pointers
.quad local
local:
.quad 9
"""


def run(linker, tmp):
    probe = tmp / "sort"
    build_probe(HERE / "dyn_order_probe.rs", probe, {"bald_output_reloc_order",
                "bald_output_record_copy", "bald_par", "bald_elf_abi", "bald_elf_arch_dynamic",
                "bald_elf_byteorder", "bald_elf_types"})
    subprocess.run([probe, tmp], env={**os.environ, "RAYON_NUM_THREADS": "4"}, check=True)
    abi = tmp / "abi"
    build_probe(HERE / "dyn_abi_probe.rs", abi, {"bald_elf_arch_dynamic", "bald_elf_types"})
    for line in subprocess.check_output([abi], text=True).splitlines():
        name, *values = line.split()
        machine, width, be, flags, rel, _, absolute, _, _ = map(int, values)
        obj = object_file(machine, width, be, flags, rel, absolute)
        inputs = []
        for i, ext in enumerate("cabacb"):
            path = tmp / f"file{i}.o"
            path.write_bytes(obj.replace(b"slots", f"slot{i}".encode())
                            .replace(b"external", f"extern_{ext}".encode()))
            inputs.append(path)
        opts = ["--be8"] if name == "ArmBe" else []
        for mode in ["gnu", "lld", "nocomb"]:
            flavor = "ld.bfd" if mode == "gnu" else "ld.lld"
            extra = ["-z", "nocombreloc"] if mode == "nocomb" else []
            if name == "X86" and mode == "gnu":
                extra = ["-m", "elf_i386"]
            result = subprocess.run([linker, "--flavor", flavor, *opts, *extra, "-shared", "-soname",
                            "table.so", "--hash-style=sysv", "-o", tmp / f"{name}-{mode}.so",
                            *inputs], text=True, stderr=subprocess.PIPE)
            if name == "Ppc64V1" and mode != "gnu":
                if not result.returncode or "ELFv1 ABI is incompatible" not in result.stderr:
                    raise RuntimeError("missing ELFv1 LLD rejection")
            elif result.returncode:
                raise RuntimeError(result.stderr)
    subprocess.run(["as", "--64", "-o", tmp / "choices.o"], input=CHOICES, text=True, check=True)
    for mode in ["ld.bfd", "ld.lld"]:
        subprocess.run([linker, "--flavor", mode, "-shared", "-soname", "choices.so",
                        "--hash-style=sysv", "-o", tmp / f"{mode}-choices.so", tmp / "choices.o"],
                       check=True)
    subprocess.run(["lean", "-DwarningAsError=true", "--run", HERE / "DynOrderReplay.lean", tmp],
                   check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linker", type=Path, required=True)
    with tempfile.TemporaryDirectory() as root:
        run(parser.parse_args().linker.resolve(), Path(root))
