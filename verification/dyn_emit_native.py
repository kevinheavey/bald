"""Compare ELF64 relocation and lifecycle bytes with the Lean contract."""
import argparse
import json
from pathlib import Path
import struct
import subprocess
import tempfile

from proof_mir import ROOT, check


def native(linker, tmp):
    """Supply independent sites and IDs from section and symbol tables."""
    from dyn_ifunc import sections
    from dyn_mixed import PROVIDER, CONSUMER, LOADER

    extra = """
.section .preinit_array,"aw",@preinit_array
.balign 8
.quad init
.text
.global _init, _fini
_init: ret
_fini: ret
.type localfn,@gnu_indirect_function
resolver:
localfn: lea _init(%rip),%rax
ret
.data
.quad localfn
"""
    for obj, source in (("provider.o", PROVIDER), ("consumer.o", CONSUMER + extra)):
        subprocess.run(["as", "--64", "-o", obj], cwd=tmp, input=source, text=True, check=True)
    subprocess.run([linker, "-shared", "-soname", "provider.so", "-o", "provider.so", "provider.o"],
                   cwd=tmp, check=True)
    subprocess.run([linker, "-z", "lazy", "--dynamic-linker", LOADER,
                    "-o", "consumer", "consumer.o", "provider.so"], cwd=tmp, check=True)
    image = tmp / "consumer"
    sec, raw = sections(image), image.read_bytes()

    def symbols(table):
        _, start, size = sec[table]
        strings = sec[".dynstr" if table == ".dynsym" else ".strtab"][1]
        result = {}
        for i, p in enumerate(range(start, start + size, 24)):
            name, value = struct.unpack_from("<I4xQ", raw, p)
            n = strings + name
            result[raw[n:raw.index(0, n)].decode()] = (i, value)
        return result

    dyn, syms = symbols(".dynsym"), symbols(".symtab")
    args = [sec[".got"][0], dyn["tlsitem"][0], dyn["item"][1], dyn["item"][0],
            sec[".igot"][0], syms["resolver"][1], sec[".got.plt"][0], dyn["choose"][0], sec[".plt"][0],
            syms["_init"][1], syms["_fini"][1]]
    for array in (".preinit_array", ".init_array", ".fini_array"):
        addr, _, size = sec[array]
        args.extend([addr, size])
    output = subprocess.check_output(
        ["lean", "-DwarningAsError=true", "--run", "verification/DynEmitReplay.lean",
         *map(str, args)], cwd=ROOT, text=True)
    expected = bytes(json.loads(output))

    def payload(section):
        _, p, n = sec[section]
        return raw[p:p+n]

    directory = payload(".dynamic")
    hooks = b"".join(directory[i:i+16] for i in range(0, len(directory), 16)
                     if struct.unpack_from("<Q", directory, i)[0] in (12, 13, 32, 33, 25, 27, 26, 28))
    actual = payload(".rela.dyn") + payload(".rela.plt") + payload(".got.plt")[24:32] + hooks
    check(len(actual) == 232 and actual == expected, "Bald and Lean disagree on relocation or hook bytes")
    print("Verified four Bald RELA records, a lazy slot and eight lifecycle entries against Lean")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linker", type=Path, required=True)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as directory:
        native(args.linker.resolve(), Path(directory))
