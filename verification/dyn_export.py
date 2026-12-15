"""Compare GNU bucket ordering with both the production pass and linked ELF files."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import tempfile

from link_probe import HERE, artifacts


def run(*args, **kwargs):
    return subprocess.run(args, check=True, **kwargs)


def probe(root):
    events = run("cargo", "build", "--locked", "--lib", "-p", "bald-layout-dyn-gnu-order",
                 "--message-format=json-render-diagnostics", cwd=HERE.parent,
                 text=True, stdout=subprocess.PIPE)
    names = {"bald_layout_dyn_gnu_order", "bald_layout_types", "bald_input_types",
             "bald_elf_hash", "bald_par"}
    libs, deps = artifacts(names, events=[
        e for e in map(json.loads, events.stdout.splitlines()) if e["reason"] == "compiler-artifact"
    ])
    flags = ["rustc", "--edition=2024", "-Cstrip=debuginfo", *(f"-Ldependency={d}" for d in sorted(deps))]
    for name, lib in libs.items():
        flags.extend(["--extern", f"{name}={lib}"])
    binary = root / "probe"
    run(*flags, HERE / "dyn_export_probe.rs", "-o", binary, cwd=HERE.parent)
    serial, parallel = [
        run(binary, env=dict(os.environ, RAYON_NUM_THREADS=t), stdout=subprocess.PIPE).stdout
        for t in ("1", "4")
    ]
    if serial != parallel:
        raise ValueError("thread-dependent .dynsym permutation")
    (root / "order").write_bytes(serial)


def images(root, linker):
    def assemble(name, body):
        run("as", "--64", "-o", name, "-", cwd=root, input=body, text=True)

    assemble("c.o", """.text
.globl _start
_start: mov mydata(%rip),%rax
ret
.data
.globl normal
normal: .quad 0
""")
    for n in [1, 7, 8, 19, 64, 257]:
        assemble("d.o", """.data
.globl mydata
.type mydata,@object
mydata: .quad 7
.size mydata,8
""" + "".join(f".globl alias{i}\n.set alias{i},mydata\n" for i in range(n)))
        for mode in ["ld.lld", "ld.bfd"]:
            run(linker, "--flavor", mode, "-shared", "--hash-style=both", "-soname", "d.so",
                "-o", "d.so", "d.o", cwd=root)
            for style in ["sysv", "both"]:
                run(linker, "--flavor", mode, f"--hash-style={style}", "--export-dynamic",
                    "-o", f"{mode}-{n}-{style}", "c.o", "d.so", cwd=root)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linker", type=Path, required=True)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        probe(root)
        images(root, args.linker.resolve())
        run("lean", "--run", "DynExportReplay.lean", root, cwd=HERE)


if __name__ == "__main__":
    main()
