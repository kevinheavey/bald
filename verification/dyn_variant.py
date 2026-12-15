"""Check GNU TLSDESC routing and scratch writes for x86-64 PLT variants."""
import argparse
import itertools
import json
from pathlib import Path
import subprocess
import tempfile

from dyn_flow_file import LOADER
from dyn_tls_use import build
from link_probe import artifacts, HERE
from relr_encode_mir import ROOT


def assemble(path, name, text):
    subprocess.run(["as", "--64", "-o", name+".o"], cwd=path, check=True, text=True,
                   input=text+'\n.section .note.GNU-stack,"",@progbits\n')


def tls(linker, tmp, stress):
    count = 65 if stress else 17
    samples = [
        [(2, True), (2, True)],
        [(1, False), (4, True), (1, True), (4, True)],
        [(9, True), (7, True), (3, False), (4, False), (7, False),
         (3, True), (4, False), (9, True), (7, True), (5, True)],
        [(i, True) for i in range(count)] + [(i, i % 3 == 0) for i in reversed(range(count))],
    ]
    cases = []
    for i, lazy, jumps in itertools.product(range(len(samples)), [0, 1], [0, 2]):
        folder = tmp / f"tls-{i}-{lazy}-{jumps}"
        folder.mkdir()
        build(linker, folder, "ld.bfd", samples[i], True, lazy, i >= 2)
        if jumps:
            assemble(folder, "api", ".text\n.globl p,q\np: ret\nq: ret")
            assemble(folder, "calls", ".text\ncall p@PLT\ncall q@PLT")
            args = [linker, "--flavor", "ld.bfd", "--hash-style=both", "-shared",
                    "-z", "lazy" if lazy else "now"]
            subprocess.run([*args, "-z", "noexecstack", "-soname", "data.so", "-o", "data.so", "data.o", "api.o"],
                           cwd=folder, check=True)
            subprocess.run([*args, "-soname", "root.so", "-o", "root.so", "root.o", "calls.o",
                            "data.so", "-e", "_start"], cwd=folder, check=True)
            subprocess.run([LOADER, "--library-path", folder, folder/"root.so"], cwd=folder, check=True)
        cases.append(f"{folder.name} {lazy} {jumps}")
    (tmp/"tls").write_text("\n".join(cases)+"\n")


def links(linker, tmp):
    assemble(tmp, "calls", ".text\n.globl thunk\nthunk:\ncall x@PLT\ncall y@PLT\nret")
    for now, mask in itertools.product([0, 1], range(8)):
        sections = []
        for i, name in enumerate([".plt", ".got.plt", ".rela.plt"]):
            kind = "(NOLOAD)" if mask & (1 << i) else ""
            sections.append(f"{name} {kind} : {{ *({name}) }}")
        (tmp/"script.ld").write_text("SECTIONS { . = 0x20000; "+" ".join(sections)+" }")
        subprocess.run([linker, "--flavor", "ld.lld", "-shared", "-z", "retpolineplt", "-z",
                        "now" if now else "lazy", "-T", "script.ld", "-o", f"plt-{now}-{mask}.so",
                        "calls.o"], cwd=tmp, check=True)


def probe(tmp):
    result = subprocess.check_output(["cargo", "build", "--lib", "--locked", "-p",
                                      "bald-output-dyn-tables", "--message-format=json-render-diagnostics"],
                                     cwd=ROOT, text=True)
    events = [x for x in map(json.loads, result.splitlines()) if x["reason"] == "compiler-artifact"]
    names = {"bald_output_dyn_tables", "bald_layout_merge_types", "bald_layout_types",
             "bald_elf_types", "bald_input_types", "bald_address_domains"}
    libs, deps = artifacts(names, events=events)
    args = [f"-Ldependency={d}" for d in sorted(deps)]
    for name, path in sorted(libs.items()):
        args.extend(["--extern", name+"="+path])
    subprocess.run(["rustc", "--edition=2024", *args, HERE/"dyn_variant_probe.rs",
                    "-o", tmp/"probe"], check=True)
    (tmp/"results").write_bytes(subprocess.check_output([tmp/"probe"]))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linker", type=Path, required=True)
    parser.add_argument("--stress", action="store_true", help="expand final TLS case to 65 names")
    args = parser.parse_args()
    linker = args.linker.resolve()
    with tempfile.TemporaryDirectory() as work:
        tmp = Path(work)
        tls(linker, tmp, args.stress)
        links(linker, tmp)
        probe(tmp)
        for replay in ["DynVariantTlsReplay", "DynVariantPltReplay"]:
            extra = ["stress"] if args.stress and replay == "DynVariantTlsReplay" else []
            subprocess.run(["lean", "-DwarningAsError=true", "--run", HERE/(replay+".lean"), tmp, *extra],
                           check=True)
