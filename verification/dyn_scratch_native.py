"""Exercise the PLT scratch writer and compare the linked images with Lean."""

import argparse
import re
import subprocess
import tempfile
from pathlib import Path

from link_probe import HERE, build_probe
from proof_mir import check


def probe(tmp):
    names = {
        "bald_output_dyn_tables",
        "bald_layout_merge_types",
        "bald_layout_types",
        "bald_elf_types",
        "bald_input_types",
        "bald_address_domains",
    }
    build_probe(HERE / "dyn_scratch_probe.rs", tmp / "probe", names)
    (tmp / "results").write_bytes(subprocess.check_output([tmp / "probe"]))


def links(tmp, linker):
    obj = tmp / "calls.o"
    source = ".text\n.globl thunk\nthunk:\ncall x@PLT\ncall y@PLT\nret\n"
    subprocess.run(["as", "--64", "-o", obj], input=source, text=True, check=True)
    cases = []
    for split in [0, 1]:
        streams = [".plt", ".got.plt", ".rela.plt"] + ([".plt.sec"] if split else [])
        for mask in range(1 << len(streams)):
            sections = []
            for i, name in enumerate(streams):
                kind = "(NOLOAD)" if mask & (1 << i) else ""
                sections.append(f"{name} {kind} : {{ *({name}) }}")
            script = tmp / "script.ld"
            script.write_text("SECTIONS { . = 0x20000; " + " ".join(sections) + " }")
            for marked in [0, 1]:
                path = tmp / f"case-{split}-{mask}-{marked}.so"
                opts = (["-z", "ibtplt"] if split else []) + (["-z", "mark-plt"] if marked else [])
                subprocess.run(
                    [
                        linker,
                        "--flavor",
                        "ld.bfd",
                        "-shared",
                        "-z",
                        "lazy",
                        *opts,
                        "-T",
                        script,
                        "-o",
                        path,
                        obj,
                    ],
                    check=True,
                    stderr=subprocess.PIPE,
                    text=True,
                )
                table = subprocess.check_output(["readelf", "-SW", path], text=True)
                rows = {
                    name: (kind, int(addr, 16), int(off, 16), int(size, 16))
                    for name, kind, addr, off, size in re.findall(
                        r"\]\s+(\.\S+)\s+(\S+)\s+([\da-f]+)\s+([\da-f]+)\s+([\da-f]+)", table
                    )
                }
                for i, name in enumerate(streams):
                    check((rows[name][0] == "NOBITS") == bool(mask & (1 << i)), (path, name))
                    check(rows[name][3] == [48, 40, 48, 32][i], (path, name, rows[name]))
                data = subprocess.check_output(["readelf", "-W", "--dyn-syms", path], text=True)
                symbols = dict(
                    (n, int(i)) for i, n in re.findall(r"^\s*(\d+): .*? UND ([xy])$", data, re.M)
                )
                bases = [
                    rows[n] for n in [".plt", ".plt.sec" if split else ".plt", ".got.plt", ".rela.plt"]
                ]
                args = [split, mask, marked, rows[".dynamic"][1], symbols["x"], symbols["y"]]
                args.extend(b[k] for k in [1, 2] for b in bases)
                cases.append(" ".join(map(str, args)))
    (tmp / "cases").write_text("\n".join(cases) + "\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linker", type=Path, required=True)
    linker = parser.parse_args().linker.resolve()
    with tempfile.TemporaryDirectory() as work:
        tmp = Path(work)
        probe(tmp)
        links(tmp, linker)
        subprocess.run(
            ["lean", "-DwarningAsError=true", "--run", HERE / "DynScratchReplay.lean", tmp], check=True
        )
