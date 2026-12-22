"""Compare PLT fields from production writers and linked files with the Lean formulas."""

import argparse
import re
import subprocess
import tempfile
from pathlib import Path

from dyn_parity import build_probe, fixture

HERE = Path(__file__).resolve().parent


def describe(root, path):
    text = subprocess.check_output(["readelf", "-SW", path], text=True)
    sections = {}
    for line in text.splitlines():
        m = re.match(r"\s*\[\s*\d+\]\s+(\.\S+)\s+\S+\s+(\w+)\s+(\w+)\s+(\w+)", line)
        if m:
            sections[m[1]] = tuple(int(x, 16) for x in m.groups()[1:])
    name = path.parent.name
    code = ".glink" if name.startswith("Ppc") else ".plt"
    table = ".plt" if name.startswith("Ppc") else ".got.plt"
    addr, start, size = sections[code]
    gp = sections.get(table, (0,))[0]
    # Flip a bit in an instruction or displacement (m68k has an embedded literal).
    changed = {
        "X86": 18 if size == 32 else 50,
        "Ppc32": 64,
        "Ppc64": 68,
        "Ppc64Be": 68,
        "Ppc64V1": 84,
        "Arm": 24,
        "ArmBe": 24,
        "M68k": 28,
        "Sparc64": 128,
        "Sh4": 48,
        "Sh4Be": 48,
    }.get(name, 32)
    sec = sections.get(".plt.sec", (0,))[0]
    return f"{path.relative_to(root)} {addr} {size} {sections['.got'][0]} {gp} {sec} {start + changed}"


def replay(root, linker):
    probe = root / "probe"
    build_probe(
        HERE / "dyn_parity_probe.rs", probe, {"bald_elf_arch_dynamic", "bald_elf_types"}
    )
    rows = subprocess.check_output([probe], text=True).splitlines()
    index = []
    for row in rows:
        name = row.split()[0]
        if name == "X86_64":
            continue
        fixture(root, linker, row)
        work = root / name
        index.append(describe(root, work / "exe"))
        if name == "X86":
            for target, options in [
                ("ibt", ["--flavor", "ld.bfd", "-m", "elf_i386", "-z", "ibtplt"]),
                ("ret", ["-z", "retpolineplt"]),
            ]:
                subprocess.run(
                    [
                        linker,
                        *options,
                        "--hash-style=both",
                        "-z",
                        "lazy",
                        "-o",
                        target,
                        "exe.o",
                        "provider.so",
                    ],
                    cwd=work,
                    check=True,
                )
                index.append(describe(root, work / target))
        if name in ("Arm", "ArmBe"):
            extra = ["--be8"] if name == "ArmBe" else []
            subprocess.run(
                [
                    linker,
                    *extra,
                    "--long-plt",
                    "--hash-style=both",
                    "-z",
                    "lazy",
                    "-o",
                    "long",
                    "exe.o",
                    "provider.so",
                ],
                cwd=work,
                check=True,
            )
            index.append(describe(root, work / "long"))
    build_probe(
        HERE / "dyn_plt_arch_probe.rs",
        root / "writer",
        {
            "bald_address_domains",
            "bald_elf_arch_dynamic",
            "bald_elf_ppc64",
            "bald_elf_types",
            "bald_input_types",
            "bald_layout_merge_types",
            "bald_layout_types",
            "bald_output_plt",
            "bald_output_plt_ppc64",
            "bald_output_section_bits",
            "bald_parallel_write",
        },
    )
    (root / "writers").write_bytes(subprocess.check_output([root / "writer"]))
    (root / "index").write_text("\n".join(index))
    subprocess.run(
        [
            "lean",
            "-DwarningAsError=true",
            "--run",
            HERE / "DynPltArchReplay.lean",
            root,
        ],
        check=True,
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linker", type=Path, required=True)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        replay(Path(tmp), args.linker.resolve())
