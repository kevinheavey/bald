"""Check the MEMORY walk, overlays, declared PHDRS and their ELF bytes."""
import argparse
import json
from pathlib import Path
import subprocess
import tempfile

from link_probe import HERE, artifacts
from proof_mir import emit_mir


def run(args, root):
    subprocess.run(["lean", "-DwarningAsError=true", "--run", HERE / "DynRegionReplay.lean",
                    args, root], check=True)


def check(tmp):
    regions = "bald-layout-script-regions"
    emit_mir(regions, tmp / "region.mir")
    result = subprocess.run(["cargo", "build", "--locked", "--lib", "-p", regions,
                             "-p", "bald-layout-script-output", "--message-format=json-render-diagnostics"],
                            check=True, text=True, stdout=subprocess.PIPE)
    events = [e for e in map(json.loads, result.stdout.splitlines()) if e["reason"] == "compiler-artifact"]
    libs, deps = artifacts({"bald_script_symbol_types", "bald_layout_script_output",
                            "bald_address_domains", "bald_layout_script_regions"}, events=events)
    flags = [f"-Ldependency={d}" for d in sorted(deps)]
    flags.extend(f"--extern={name}={p}" for name, p in libs.items())
    subprocess.run(["rustc", "--edition=2024", *flags, HERE / "dyn_region_probe.rs",
                    "-o", tmp / "probe"], check=True)
    with (tmp / "expected").open("w") as output:
        subprocess.run([tmp / "probe"], stdout=output, check=True)
    run("check", tmp)


def build(linker, tmp):
    lines = []
    failures = 0
    for i in range(24):
        extra = 1 + i % 3
        tail = [f".bank{j}" for j in range(2+i % 4)]
        asm = ".section .text,\"ax\"\n.globl _start\n_start: .zero %d\n" % (16 * (i % 5+1))
        asm += '.section .q,"aw"\n.balign 16\n.zero %d\n' % (12+i)
        asm += '.section .r,"aw"\n.zero %d\n' % (21+i)
        asm += '.section .b,"aw",@nobits\n.zero %d\n' % (16+i)
        for j, n in enumerate(tail):
            asm += f'.section {n},"aw"\n.zero {9+(7*j+i*5)%19}\n'
        asm += '.section .t,"aw"\n.zero 4\n'
        obj = f"{i}.o"
        subprocess.run(["as", "--64", "-o", obj], cwd=tmp, text=True, input=asm, check=True)
        base = 0x4000 + i * 0x10000
        custom = " ".join(f"extra{j} {0x60000001+j} FLAGS({j+4});" for j in range(extra))
        labels = " ".join(f":extra{j}" for j in range(extra))
        rom = "" if i % 4 == 1 else "> ROM"
        parts = " ".join(f"{n} {{ *({n}) }}" for n in tail)
        script = f"""MEMORY {{ ROM (rx) : ORIGIN = {base}, LENGTH = 4096
    RAM (w) : ORIGIN = {base+16384}, LENGTH = 4096 }}
PHDRS {{ hdr PT_PHDR PHDRS; rom PT_LOAD FILEHDR PHDRS FLAGS(5);
  rw PT_LOAD FLAGS(6); {custom} ov PT_LOAD FLAGS(6); tail PT_LOAD FLAGS(6); }}
SECTIONS {{
.text : {{ *(.text) }} {rom} :rom
.q : {{ *(.q) }} > RAM AT> ROM :rw {labels}
.r : {{ *(.r) }} > RAM AT> ROM
.b (NOLOAD) : {{ *(.b) }} > RAM AT> ROM :rw
OVERLAY : AT({base+8192}) {{ {parts} }} > RAM :ov
.t : AT({base+12288}) {{ *(.t) }} > RAM :tail
/DISCARD/ : {{ *(.bss) *(.data) }}
}}
"""
        if i % 3 == 1:
            script = script.replace(f"ORIGIN = {base+16384}", "ORIGIN = ORIGIN(ROM) + 4 * LENGTH(ROM)")
            script = script.replace("LENGTH = 4096", "LENGTH = MIN(8K, 1 << 12)")
        if i % 3 == 2:
            script = script.replace("PHDRS {", 'REGION_ALIAS("FLASH", ROM);\nPHDRS {', 1)
            script = script.replace("SECTIONS {", 'REGION_ALIAS("WORK", RAM);\nSECTIONS {')
            script = script.replace("> RAM AT> ROM", "> WORK AT> FLASH", 1)
        desc = f"{i}.ld"
        (tmp / desc).write_text(script)
        for mode in ["ld.bfd", "ld.lld"]:
            name = f"{mode}{i}"
            args = [linker, "--flavor", mode, "-T"]
            subprocess.run([*args, desc, obj, "-o", name], cwd=tmp, check=True)
            lines.append(f"{mode} {desc} {obj} {name}")
            if i % 6 == 0:
                for old, new, text in [("LENGTH = 4096", "LENGTH = 2", "region"),
                                       (":tail", ":missing", "missing")]:
                    (tmp / "bad.ld").write_text(script.replace(old, new))
                    bad = subprocess.run([*args, "bad.ld", obj, "-o", "bad"], cwd=tmp, text=True,
                                         stderr=subprocess.PIPE)
                    if bad.returncode == 0 or text not in bad.stderr:
                        raise ValueError(f"expected {text} rejection, saw {bad.stderr}")
                    failures += 1
    (tmp / "manifest").write_text("\n".join(lines)+"\n")
    print(f"MEMORY and PHDRS rejected {failures} invalid scripts")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--check", action="store_true")
    mode.add_argument("--linker", type=Path)
    with tempfile.TemporaryDirectory() as work:
        args = parser.parse_args()
        if args.check:
            check(Path(work))
        else:
            build(args.linker.resolve(), Path(work))
            run("images", Path(work))
