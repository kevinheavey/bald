"""Compare native placement decisions and linked images with Lean replay."""
import argparse
from pathlib import Path
import subprocess
import tempfile

from lean_replay import lean_command


def fixtures(linker, work):
    from link_probe import build_probe
    exe = work / "probe"
    build_probe(Path(__file__).with_name("dyn_place_script_probe.rs"), exe, {"bald_script_operators"})
    with (work / "operators").open("w") as out:
        subprocess.run([exe], stdout=out, check=True)
    for i in range(8):
        obj = work / f"{i}.o"
        asm = f"""
.text
.balign 16
.globl _start
_start: .space {37+i*251}
.section .rodata,"a"
.balign 32
.space {9+i*1009}
.data
.balign 64
.space {49+i*31}
.bss
.balign 128
.space {21+i*17}
"""
        subprocess.run(["as", "--64", "-o", obj], check=True, text=True, input=asm)
        for k in range(3):
            script = work / "plan.ld"
            script.write_text(f"""
PHDRS {{
  code PT_LOAD FLAGS(5);
  ro PT_LOAD FLAGS(4);
  rw PT_LOAD FLAGS(6);
}}
SECTIONS {{
  .text ALIGN(0x400000 + SIZEOF_HEADERS + (SIZEOF(.rodata) > 15 ? 4100 : 1),4096) :
    AT(0x800000 + {k+1} * 4096) {{ *(.text) }} :code
  .rodata ALIGN(. + (SIZEOF(.text) % 47) + ALIGNOF(.text) * {k*128+4},4096) :
    AT(LOADADDR(.text) + 0x3000) {{ *(.rodata) }} :ro
  .data ALIGN(ADDR(.rodata) + SIZEOF(.rodata) + MAX(17, {k*3000}),4096) :
    AT(LOADADDR(.rodata) + 0x10000) {{ *(.data) }} :rw
  .bss (NOLOAD) : {{ *(.bss) }} :rw
}}
""")
            for mode in ("ld.bfd", "ld.lld"):
                subprocess.run([linker, "--flavor", mode, "-static", "-z", "norelro", "-T", script,
                                "-o", work / f"{mode}-{i}-{k}", obj], check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linker", type=Path, required=True)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as temp:
        fixtures(args.linker.resolve(), Path(temp))
        subprocess.run([*lean_command("DynPlaceScriptReplay"), temp], check=True)
