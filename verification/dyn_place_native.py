"""Compare native placement decisions and linked images with Lean replay."""
import argparse
from pathlib import Path
import subprocess
import tempfile

from lean_replay import lean_command


def fixtures(linker, work):
    from link_probe import build_probe
    exe = work / "place"
    build_probe(Path(__file__).with_name("dyn_place_probe.rs"), exe, {
        "bald_address_domains", "bald_args_elf", "bald_arithmetic", "bald_layout_builtin_step",
        "bald_layout_merge_types", "bald_output_section_bits",
    })
    with (work / "probe").open("w") as out:
        subprocess.run([exe], stdout=out, check=True)
    script = work / "address.ld"
    script.write_text("""
PHDRS {
  code PT_LOAD FLAGS(5);
  data PT_LOAD FLAGS(6);
  tls PT_TLS FLAGS(4);
}
SECTIONS {
  . = 0x404000;
  .text : AT(0x800000) { *(.text) } :code
  .rodata : { *(.rodata) } :code
  . = 0x411000;
  .tdata : AT(0x901000) { *(.tdata) } :data :tls
  .tbss (NOLOAD) : { *(.tbss) } :data :tls
  .data : { *(.data) } :data
  .bss (NOLOAD) : { *(.bss) } :data
}
""")
    for i, (a, b, c) in enumerate(((8, 32, 64), (16, 16, 128), (64, 64, 256), (32, 32, 32))):
        asm = f"""
.text
.globl _start
.balign 16
_start:
.long x@DTPOFF+1
.space {19+i*301}
.section .rodata,"a"
.balign 32
.space {37+i*4103}
.section .tdata,"awT",@progbits
.balign {a}
.globl x
x: .quad 19
.space {11+i*7}
.section .tbss,"awT",@nobits
.balign {b}
.space {29+i*31}
.data
.balign {c}
.long x@TPOFF-1
.space {37+i*11}
.bss
.balign 128
.space {64+8*i}
"""
        obj = work / f"{i}.o"
        subprocess.run(["as", "--64", "-o", obj], text=True, input=asm, check=True)
        for mode in ("ld.bfd", "ld.lld"):
            for policy, extra in enumerate([[], ["-z", "noseparate-code"],
                                             ["--physical-image-base=0x500000"], ["-T", script]]):
                for relro in (False, True):
                    if relro and policy in (2, 3):
                        continue
                    out = work / f"{mode}-{i}-{policy}-{int(relro)}"
                    subprocess.run([linker, "--flavor", mode, "-static", "-o", out, obj,
                                    "-z", "relro" if relro else "norelro", *extra], check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linker", type=Path, required=True)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as temp:
        fixtures(args.linker.resolve(), Path(temp))
        subprocess.run([*lean_command("DynPlaceReplay"), temp], check=True)
