"""Replay x86-64 TLS program headers and offsets from Bald links in Lean."""
import argparse
from pathlib import Path
import subprocess
import tempfile

from proof_mir import ROOT


def native(linker, work):
    code = """
.text
.globl _start
_start:
.long x@DTPOFF+1
.quad x@DTPOFF+2
.data
.quad x@TPOFF-1
.long x@TPOFF+3
.quad x@DTPOFF+4
.long x@DTPOFF-2
"""
    tdata = """
.section .tdata,"awT",@progbits
.balign {align}
.quad 19
.globl x
x: .quad 0x9988
"""
    tbss = """
.section .tbss,"awT",@nobits
.balign {align}
{label}
.zero 23
"""
    files = []
    for i, (init, zero) in enumerate([(0,0), (0,64), (8,0), (1,1), (16,64), (256,8),
                                      (16,4096), (16,128)]):
        source = code if init or zero else ".text\n.globl _start\n_start: nop\n"
        if init:
            source += tdata.format(align=init)
        if zero:
            source += tbss.format(align=zero, label="" if init else ".zero 8\n.globl x\nx:")
        obj = work / "fixture.o"
        subprocess.run(["as", "--64", "-o", obj], text=True, input=source, check=True)
        options = []
        if i == 7:
            script = work / "tls.ld"
            script.write_text("""SECTIONS {
              . = 0x401000;
              .text : { *(.text) }
              . = 0x405010;
              .tdata : { *(.tdata) }
              .tbss : { *(.tbss) }
              .data : { *(.data) }
            }
""")
            options = ["-T", script]
        for mode in ("ld.lld", "ld.bfd"):
            out = work / f"{mode}-{i}"
            subprocess.run([linker, "--flavor", mode, "-static", "-o", out, obj, *options],
                           check=True)
            files.append(out)
    subprocess.run(["lean", "-DwarningAsError=true", "--run", "verification/DynTlsLayoutReplay.lean",
                    *files], cwd=ROOT, check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linker", type=Path, required=True)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        native(args.linker.resolve(), Path(tmp))
