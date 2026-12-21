"""Read real stack snapshots through loaded x86-64 call-frame rules."""

import argparse
from contextlib import chdir
from pathlib import Path
import shutil
import struct
import subprocess
import tempfile

from link_reference_frame_audit import audit, without_sections
from link_reference_tools import assemble, at, require, run, symbols


PROBE = r"""
    # Record PC, SP, BP, r13, the caller's SP, and two saved words.
    # Using the red zone keeps the stack unchanged throughout the write.
    .macro snapshot
    .Lsample\@:
        lea .Lsample\@(%rip),%rax
        mov %rax,-56(%rsp)
        mov %rsp,-48(%rsp)
        mov %rbp,-40(%rsp)
        mov %r13,-32(%rsp)
        mov %r12,-24(%rsp)
        mov -8(%r12),%rax
        mov %rax,-16(%rsp)
        mov -16(%r12),%rax
        mov %rax,-8(%rsp)
        mov $1,%eax
        mov $1,%edi
        lea -56(%rsp),%rsi
        mov $56,%edx
        syscall
    .endm

    .globl _start, saved, resume
_start:
    mov %rsp,%r12
    mov $0x2ff1,%ebp
    xor %r13d,%r13d
    call saved
resume:
    xor %edi,%edi
    mov $60,%eax
    syscall

    .section .text.saved,"ax",@progbits
saved:
    .cfi_startproc
    nop
    .cfi_same_value %rbp
    snapshot
    push %rbp
    .cfi_def_cfa_offset 16
    .cfi_offset %rbp,-16
    snapshot
    mov %rsp,%rbp
    .cfi_def_cfa_register %rbp
    sub $144,%rsp
    snapshot
    .cfi_remember_state
    mov 8(%rbp),%r13
    .cfi_register %rip,%r13
    .cfi_def_cfa %rsp,160
    snapshot
    xor %r13d,%r13d
    .cfi_restore_state
    snapshot
    leave
    .cfi_def_cfa %rsp,8
    .cfi_same_value %rbp
    snapshot
    ret
    .cfi_endproc
"""


def fde(data):
    count, = struct.unpack_from("<H", data, 56)
    [hdr] = [h for h in struct.iter_unpack("<II6Q", data[64:64+56*count]) if h[0] == 0x6474e550]
    delta, = struct.unpack_from("<i", data, hdr[2]+16)
    return at(data, hdr[3]+delta)


# Equivalent factored offsets, a signed LEB operand and a two-byte
# location advance. GAS normally emits the unsigned offset forms.
FACTORED = (PROBE.replace("    push %rbp", "    .fill 300,1,0x90\n    push %rbp")
            .replace(".cfi_def_cfa_offset 16", ".cfi_escape 0x13,0x7e")
            .replace(".cfi_offset %rbp,-16", ".cfi_escape 0x11,6,2")
            .replace(".cfi_def_cfa %rsp,160", ".cfi_escape 0x12,7,0x6c"))


def snapshots(ref, replay, tool, i, inputs, factored):
    out = Path(f"stack-{i}")
    run(tool, "-o", out, *([] if tool == ref else ["-static"]), *inputs)
    audit(ref, out, inputs)
    data = without_sections(out.read_bytes())
    Path("mapped").write_bytes(data)
    trace = subprocess.check_output([out.resolve()], timeout=10)
    samples = list(struct.iter_unpack("<7Q", trace))
    require([s[4]-s[1] for s in samples] == [8, 16, 160, 160, 160, 8], "wrong stack snapshots")
    ip = symbols(out)["resume"][0]
    require(all(s[5] == ip for s in samples) and samples[3][3] == ip, "wrong return address")
    Path("trace").write_bytes(trace)
    run(replay, "mapped", "trace")

    # Mismatches only at the third snapshot using the frame pointer,
    # the fourth using a register return address, or after restoration.
    for row, reg in [(2, 2), (3, 3), (4, 2), (5, 1)]:
        bad = bytearray(trace)
        bad[row*56+reg*8] ^= 2
        Path("wrong").write_bytes(bad)
        run(replay, "mapped", "wrong", failure="wrong caller")

    # Damage the actual FDE without changing any header, key or PC.
    off = fde(data)
    if factored:
        require(data[off+20] == 3 and b"\x12\x07\x6c" in data[off+17:], "expected factored rules")
        return
    n, = struct.unpack_from("<I", data, off)
    pos = data.index(b"\x0c\x07\xa0\x01", off+17, off+4+n)
    for change, error in [(b"\x0c\x07\xa8\x01", "wrong caller"), (b"\x0b\x0b\0\0", "no CFA rule"),
                          (b"\x03\xff\xff\0", "no CFA rule")]:
        bad = bytearray(data)
        bad[pos:pos+4] = change
        Path("broken").write_bytes(bad)
        run(replay, "broken", "trace", failure=error)
        run(ref, "--audit-stripped", "broken", *inputs, failure="wrong live frames")


def padding(ref):
    # The same four trailing zeros can be padding, or include the last
    # operand of DW_CFA_def_cfa_register. Unsupported expressions are
    # accepted unchanged but cannot justify removing any bytes.
    for i, ops in enumerate(["8,6", "0x41,0x42,0x0d,0", "0x0f,1,0x30"]):
        obj = assemble(f"tail-{i}", f"""
            .globl _start
            _start:
                .cfi_startproc
                .cfi_escape {ops}
                mov $60,%eax
                xor %edi,%edi
                syscall
                .cfi_endproc
        """)
        out = Path(f"tail-{i}")
        args = ["--eh-frame-hdr", obj]
        run(ref, "-o", out, *args)
        audit(ref, out, args)
        data = bytearray(without_sections(out.read_bytes()))
        off = fde(data)
        require(struct.unpack_from("<I", data, off)[0] == 20 and data[off+20:off+24] == bytes(4),
                "expected 24-byte FDE with zero tail")
        struct.pack_into("<I", data, off, 16)
        Path("short").write_bytes(data)
        run(ref, "--audit-stripped", "short", *args, failure="wrong live frames" if i else None)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("ref", type=Path)
    parser.add_argument("--bald", type=Path)
    args = parser.parse_args()
    ref = args.ref.resolve()
    replay = ref.with_name("LinkCfaReplay")
    tools = [ref, "ld.bfd"] + ([args.bald.resolve()] if args.bald else [])
    if shutil.which("ld.lld"):
        tools.append("ld.lld")
    with tempfile.TemporaryDirectory() as root, chdir(root):
        for factored, source in enumerate([PROBE, FACTORED]):
            obj = assemble("probe", source)
            for i, tool in enumerate(tools):
                inputs = ["--gc-sections", "--eh-frame-hdr", obj]
                snapshots(ref, replay, tool, f"{factored}-{i}", inputs, factored)
        padding(ref)
    print(f"Checked {12*len(tools)} native stack snapshots and CFA padding boundaries")


if __name__ == "__main__":
    main()
