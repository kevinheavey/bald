"""Execute a freestanding native DSO loader for the remaining Bald guest ABIs."""
import argparse
import os
import select
from pathlib import Path
import struct
import subprocess
import tempfile
import time

from dyn_portable import build_probe, fixtures

# Each stub writes run()'s twenty target words. Spike has no Linux userspace,
# so it uses the host-target interface instead of a Linux syscall.
ARM = """
.syntax unified
.arm
bl run
mov r1, r0
mov r0, #1
mov r2, #80
mov r7, #4
svc 0
mov r0, #0
mov r7, #1
svc 0
"""
A64 = """
bl run
mov x1,x0
mov x0,#1
mov x2,#160
mov x8,#64
svc 0
mov x0,#0
mov x8,#93
svc 0
"""
PPC = """
.abiversion 2
lis 2,.TOC.@ha
addi 2,2,.TOC.@l
stdu 1,-128(1)
bl run
nop
mr 4,3
li 3,1
li 5,160
li 0,4
sc
li 3,0
li 0,1
sc
"""
SH = """
mov.l 1f,r0
jsr @r0
 nop
mov r0,r5
mov #1,r4
mov #80,r6
mov #4,r3
trapa #0x13
mov #0,r4
mov #1,r3
trapa #0x11
.balign 4
1: .long run
"""
RV = """
call run
mv a1,a0
li a0,1
li a2,80
li a7,64
ecall
li a0,0
li a7,93
ecall
"""
SPIKE = """
/* HTIF arguments and mailboxes use 64-bit target-endian words. */
#if __BYTE_ORDER__ == __ORDER_BIG_ENDIAN__
#define LOW_WORD 4
#else
#define LOW_WORD 0
#endif
.option norelax
la sp,stack_top
call run
la t0,args
#if __riscv_xlen == 64
sd a0,16(t0)
#else
sw a0,16+LOW_WORD(t0)
#endif
la t1,tohost
la t2,fromhost
fence
sw t0,LOW_WORD(t1)
1: lw t3,LOW_WORD(t2)
beqz t3,1b
li t0,1
sw t0,LOW_WORD(t1)
2: j 2b
.data
.balign 64
.globl tohost,fromhost
tohost: .dword 0
fromhost: .dword 0
args: .dword 64,1,0,(__riscv_xlen*REPORT_WORDS/8),0,0,0,0
.bss
.balign 16
.space 65536
stack_top:
"""

# The system emulator loads the 32-bit ELF directly in RAM and starts
# the LA132 at its entry point. Send the report on the virt board UART.
LA = """
la.local $sp,stack_top
bl run
li.w $t0,0x1fe001e0
li.w $t1,(4*REPORT_WORDS)
1: ld.bu $t2, $a0,0
st.b $t2, $t0,0
addi.w $a0,$a0,1
addi.w $t1,$t1,-1
bne $t1,$zero,1b
2: b 2b
.bss
.balign 16
.space 65536
stack_top:
"""

TARGETS = {
    "LoongArch32": ("la132", LA, "--target=loongarch32-linux-gnu -mabi=ilp32s"),
    "Aarch64Be": ("aarch64_be", A64, "--target=aarch64_be-linux-gnu"),
    "ArmBe": ("armeb", ARM, "--target=armeb-linux-gnueabi -march=armv7-a -mfloat-abi=soft"),
    "Ppc64Be": ("ppc64", PPC, "--target=powerpc64-linux-gnu -mabi=elfv2"),
    "Sh4Be": ("sh4eb", SH, "-mb"),
    "Riscv32": ("riscv32", RV, "--target=riscv32-linux-gnu -march=rv32im -mabi=ilp32"),
    "Riscv32Be": ("spike", SPIKE, "-march=rv32im -mabi=ilp32 -mbig-endian -mcmodel=medany"),
    "Riscv64Be": ("spike", SPIKE, "-march=rv64im -mabi=lp64 -mbig-endian -mcmodel=medany"),
}


COMMON = ["-ffreestanding", "-fno-stack-protector", "-fno-pic", "-fno-pie",
          "-fno-strict-aliasing", "-Wall", "-Wextra", "-Werror"]


def tool_env(sysroots):
    env = dict(os.environ)
    env["PATH"] = str(sysroots / "bin") + os.pathsep + env["PATH"]
    libs = [str(sysroots / "lib/x86_64-linux-gnu")]
    if env.get("LD_LIBRARY_PATH"):
        libs.append(env["LD_LIBRARY_PATH"])
    env["LD_LIBRARY_PATH"] = os.pathsep.join(libs)
    return env


def write_report(work, order, width, be, live, count=20):
    if len(live) != count*int(width):
        raise RuntimeError(f"{work.name}/{order} gave an invalid {len(live)}-byte report")
    fields = struct.unpack((">" if int(be) else "<") + str(count) + ("Q" if width == "8" else "I"), live)
    (work / (order + ".live")).write_text(" ".join(map(str, fields)))


def uart(work, sysroots, env, size=80):
    cmd = [sysroots / "bin/qemu-system-loongarch64", "-M", "virt", "-cpu", "la132",
           "-nodefaults", "-display", "none", "-serial", "stdio", "-m", "512",
           "-device", "loader,file=driver,cpu-num=0"]
    out = bytearray()
    with subprocess.Popen(cmd, env=env, cwd=work, stdin=subprocess.DEVNULL,
                          stderr=subprocess.PIPE, stdout=subprocess.PIPE) as proc:
        try:
            deadline = time.monotonic() + 15
            while len(out) < size:
                delay = max(0, deadline-time.monotonic())
                if not select.select([proc.stdout], [], [], delay)[0]:
                    raise TimeoutError("LA132 did not finish its UART report")
                data = os.read(proc.stdout.fileno(), size-len(out))
                if not data:
                    raise RuntimeError(proc.stderr.read().decode())
                out.extend(data)
        finally:
            # No OS exit in this bare-metal program. It parks after output.
            proc.terminate()
            try:
                proc.wait(timeout=5)
            except subprocess.TimeoutExpired:
                proc.kill()
    return out


def execute(work, record, linker, clang, sysroots):
    name, machine, width, be, _, _, _, absolute, *_ = record.split()
    emulator, startup, flags = TARGETS[name]
    env = tool_env(sysroots)
    cc = [clang]
    args = []
    if emulator in ("spike", "sh4eb"):
        triple = "riscv64" if emulator == "spike" else "sh4"
        cc = [sysroots / "bin" / (triple + "-linux-gnu-gcc-14")]
    if name == "ArmBe":
        args = ["--be8"]
    if emulator == "spike":
        args = ["--image-base=0x80000000", "--no-relax"]
        driver = [sysroots / "bin/spike", "--big-endian", "--isa=rv" + str(int(width)*8) + "im",
                  "-m16", "./driver"]
    else:
        driver = [sysroots / "bin" / ("qemu-" + emulator), "./driver"]
    cc.extend(flags.split())
    subprocess.run([*cc, *COMMON, "-Os", "-DMACHINE=" + machine, "-DABSOLUTE=" + absolute,
                    "-c", Path(__file__).with_name("dyn_guest_loader.c").absolute(), "-o", "loader.o"],
                   cwd=work, env=env, check=True)
    for order in ["ab", "ba"]:
        code = "#define REPORT_WORDS 20\n.text\n.globl _start\n_start:\n" + startup + "\n.section .rodata\n"
        for i, obj in enumerate([order, "a", "b", "leaf"]):
            code += f'.balign 8\n.globl file{i}\nfile{i}: .incbin "{obj}.so"\n'
        (work / "start.S").write_text(code)
        subprocess.run([*cc, *COMMON, "-c", "start.S", "-o", "start.o"], cwd=work, env=env, check=True)
        subprocess.run([linker, *args, "-static", "-o", "driver", "start.o", "loader.o"],
                       cwd=work, env=env, check=True)
        if emulator == "la132":
            live = uart(work, sysroots, env)
        else:
            live = subprocess.check_output(driver, cwd=work, env=env, timeout=15)
        write_report(work, order, width, be, live)


def run(root, linker, clang, sysroots):
    probe = root / "abi"
    build_probe(Path(__file__).with_name("dyn_abi_probe.rs"), probe,
                {"bald_elf_arch_dynamic", "bald_elf_types"})
    rows = subprocess.check_output([probe], text=True).splitlines()
    records = [r for r in rows if r.split()[0] in TARGETS]
    if {r.split()[0] for r in records} != TARGETS.keys():
        raise RuntimeError("incomplete guest target list")
    (root / "records").write_text("\n".join(records))
    for style in ("sysv", "gnu", "both"):
        fixtures(linker, root, records, style)
        for record in records:
            execute(root / record.split()[0], record, linker, clang, sysroots)
        subprocess.run(["lean", "-DwarningAsError=true", "--run",
                        "verification/DynPortableLive.lean", root, style, "guest"], check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linker", required=True, type=Path)
    parser.add_argument("--sysroots", required=True, type=Path)
    parser.add_argument("--clang", required=True, type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as directory:
        run(Path(directory), args.linker.resolve(), args.clang.absolute(), args.sysroots.absolute())
