"""Run real TLS, IFUNC, COPY, PLT and lifecycle code on bare-metal Bald targets."""
import argparse
from pathlib import Path
import subprocess
import tempfile

from dyn_guest import COMMON, TARGETS, tool_env, uart, write_report
from link_probe import build_probe

# glibc 2.41 does not dispatch TLSDESC on either RISC-V width.
GUESTS = {"Riscv32", "Riscv64", "Riscv32Be", "Riscv64Be", "LoongArch32"}


def execute(work, record, linker, clang, sysroots, style):
    name, machine, width, be, *_ = record.split()
    work.mkdir(exist_ok=True)
    if name.startswith("Riscv"):
        emulator, startup, flags = TARGETS["Riscv" + str(int(width)*8) + "Be"]
        if be == "0":
            flags = flags.replace("-mbig-endian", "-mlittle-endian")
    else:
        emulator, startup, flags = TARGETS[name]
    env = tool_env(sysroots)
    args = []
    if emulator == "spike":
        cc = [sysroots / "bin/riscv64-linux-gnu-gcc-14"]
        base = "0x80600000"
        args = ["--image-base=0x80000000"]
        flags = flags.replace("im ", "im_zifencei ")
        gate = "ld a0,8(a0)\njr t0" if width == "8" else "lw a0,4(a0)\njr t0"
    else:
        cc = [clang]
        base = "0x500000"
        gate = "ld.w $a0,$a0,4\nret"
    cc.extend(flags.split())

    def build(cmd):
        subprocess.run(cmd, cwd=work, env=env, check=True)

    src = Path(__file__).with_suffix(".S").absolute()
    build([*cc, "-fno-pic", "-fno-pie", "-c", src, "-o", "main.o"])
    build([*cc, "-fPIC", "-DPROVIDER", "-c", src, "-o", "dso.o"])
    (work / "versions").write_text(
        "PARITY { global: item; thread; choose; hook; dynamic_pair; descriptor; };\n")
    ld = [linker, "--no-relax", "--hash-style=" + style]
    build([*ld, "-shared", "-soname", "provider.so", "--version-script", "versions",
           "-o", "provider.so", "dso.o"])
    build([*ld, "--image-base=" + base, "-z", "lazy", "-o", "exe", "main.o", "provider.so"])
    build([*cc, *COMMON, "-Os", "-DMACHINE=" + machine, "-DEXE_BASE=" + base,
           "-c", src.with_suffix(".c"), "-o", "loader.o"])
    for i, mode in enumerate(("lazy", "now", "nocache")):
        code = f"""
#define REPORT_WORDS 40
.text
.globl _start
_start:
{startup}
.text
.globl tls_gate
tls_gate:
{gate}
.section .rodata
.globl policy,exe,dso
.balign 4
policy: .long {i}
.balign 8
exe: .incbin "exe"
.balign 8
dso: .incbin "provider.so"
"""
        (work / "start.S").write_text(code)
        build([*cc, *COMMON, "-c", "start.S", "-o", "start.o"])
        build([linker, *args, "--no-relax", "-static", "-o", "driver", "start.o", "loader.o"])
        if emulator == "spike":
            endian = ["--big-endian"] if be == "1" else []
            driver = [sysroots / "bin/spike", *endian,
                      "--isa=rv" + str(int(width)*8) + "im_zifencei", "-m16", "./driver"]
            live = subprocess.check_output(driver, cwd=work, env=env, timeout=15)
        else:
            live = uart(work, sysroots, env, 160)
        write_report(work, mode, width, be, live, count=40)


def run(root, linker, clang, sysroots):
    probe = root / "probe"
    build_probe(Path(__file__).with_name("dyn_parity_probe.rs"), probe,
                {"bald_elf_arch_dynamic", "bald_elf_types"})
    rows = subprocess.check_output([probe], text=True).splitlines()
    records = [r for r in rows if r.split()[0] in GUESTS]
    if {r.split()[0] for r in records} != GUESTS:
        raise RuntimeError("incomplete mixed guest list")
    (root / "records").write_text("\n".join(records))
    for style in ("sysv", "gnu", "both"):
        for record in records:
            execute(root / record.split()[0], record, linker, clang, sysroots, style)
        subprocess.run(["lean", "-DwarningAsError=true", "--run",
                        "verification/DynGuestMixed.lean", root, style], check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linker", required=True, type=Path)
    parser.add_argument("--sysroots", required=True, type=Path)
    parser.add_argument("--clang", required=True, type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as directory:
        run(Path(directory), args.linker.resolve(), args.clang.absolute(), args.sysroots.absolute())
