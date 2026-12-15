"""Replay Bald graphs through cross-built glibc startup loaders."""
import argparse
from pathlib import Path
import subprocess
import tempfile

from dyn_guest import COMMON, TARGETS, tool_env, write_report
from dyn_portable import build_probe, fixtures


SYSTEM = {"ArmBe", "Aarch64Be", "Sh4Be", "Ppc64Be", "Riscv32"}


def execute(work, record, clang, sysroots, rtld):
    name, _, width, be, *_ = record.split()
    emulator, startup, flags = TARGETS[name]
    env = tool_env(sysroots)
    cc = [clang, *flags.split()]
    ld = [clang.with_name("ld.lld")]
    if name == "Sh4Be":
        cc = [sysroots / "bin/sh4-linux-gnu-gcc-14", "-mb"]
        ld = [rtld / "sh4eb-ld"]
    if name == "Riscv32":
        cc = [clang, "--target=riscv32-linux-gnu", "-march=rv32gc", "-mabi=ilp32d"]
    if name == "ArmBe":
        ld.append("--be8")
    subprocess.run([*cc, *COMMON, "-Os", "-DSYSTEM_LOADER", "-c",
                    Path(__file__).with_name("dyn_guest_loader.c").absolute(), "-o", "observer.o"],
                   cwd=work, env=env, check=True)
    (work / "start.S").write_text(".text\n.globl _start\n_start:\n" + startup)
    subprocess.run([*cc, *COMMON, "-c", "start.S", "-o", "start.o"], cwd=work, env=env, check=True)
    for order in ["ab", "ba"]:
        subprocess.run([*ld, "--allow-shlib-undefined", "--no-as-needed", "--dynamic-linker=/ld.so",
                        "-z", "now", "-z", "noexecstack", "-o", "driver", "start.o", "observer.o", order + ".so"],
                       cwd=work, env=env, check=True)
        driver = [sysroots / "bin" / ("qemu-" + emulator), rtld / (name + ".so"),
                  "--library-path", ".", "./driver"]
        live = subprocess.check_output(driver, cwd=work, env={}, timeout=15)
        write_report(work, order, width, be, live)


def run(root, linker, clang, sysroots, rtld):
    probe = root / "abi"
    build_probe(Path(__file__).with_name("dyn_abi_probe.rs"), probe,
                {"bald_elf_arch_dynamic", "bald_elf_types"})
    rows = subprocess.check_output([probe], text=True).splitlines()
    records = [r for r in rows if r.split()[0] in SYSTEM]
    if {r.split()[0] for r in records} != SYSTEM:
        raise RuntimeError("incomplete system target list")
    (root / "records").write_text("\n".join(records))
    obj = root / "rv32.o"
    subprocess.run([clang, "--target=riscv32-linux-gnu", "-march=rv32gc", "-mabi=ilp32d",
                    "-x", "c", "-c", "-", "-o", obj], input=b"", check=True)
    for style in ("sysv", "gnu", "both"):
        fixtures(linker, root, records, style, {"Riscv32": [obj]})
        for record in records:
            execute(root / record.split()[0], record, clang, sysroots, rtld)
        subprocess.run(["lean", "-DwarningAsError=true", "--run",
                        "verification/DynPortableLive.lean", root, style, "rtld"], check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linker", required=True, type=Path)
    parser.add_argument("--sysroots", required=True, type=Path)
    parser.add_argument("--clang", required=True, type=Path)
    parser.add_argument("--rtld", required=True, type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as directory:
        run(Path(directory), args.linker.resolve(), args.clang.absolute(),
            args.sysroots.absolute(), args.rtld.absolute())
