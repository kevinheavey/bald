"""Execution helpers for the self-contained ELF, Mach-O and PE test fixtures."""

from dataclasses import asdict
import json
from pathlib import Path
import struct
import subprocess
import sys

import unicorn as uc
from unicorn import arm64_const as a64, riscv_const as rv, x86_const as x86

from script_support import load_script


def defined_symbols(path, nm):
    result = subprocess.run([nm, "--defined-only", path], capture_output=True, text=True, timeout=120)
    if result.returncode:
        raise RuntimeError(f"symbol lookup failed ({result.returncode}): {result.stderr}")
    return result.stdout


def native_run(path, kind, architecture, nm, *, entry_symbol="_entry", reject_os=False):
    """Run our CRT-free entry in Unicorn. No OS, libraries or dyld required.

    This deliberately covers only self-contained arithmetic/data/call fixtures;
    it is not a general ELF/Mach-O loader or a native platform acceptance test.
    """
    configurations = {
        "x86_64": (uc.UC_ARCH_X86, uc.UC_MODE_64, x86.UC_X86_REG_RSP,
                   x86.UC_X86_REG_RAX, x86.UC_X86_REG_RIP, None),
        "i386": (uc.UC_ARCH_X86, uc.UC_MODE_32, x86.UC_X86_REG_ESP,
                 x86.UC_X86_REG_EAX, x86.UC_X86_REG_EIP, None),
        "arm64": (uc.UC_ARCH_ARM64, uc.UC_MODE_ARM, a64.UC_ARM64_REG_SP,
                  a64.UC_ARM64_REG_X0, a64.UC_ARM64_REG_PC, a64.UC_ARM64_REG_LR),
        "riscv64": (uc.UC_ARCH_RISCV, uc.UC_MODE_RISCV64, rv.UC_RISCV_REG_SP,
                    rv.UC_RISCV_REG_A0, rv.UC_RISCV_REG_PC, rv.UC_RISCV_REG_RA),
    }
    if architecture not in configurations:
        return None
    arch, mode, sp, ret, pc, lr = configurations[architecture]
    machine = uc.Uc(arch, mode)
    if reject_os:
        def no_os_service(*_):
            raise RuntimeError("OS services and traps are not emulated")
        machine.hook_add(uc.UC_HOOK_INTR, no_os_service)
        if architecture in ("x86_64", "i386"):
            for instruction in (x86.UC_X86_INS_SYSCALL, x86.UC_X86_INS_SYSENTER):
                machine.hook_add(uc.UC_HOOK_INSN, no_os_service, None, 1, 0, instruction)
    data = path.read_bytes()
    segments = []
    if kind == "elf":
        wide = data[4] == 2
        endian = "<" if data[5] == 1 else ">"
        if wide:
            entry, phoff = struct.unpack_from(endian + "QQ", data, 24)
            size, count = struct.unpack_from(endian + "HH", data, 54)
        else:
            entry, phoff = struct.unpack_from(endian + "II", data, 24)
            size, count = struct.unpack_from(endian + "HH", data, 42)
        for i in range(count):
            at = phoff + i * size
            if struct.unpack_from(endian + "I", data, at)[0] != 1:
                continue
            if wide:
                offset, address, _, filesz, memsz = struct.unpack_from(endian + "QQQQQ", data, at + 8)
            else:
                offset, address, _, filesz, memsz = struct.unpack_from(endian + "IIIII", data, at + 4)
            segments.append((address, memsz, data[offset:offset + filesz]))
    else:
        at = 32
        for _ in range(struct.unpack_from("<I", data, 16)[0]):
            command, size = struct.unpack_from("<II", data, at)
            if command == 0x19:
                address, memsz, offset, filesz = struct.unpack_from("<QQQQ", data, at + 24)
                if memsz:
                    segments.append((address, memsz, data[offset:offset + filesz]))
            at += size
        symbols = defined_symbols(path, nm)
        entry = int(next(line.split()[0] for line in symbols.splitlines()
                         if line.split()[-1] == entry_symbol), 16)
    ranges = []
    for address, size, _ in sorted(segments):
        low, high = address & ~4095, (address + size + 4095) & ~4095
        if ranges and low <= ranges[-1][1]:
            ranges[-1] = (ranges[-1][0], max(high, ranges[-1][1]))
        else:
            ranges.append((low, high))
    for low, high in ranges:
        if high > low:
            machine.mem_map(low, high - low)
    for address, size, payload in segments:
        if payload:
            machine.mem_write(address, payload)
    stack, stop = 0x50000000, 0x70000000
    machine.mem_map(stack, 0x100000)
    machine.mem_map(stop, 4096)
    top = stack + 0x100000 - 0x1008
    machine.reg_write(sp, top)
    if lr:
        machine.reg_write(lr, stop)
    else:
        machine.mem_write(top, stop.to_bytes(4 if architecture == "i386" else 8, "little"))
    machine.emu_start(entry, stop, count=1_000_000)
    if machine.reg_read(pc) != stop:
        raise RuntimeError("fixture exhausted instruction budget")
    return machine.reg_read(ret) & 0xFFFFFFFF



def run_pair(kind, architecture, nm, paths):
    if kind == "pe":
        emulator = load_script("pe-emulate.py", "fallback_pe_emulate")

        def run(path):
            results = [asdict(emulator.run(path, relocate=relocate)) for relocate in (False, True)]
            if any(result["fault"] for result in results):
                raise RuntimeError(f"PE emulator fault: {results}")
            return results
    else:
        def run(path):
            return native_run(path, kind, architecture, nm)

    return [run(Path(path)) for path in paths]


if __name__ == "__main__":
    kind, architecture, nm, actual, scratch = sys.argv[1:]
    try:
        print(json.dumps({"results": run_pair(kind, architecture, nm, [actual, scratch])}))
    except (RuntimeError, subprocess.TimeoutExpired, uc.UcError) as error:
        print(json.dumps({"error": str(error)}))
