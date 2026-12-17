# /// script
# requires-python = ">=3.10"
# dependencies = ["unicorn==2.1.4"]
# ///
"""Link and emulate isolated functions from pinned MSVC incremental LTCG samples.

See clanker-docs/msvc-ltcg.md for sources. Uses GNU nm. No native execution.
"""
import argparse
import hashlib
import struct
import subprocess
import tempfile
from pathlib import Path

import unicorn as uc
from pe_verify import AMD64, I386, Image, check
from unicorn import x86_const as x86

SAMPLES = {
    "test3.iobj": ("6f14b6a0ed5f3258b3d7023f98d4532dc50f13180718edc93e2d1a0a9ace23ec",
                   AMD64, b"??$_Convert_size@_K_K@std@@YA_K_K@Z"),
    "TicTacToeMFC.iobj": ("ff1e21d31698a729fe45b9424b270c2f7dcfb9c49a2080cfff488e51a7b3d2db",
                          AMD64, b"??$AtlAdd@H@ATL@@YAJPEAHHH@Z"),
    "DarkVoxel2.iobj": ("2ee88d34e1e04e6ef7d7f47ed0abb1698e85fb48a1f903f99bb4a1c0685d089c",
                        I386, b"??$Clamp@H@@YGHHHH@Z"),
}


def coff(machine, symbols, caller=False):
    # One section. The native caller jumps through a REL32 relocation against
    # the second symbol. All unrelated runtime definitions point at inert data.
    strings = bytearray(4)
    records = bytearray()
    for name, section in symbols:
        if len(name) > 8:
            offset = len(strings)
            strings.extend(name + b"\0")
            name = struct.pack("<II", 0, offset)
        records.extend(struct.pack("<8sIhHBB", name, 0, section, 0, 2, 0))
    struct.pack_into("<I", strings, 0, len(strings))
    if caller:
        body, name, flags = b"\xe9" + bytes(4), b".text", 0x60000020
        reloc = struct.pack("<IIH", 1, 1, 4 if machine == AMD64 else 20)
    else:
        body, name, flags, reloc = bytes(16), b".data", 0xc0000040, b""
    start = 20 + 40
    header = struct.pack("<HHIIIHH", machine, 1, 0, start + len(body) + len(reloc), len(symbols), 0, 0)
    section = struct.pack("<8sIIIIIIHHI", name, 0, 0, len(body), start, start + len(body) if caller else 0,
                          0, int(caller), 0, flags)
    return header + section + body + reloc + records + strings


def emulate(image, sample, arg):
    # Only .text and a fresh scratch area are mapped. Any access to a
    # placeholder definition or call out to the absent runtime must fail.
    text = next(s for s in image.sections if s["name"] == ".text")
    start = image.image_base + text["va"]
    cpu = uc.Uc(uc.UC_ARCH_X86, uc.UC_MODE_64 if image.is64 else uc.UC_MODE_32)
    cpu.mem_map(start, (text["raw_size"] + 4095) & ~4095, uc.UC_PROT_READ | uc.UC_PROT_EXEC)
    cpu.mem_write(start, image.data[text["raw_at"]:text["raw_at"] + text["raw_size"]])
    cpu.mem_map(0x80000, 0x10000, uc.UC_PROT_READ | uc.UC_PROT_WRITE)
    stop, dest = 0x82000, 0x81000
    if image.is64:
        cpu.reg_write(x86.UC_X86_REG_RSP, 0x88008)
        cpu.mem_write(0x88008, struct.pack("<Q", stop))
        cpu.reg_write(x86.UC_X86_REG_RCX, dest if sample == "TicTacToeMFC.iobj" else arg)
        cpu.reg_write(x86.UC_X86_REG_RDX, 37)
        cpu.reg_write(x86.UC_X86_REG_R8, arg)
    else:
        # This particular LTCG body takes two registers and one stack argument.
        cpu.reg_write(x86.UC_X86_REG_ESP, 0x88000)
        cpu.reg_write(x86.UC_X86_REG_ECX, arg)
        cpu.reg_write(x86.UC_X86_REG_EDX, 2)
        cpu.mem_write(0x88000, struct.pack("<II", stop, 8))
    cpu.emu_start(image.image_base + image.entry, stop, count=80)
    if cpu.reg_read(x86.UC_X86_REG_RIP if image.is64 else x86.UC_X86_REG_EIP) != stop:
        raise RuntimeError("callee did not return")
    observed = cpu.reg_read(x86.UC_X86_REG_EAX), struct.unpack("<I", cpu.mem_read(dest, 4))[0]
    expected = {"DarkVoxel2.iobj": (min(max(2, arg), 8), 0),
                "TicTacToeMFC.iobj": (0, 37 + arg), "test3.iobj": (arg, 0)}
    if observed != expected[sample]:
        raise AssertionError((sample, arg, observed, expected[sample]))


def verify(bald, sample, work):
    digest, machine, target = SAMPLES[sample.name]
    data = sample.read_bytes()
    if hashlib.sha256(data).hexdigest() != digest:
        raise ValueError(f"unexpected input for {sample.name}")
    (work / "generated.iobj").write_bytes(data)
    output = subprocess.check_output(["nm", "-u", "generated.iobj"], cwd=work)
    missing = sorted({line.split()[-1] for line in output.splitlines() if b" U " in line})
    if target in missing:
        raise ValueError("target must come from the LTCG object")
    entry = b"probe" if machine == AMD64 else b"_probe"
    (work / "caller.obj").write_bytes(coff(machine, [(entry, 1), (target, 0)], caller=True))
    (work / "placeholders.obj").write_bytes(coff(machine, [(name, 1) for name in missing]))
    subprocess.run([bald, "--flavor", "lld-link", "/subsystem:console", "/entry:probe", "/nodefaultlib",
                    "/opt:noref", "/safeseh:no", "/out:test.exe", "generated.iobj",
                    "placeholders.obj", "caller.obj"], cwd=work, check=True)
    path = work / "test.exe"
    problems = check(path)
    if problems != []:
        raise AssertionError((sample, problems))
    image = Image(path.read_bytes())
    for arg in (0, 5, 9, 100):
        emulate(image, sample.name, arg)
    print(f"{sample.name} passed PE checks and 4 calls ({len(missing)} placeholder symbols)")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bald", type=Path, required=True)
    parser.add_argument("samples", type=Path, help="directory with the three pinned .iobj files")
    args = parser.parse_args()
    for name in SAMPLES:
        with tempfile.TemporaryDirectory() as work:
            verify(args.bald.resolve(), args.samples / name, Path(work))


if __name__ == "__main__":
    main()
