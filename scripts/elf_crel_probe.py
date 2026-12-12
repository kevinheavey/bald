"""Reject linkers that silently ignore the corpus's LLVM CREL relocations."""

from pathlib import Path
import struct
import subprocess
import tempfile

import elf_probe


def probe_object():
    symbols = bytes(24) + struct.pack("<IBBHQQ", 1, 17, 0, 1, 8, 8)
    return elf_probe.probe_object([
        (b".data", 1, 3, bytes(16), 0, 0, 8, 0),
        (b".crel.data", 0x40000014, 0, bytes([12, 7, 1, 1, 0]), 3, 1, 1, 1),
        (b".symtab", 2, 0, symbols, 4, 1, 8, 24),
        (b".strtab", 3, 0, b"\0target\0", 0, 0, 1, 0),
    ])


def validate_crel_support(binary, env):
    with tempfile.TemporaryDirectory(prefix="bald-crel-probe-") as tmp:
        root = Path(tmp)
        source, output = root / "probe.o", root / "probe"
        source.write_bytes(probe_object())
        result = subprocess.run([str(binary), "-m", "elf_x86_64", "-e", "target",
                                 str(source), "-o", str(output)], env=env,
                                capture_output=True, text=True, timeout=30)
        if result.returncode:
            raise RuntimeError(f"{binary}: CREL capability probe failed: {result.stderr}")
        data = output.read_bytes()
        if data[:6] != b"\x7fELF\x02\x01":
            raise RuntimeError(f"{binary}: CREL probe produced an invalid ELF")
        entry, = struct.unpack_from("<Q", data, 24)
        site = entry - 8
        for offset, address, size in elf_probe.load_segments(data):
            if address <= site and site + 8 <= address + size:
                relocated = struct.unpack_from("<Q", data, offset + site - address)[0]
                if relocated == entry:
                    return {"status": "passed", "relocation": "CREL R_X86_64_64"}
        raise RuntimeError(f"{binary}: CREL relocation was not applied; use a current CREL-capable linker")
