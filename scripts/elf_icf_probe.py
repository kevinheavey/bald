"""Functionally check requested identical-code folding before comparing work."""

from pathlib import Path
import struct
import subprocess
import tempfile

import elf_probe


def probe_object():
    # The entry stores relocated pointers to two identical executable sections.
    # Reading those pointers works even when a linker omits folded symbol aliases.
    strings = b"\0_start\0__bald_icf_probe_a\0__bald_icf_probe_b\0"
    symbols = bytes(24)
    for name, section, size in [(b"_start", 1, 16),
                                (b"__bald_icf_probe_a", 2, 1),
                                (b"__bald_icf_probe_b", 3, 1)]:
        symbols += struct.pack("<IBBHQQ", strings.index(name + b"\0"),
                               18, 0, section, 0, size)
    relocations = (struct.pack("<QQq", 0, (2 << 32) | 1, 0)
                   + struct.pack("<QQq", 8, (3 << 32) | 1, 0))
    return elf_probe.probe_object([
        (b".text.start", 1, 6, bytes(16), 0, 0, 1, 0),
        (b".text.probe_a", 1, 6, b"\xc3", 0, 0, 1, 0),
        (b".text.probe_b", 1, 6, b"\xc3", 0, 0, 1, 0),
        (b".rela.text.start", 4, 0, relocations, 5, 1, 8, 24),
        (b".symtab", 2, 0, symbols, 6, 1, 8, 24),
        (b".strtab", 3, 0, strings, 0, 0, 1, 0),
    ])


def symbol_values(path):
    data = path.read_bytes()
    if data[:6] != b"\x7fELF\x02\x01":
        raise RuntimeError("ICF probe produced an invalid ELF")
    entry, = struct.unpack_from("<Q", data, 24)
    loads = list(elf_probe.load_segments(data))

    def read(address, length):
        for offset, start, size in loads:
            if start <= address and address + length <= start + size:
                return data[offset + address - start:offset + address - start + length]
        raise RuntimeError("ICF probe address is not file-backed")

    a, b = struct.unpack("<QQ", read(entry, 16))
    if not a or not b or read(a, 1) != b"\xc3" or read(b, 1) != b"\xc3":
        raise RuntimeError("ICF probe function relocations were not applied")
    return {"__bald_icf_probe_a": a, "__bald_icf_probe_b": b}


def validate_icf_support(binary, env):
    with tempfile.TemporaryDirectory(prefix="bald-icf-probe-") as temporary:
        root = Path(temporary)
        source, output = root / "probe.o", root / "probe"
        source.write_bytes(probe_object())
        command = [str(binary), "-m", "elf_x86_64", "-e", "_start", "--icf=all",
                   str(source), "-o", str(output)]
        probe_env = dict(env)
        probe_env["BALD_CACHE"] = "0"
        result = subprocess.run(command, env=probe_env, capture_output=True,
                                text=True, timeout=30)
        # Stable receipts are also part of the benchmark's resume contract.
        report = {
            "feature": "--icf=all",
            "command": [argument.replace(str(root), "<probe>") for argument in command],
            "exit_code": result.returncode,
            "stderr": result.stderr.replace(str(root), "<probe>"),
        }
        if result.returncode:
            report.update(status="unsupported", reason="ICF probe link failed")
            return report
        values = symbol_values(output)
        folded = values["__bald_icf_probe_a"] == values["__bald_icf_probe_b"]
        report.update(status="passed" if folded else "unsupported", addresses=values)
        if not folded:
            report["reason"] = "Requested identical executable sections were not folded"
        return report
