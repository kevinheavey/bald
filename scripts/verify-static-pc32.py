"""Exhaust the static two-object x86-64 link family in clanker-docs/static-pc32.md."""

import argparse
from dataclasses import dataclass
from itertools import product
import json
from pathlib import Path
import struct
import subprocess
import tempfile

from elf_facts import Elf
from elf_verify import Checker


NAMES = ("alpha", "beta")
LAYOUTS = (None, (0x401000, 0x405000), (0x408000, 0x402000))
LEA = bytes.fromhex("48 8d 3d")
EXIT = bytes.fromhex("b8 3c 00 00 00 0f 05")
COLD_FLAGS = ("--no-incremental", "--no-fork", "--threads=1", "-static", "-e", "_start")


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def section(elf, name):
    entries = [s for s in elf.sections if s["name"] == name]
    require(len(entries) == 1, f"expected one {name} section, got {len(entries)}")
    return entries[0]


def assemble(work, source):
    path = work / "template.o"
    subprocess.run(["as", "--64", "-o", path], input=source, text=True, check=True)
    return path.read_bytes()


def reference(work, nops, target):
    data = bytearray(assemble(work, f"""
        .text
        .globl _start
        .type _start,@function
    _start:
        .fill {nops}, 1, 0x90
        lea {target}(%rip), %rdi
        mov $60, %eax
        syscall
        .size _start, .-_start
        .section .note.GNU-stack,"",@progbits
    """))
    elf = Elf(data)
    text = section(elf, ".text")
    rela = section(elf, ".rela.text")
    require(rela["size"] == rela["entsize"] == 24 and rela["info"] == text["idx"], "unexpected assembler RELA table")
    offset, info, addend = elf.u("QQq", rela["offset"])
    sym = elf.symbols(elf.sections[rela["link"]])[info >> 32]
    require((offset, info & 0xffffffff, addend) == (nops + len(LEA), 2, -4), "unexpected assembler relocation")
    require((sym["name"], sym["bind"], sym["shndx"]) == (target, 1, 0), "expected an external reference")
    # With SHT_RELA the existing bytes in the field are not the addend.
    struct.pack_into("<I", data, text["offset"] + offset, 0x12345678)
    return data, rela["offset"] + 16


def definitions(work, first):
    objects = []
    for name in (first, next(n for n in NAMES if n != first)):
        objects.append(f"""
            .globl {name}
            .type {name},@object
        {name}: .byte {0x19 if name == "alpha" else 0x74}
            .size {name}, .-{name}
        """)
    return assemble(work, """
        .text
        .p2align 3
        .globl helper
        .type helper,@function
    helper: ret
        .size helper, .-helper
        .data
        .p2align 4
        .byte 0xab
    """ + "".join(objects) + '\n.section .note.GNU-stack,"",@progbits\n')


@dataclass(frozen=True)
class Shape:
    nops: int
    target: str
    first: str
    ref_first: bool

    @property
    def entry_size(self):
        return self.nops + len(LEA) + 4 + len(EXIT)

    @property
    def entry_offset(self):
        return 0 if self.ref_first else 1  # helper is a one-byte RET

    @property
    def helper_offset(self):
        return (self.entry_size + 7) // 8 * 8 if self.ref_first else 0

    def data_offset(self, name):
        return 1 if name == self.first else 2

    def delta(self, text, data):
        symbol = data + self.data_offset(self.target)
        place = text + self.entry_offset + self.nops + len(LEA)
        return symbol - place


def cases(shape, layout):
    for addend in range(-128, 128):
        yield addend, True
    if layout is not None:
        # The requested VMAs predict overflow even if no output is produced.
        delta = shape.delta(*layout)
        for displacement in (-(1 << 31) - 1, -(1 << 31), (1 << 31) - 1, 1 << 31):
            yield displacement - delta, -(1 << 31) <= displacement < (1 << 31)
        yield -(1 << 63), False
        yield (1 << 63) - 1, False


def check_image(path, shape, layout, addend):
    elf = Elf(path.read_bytes())
    require((elf.is64, elf.e, elf.type, elf.machine) == (True, "<", 2, 62), "expected a static x86-64 ET_EXEC")
    require(all(p["type"] not in (2, 3) for p in elf.segments), "unexpected PT_DYNAMIC or PT_INTERP")
    checks = Checker(elf)
    checks.structure()
    checks.segments()
    checks.symbols()
    require(not checks.problems, checks.problems)

    text, data = section(elf, ".text"), section(elf, ".data")
    require((text["type"], text["flags"], data["type"], data["flags"]) == (1, 6, 1, 3), "wrong section type or flags")
    require(layout is None or (text["addr"], data["addr"]) == layout, "requested VMAs were not honored")
    require(text["addr"] % 8 == data["addr"] % 16 == 0, "input alignment lost")
    loads = [p for p in elf.segments if p["type"] == 1 and p["memsz"]]
    last_page_end = 0
    for p in loads:
        end = p["vaddr"] + p["memsz"]
        require((p["offset"] - p["vaddr"]) % 4096 == 0 and end <= 1 << 64, "invalid load geometry")
        require(p["vaddr"] // 4096 >= last_page_end, "load mappings overlap at page granularity")
        last_page_end = (end + 4095) // 4096
    for s, flags in ((text, 5), (data, 6)):
        load = checks.load_of(s)
        require(load is not None and load["flags"] == flags, f"wrong load permissions for {s['name']}")

    entry = text["addr"] + shape.entry_offset
    expected_symbols = {
        "_start": (text["idx"], entry, shape.entry_size, 2),
        "helper": (text["idx"], text["addr"] + shape.helper_offset, 1, 2),
        **{n: (data["idx"], data["addr"] + shape.data_offset(n), 1, 1) for n in NAMES},
    }
    table = elf.symbols(section(elf, ".symtab"))
    for name, expected in expected_symbols.items():
        matches = [s for s in table if s["name"] == name]
        require(len(matches) == 1 and matches[0]["bind"] == 1, f"missing or ambiguous global {name}")
        require(tuple(matches[0][k] for k in ("shndx", "value", "size", "type")) == expected, f"wrong definition of {name}")

    require(elf.entry == entry, "wrong ELF entry point")
    expected_data = bytes((0xab, 0x19, 0x74)) if shape.first == "alpha" else bytes((0xab, 0x74, 0x19))
    require(elf.body(data) == expected_data, "wrong definition payload")
    code = elf.body(text)
    require(len(code) == max(shape.entry_offset + shape.entry_size, shape.helper_offset + 1), "wrong text extent")
    require(code[shape.helper_offset] == 0xc3, "wrong helper payload")
    displacement = shape.delta(text["addr"], data["addr"]) + addend
    expected_code = b"\x90" * shape.nops + LEA + struct.pack("<i", displacement) + EXIT
    require(code[shape.entry_offset:shape.entry_offset + shape.entry_size] == expected_code,
            f"wrong entry code or PC32 field (expected displacement {displacement})")
    return (data["addr"] + shape.data_offset(shape.target) + addend + 4) & 255


def check_case(linker, work, shape, layout, addend, fits, ref, defs):
    (work / "ref.o").write_bytes(ref)
    (work / "defs.o").write_bytes(defs)
    args = [linker, *COLD_FLAGS]
    if layout is not None:
        args.extend((f"-Ttext={layout[0]:#x}", f"-Tdata={layout[1]:#x}"))
    files = ("ref.o", "defs.o") if shape.ref_first else ("defs.o", "ref.o")
    run = subprocess.run([*args, "-o", "image", *files], cwd=work, env={"LC_ALL": "C"}, capture_output=True, text=True)
    image = work / "image"
    if not fits:
        require(run.returncode > 0 and "R_X86_64_PC32" in run.stderr and shape.target in run.stderr
                and "out of range" in run.stderr and not image.exists(), f"expected PC32 overflow, got {run.stderr!r}")
        return
    require(run.returncode == 0, run.stderr)
    expected_exit = check_image(image, shape, layout, addend)
    actual_exit = subprocess.run([image], timeout=5).returncode
    require(actual_exit == expected_exit, f"Linux returned {actual_exit}, expected {expected_exit}")


def verified_build():
    root = Path(__file__).resolve().parents[1]
    subprocess.run(["cargo", "kani", "--tests", "-p", "bald-output-apply-util", "--exact",
                    "--harness", "pc32_represents_target_exactly"], cwd=root, check=True)
    build = subprocess.run(["cargo", "build", "--locked", "--no-default-features", "-p", "bald-elf",
                            "--message-format=json-render-diagnostics"], cwd=root, stdout=subprocess.PIPE,
                           text=True, check=True)
    for line in build.stdout.splitlines():
        artifact = json.loads(line)
        if (artifact["reason"] == "compiler-artifact" and artifact["target"]["name"] == "bald-elf"
                and artifact.get("executable")):
            return Path(artifact["executable"])
    raise RuntimeError("Cargo did not report a bald-elf executable")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linker", type=Path, help="only check complete links, using this bald-elf executable")
    supplied = parser.parse_args().linker
    linker = verified_build() if supplied is None else supplied.resolve(strict=True)
    accepted = rejected = 0
    with tempfile.TemporaryDirectory(prefix="bald-static-pc32-") as directory:
        root = Path(directory)
        refs = {(n, t): reference(root, n, t) for n, t in product((0, 3), NAMES)}
        defs = {n: definitions(root, n) for n in NAMES}
        for nops, target, first, ref_first, layout in product((0, 3), NAMES, NAMES, (False, True), LAYOUTS):
            shape = Shape(nops, target, first, ref_first)
            ref, addend_at = refs[nops, target]
            for addend, fits in cases(shape, layout):
                struct.pack_into("<q", ref, addend_at, addend)
                with tempfile.TemporaryDirectory(dir=root) as directory:
                    try:
                        check_case(linker, Path(directory), shape, layout, addend, fits, ref, defs[first])
                    except Exception as exc:
                        raise RuntimeError(f"{shape}, layout={layout}, A={addend}: {exc}") from exc
                if fits:
                    accepted += 1
                else:
                    rejected += 1
    print(f"Verified {accepted} emitted executables and {rejected} overflow rejections.")


if __name__ == "__main__":
    main()
