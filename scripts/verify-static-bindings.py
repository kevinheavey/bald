"""Verify ordinary static ELF binding and exhaust its three-object x86-64 link family."""

import argparse
from collections import Counter
from itertools import permutations, product
from pathlib import Path
import struct
import subprocess
import tempfile

from elf_facts import Elf
from static_elf_verification import COLD_FLAGS, EXIT, LEA, assemble, build_linker, require, section, static_image


TEXT, DATA = 0x401000, 0x405000
ROLES = ("absent", "weak-ref", "strong-ref", "weak-def", "strong-def")
PROVIDERS = {"left": (0xa1, 0x35), "right": (0xb2, 0x92)}
READ_IF_PRESENT = bytes.fromhex("48 85 ff 74 03 0f b6 3f")
STACK_NOTE = '\n.section .note.GNU-stack,"",@progbits\n'


def template(work, name, role):
    binding = ".weak" if role.startswith("weak") else ".globl"
    declaration = "" if role == "absent" else f"{binding} target"
    if name == "client":
        source = f"""
            .text
            {declaration}
            .globl _start
            .type _start,@function
        _start:
            lea target(%rip), %rdi
            test %rdi, %rdi
            jz .Lexit
            movzbl (%rdi), %edi
        .Lexit:
            mov $60, %eax
            syscall
            .size _start, .-_start
        """
    else:
        marker, value = PROVIDERS[name]
        label = ".type target,@object\ntarget:" if role.endswith("-def") else ""
        size = ".size target,1" if label else ""
        field = "target - ." if role.endswith("-ref") else "0x12345678"
        source = f"""
            .data
            {declaration}
            .globl {name}_slot
            .type {name}_slot,@object
        {name}_slot:
            .byte {marker}
            {label}
            .byte {value}
            {size}
            .long {field}
            .size {name}_slot, .-{name}_slot
        """
    obj = assemble(work, source + STACK_NOTE)
    # Attest the harness really supplied each advertised kind of occurrence.
    elf = Elf(obj)
    symbols = elf.symbols(section(elf, ".symtab"))
    targets = [s for s in symbols if s["name"] == "target"]
    expected = [] if role == "absent" else [(2 if binding == ".weak" else 1, role.endswith("-def"))]
    require([(s["bind"], s["shndx"] != 0) for s in targets] == expected, f"incorrect input symbol for {role}")
    if role.endswith("-ref"):
        segment, offset, addend = (".text", 3, -4) if name == "client" else (".data", 2, 0)
        rela = section(elf, ".rela" + segment)
        require(rela["size"] == rela["entsize"] == 24 and rela["info"] == section(elf, segment)["idx"],
                "wrong input relocation table")
        place, info, a = elf.u("QQq", rela["offset"])
        require((place, info & 0xffffffff, a, symbols[info >> 32]["name"]) == (offset, 2, addend, "target"),
                "wrong input PC32 relocation")
    return obj


def check_symbol(symbols, name, expected):
    actual = [tuple(s[k] for k in ("bind", "shndx", "value", "size", "type")) for s in symbols if s["name"] == name]
    require(actual == [expected], f"{name}: expected {expected}, got {actual}")


def check_output(path, roles, providers, winner):
    elf, text, data = static_image(path, (TEXT, DATA))
    slots = {name: DATA + 6 * i for i, name in enumerate(providers)}
    address = slots[winner] + 1 if winner else 0
    code = LEA + struct.pack("<i", address - (TEXT + 7)) + READ_IF_PRESENT + EXIT
    require(elf.entry == TEXT, f"wrong entry point {elf.entry:#x}")
    actual_code = elf.body(text)
    require(len(actual_code) == len(code), "wrong entry code size")
    actual_address = TEXT + 7 + struct.unpack_from("<i", actual_code, len(LEA))[0]
    require(actual_address == address, f"relocation points to {actual_address:#x}, expected {address:#x}")
    require(actual_code == code, "wrong entry code")
    symbols = elf.symbols(section(elf, ".symtab"))
    check_symbol(symbols, "_start", (1, text["idx"], TEXT, len(code), 2))
    if winner:
        binding = 1 if roles[winner] == "strong-def" else 2
        check_symbol(symbols, "target", (binding, data["idx"], address, 1, 1))
    else:
        for sym in symbols:
            if sym["name"] == "target":
                require((sym["bind"], sym["shndx"], sym["value"]) == (2, 0, 0), "wrong unresolved weak symbol")
    payload = bytearray()
    for name in providers:
        check_symbol(symbols, name + "_slot", (1, data["idx"], slots[name], 6, 1))
        payload.extend(PROVIDERS[name])
        field = address - (slots[name] + 2) if roles[name].endswith("-ref") else 0x12345678
        payload.extend(struct.pack("<i", field))
    require(elf.body(data) == payload, "wrong provider bytes or data relocation")
    expected_status = PROVIDERS[winner][1] if winner else 0
    status = subprocess.run([path], timeout=5).returncode
    require(status == expected_status, f"Linux exit status {status}, expected {expected_status}")


def check_case(linker, work, roles, order, templates):
    for name in order:
        (work / (name + ".o")).write_bytes(templates[name, roles[name]])
    path = work / "image"
    run = subprocess.run([linker, *COLD_FLAGS, f"-Ttext={TEXT:#x}", f"-Tdata={DATA:#x}", "-o", path,
                          *(name + ".o" for name in order)], cwd=work, env={"LC_ALL": "C"}, text=True, capture_output=True)
    providers = [n for n in order if n in PROVIDERS]
    strong = [n for n in providers if roles[n] == "strong-def"]
    weak = [n for n in providers if roles[n] == "weak-def"]
    demanding = [n for n in order if roles[n] == "strong-ref"]
    if len(strong) > 1:
        kind = "duplicate"
        diagnostic = "duplicate symbol: target"
        origins = [line for line in run.stderr.splitlines() if line.startswith(">>> defined in ")] == [
            f">>> defined in {name}.o" for name in strong
        ]
    elif not (strong or weak) and demanding:
        kind = "undefined"
        diagnostic = "undefined symbol: target"
        origins = any(f">>> referenced by {name}.o:" in run.stderr for name in demanding)
    else:
        require(run.returncode == 0, run.stderr)
        winner = next(iter(strong or weak), None)
        check_output(path, roles, providers, winner)
        return "defined" if winner else "weak-zero"
    require(run.returncode > 0 and diagnostic in run.stderr and origins and not path.exists(),
            f"expected {kind} rejection, got status {run.returncode}, {run.stderr!r}")
    return kind


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linker", type=Path, help="only check complete links, using this bald-elf executable")
    supplied = parser.parse_args().linker
    if supplied is None:
        subprocess.run(["cargo", "kani", "--lib", "-p", "bald-resolve-shards", "--harness", "ordinary_binding_base",
                        "--harness", "ordinary_binding_step"], cwd=Path(__file__).resolve().parents[1], check=True)
        linker = build_linker()
    else:
        linker = supplied.resolve(strict=True)
    counts = Counter()
    with tempfile.TemporaryDirectory(prefix="bald-static-bindings-") as tmp:
        root = Path(tmp)
        clients = ("weak-ref", "strong-ref")
        templates = {(n, r): template(root, n, r) for n in ("client", *PROVIDERS)
                     for r in (clients if n == "client" else ROLES)}
        for client, left, right in product(clients, ROLES, ROLES):
            roles = {"client": client, "left": left, "right": right}
            for order in permutations(roles):
                with tempfile.TemporaryDirectory(dir=root) as job:
                    try:
                        counts[check_case(linker, Path(job), roles, order, templates)] += 1
                    except Exception as exc:
                        raise RuntimeError(f"{roles}, order={order}: {exc}") from exc
    print(f"Verified {sum(counts.values())} links: {dict(sorted(counts.items()))}")


if __name__ == "__main__":
    main()
