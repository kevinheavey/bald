"""Check direct x86-64 calls in text-only ET_EXEC files using ordered input objects."""
import argparse
from collections import Counter
from itertools import permutations
from pathlib import Path
import struct
import subprocess
import tempfile

from elf_facts import Elf
from elf_verify import Checker
from static_elf_verification import COLD_FLAGS, assemble, build_linker, require, verify_policy_harnesses
from static_link_spec import Rejected, StaticLink


def code_load(elf):
    require((elf.is64, elf.e, elf.machine, elf.type) == (True, "<", 62, 2), "expected x86-64 ET_EXEC")
    require(elf.phentsize == 56 and not any(p["type"] in (2, 3) for p in elf.segments), "expected static ELF")
    checks = Checker(elf)
    checks.segments()
    require(not checks.problems, checks.problems)
    end = 0
    for load in checks.loads:
        if load["memsz"]:
            start = load["vaddr"]
            require(start // 4096 >= end and (start - load["offset"]) % 4096 == 0, "invalid page mapping")
            require(start + load["memsz"] <= 1 << 64, "load address overflow")
            end = (start + load["memsz"] + 4095) // 4096
    executable = [p for p in checks.loads if p["flags"] & 1]
    require(len(executable) == 1 and executable[0]["flags"] == 5, "expected one RX load")
    return executable[0]


def validate(spec, image):
    """Check a dedicated RX load. No output symbol or section is needed to locate code."""
    elf = Elf(image)
    load = code_load(elf)
    base, offset = load["vaddr"], load["offset"]
    require(load["memsz"] == load["filesz"] == spec.sizes[".text"], "expected exactly the input text extent")
    require(all(not size for name, size in spec.sizes.items() if name != ".text"), "non-text input")
    code = image[offset:offset + load["filesz"]]
    bases = {".text": base}
    require("_start" in spec.definitions, "missing entry definition")

    def text_address(file, index):
        sym = spec.symbols[file][index]
        if sym["bind"]:
            require(sym["name"] in spec.definitions, "unresolved call")
            _, file, index = spec.definitions[sym["name"]]
            sym = spec.symbols[file][index]
        placement = spec.placements.get((file, sym["shndx"]))
        require(placement and placement[0] == ".text"
                and sym["value"] < spec.objects[file].sections[sym["shndx"]]["size"],
                "expected a definition inside input text")
        return spec.address(bases, file, index)

    _, file, index = spec.definitions["_start"]
    require(elf.entry == text_address(file, index), "wrong entry")
    calls = []
    for file, obj in enumerate(spec.objects):
        for sec in obj.sections:
            if sec["name"] == ".text" and sec["flags"] & 2:
                _, start = spec.placements[file, sec["idx"]]
                require((base + start) % max(sec["align"], 1) == 0, "misaligned contribution")
            if sec["type"] != 4:
                continue
            dest = obj.sections[sec["info"]]
            name, start = spec.placements[file, sec["info"]]
            require(name == ".text" and sec["entsize"] == 24, "expected text RELA")
            body = obj.body(dest)
            for at, info, addend in struct.iter_unpack("<QQq", obj.body(sec)):
                require(info & 0xffffffff == 4 and addend == -4 and 0 < at <= dest["size"] - 4
                        and body[at - 1] == 0xe8, "expected call rel32 with PLT32 and addend -4")
                site = start + at
                target = text_address(file, info >> 32)
                require(base <= target < base + len(code), "target outside text")
                require(code[site - 1] == 0xe8, "wrong opcode")
                reached = base + site + 4 + struct.unpack_from("<i", code, site)[0]
                require(reached == target, f"call at {base + site - 1:#x} reached {reached:#x}, expected {target:#x}")
                calls.append((offset + site, reached))
    require(calls, "no direct calls")
    for name, start, body in spec.contributions(bases):
        if body:
            require(code[start:start + len(body)] == body, f"wrong bytes at {name}+{start:#x}")
    return calls


def expect_failure(spec, image, reason):
    try:
        validate(spec, image)
    except ValueError as error:
        require(reason in str(error), f"wrong rejection for {reason}: {error}")
    else:
        raise AssertionError(f"validator missed {reason}")


def exercise(binary, work):
    note = '\n.section .note.GNU-stack,"",@progbits\n'
    caller = assemble(work, '.text\n.globl _start\n_start: call foo\nmov %eax,%edi\nmov $60,%eax\nsyscall' + note)
    counts = Counter()
    out = work / "image"
    for align, prefix in [(1, 0), (8, 3), (32, 1)]:
        def provider(binding):
            return assemble(work, f"""
                .text
                .balign {align}
                .fill {prefix},1,0x90
                .{binding} foo
                foo: mov $42,%eax
                ret
                {note}
            """)
        strong, weak = provider("globl"), provider("weak")
        cases = [(caller, strong), (caller, weak, strong), (caller, weak, weak), (caller, strong, strong)]
        if align == 1:
            cases.append((caller,))
        for inputs in cases:
            for order in sorted(set(permutations(inputs))):
                paths = [work / f"{i}.o" for i in range(len(order))]
                for path, data in zip(paths, order):
                    path.write_bytes(data)
                out.unlink(missing_ok=True)
                run = subprocess.run([binary, *COLD_FLAGS, "--build-id=none", "-s", "-o", out, *paths],
                                     capture_output=True, text=True, timeout=30)
                try:
                    spec = StaticLink(order, reserved=False)
                except Rejected as error:
                    require(run.returncode > 0 and str(error) in run.stderr and not out.exists(), run.stderr)
                    counts[str(error)] += 1
                    continue
                require(run.returncode == 0, run.stderr)
                image = out.read_bytes()
                elf = Elf(image)
                require(not any(s["type"] == 2 for s in elf.sections), "expected stripped binary")
                (site, destination), = validate(spec, image)
                counts["valid"] += 1
                # Remove section table references. Only the program headers are needed.
                bare = bytearray(image)
                bare[40:48] = bytes(8)
                bare[58:64] = bytes(6)
                validate(spec, bare)
                counts["without section table"] += 1
                damaged = bytearray(image)
                damaged[site - 1] ^= 1
                expect_failure(spec, damaged, "wrong opcode")
                damaged = bytearray(image)
                damaged[24] ^= 1
                expect_failure(spec, damaged, "wrong entry")
                counts["opcode or entry corruption"] += 2
                load = code_load(elf)
                damaged = bytearray(image)
                damaged[load["offset"] + destination - load["vaddr"]] ^= 1
                expect_failure(spec, damaged, "wrong bytes")
                counts["changed callee"] += 1
                damaged = bytearray(bare)
                damaged[elf.phoff + elf.segments.index(load) * elf.phentsize + 4] = 4
                expect_failure(spec, damaged, "expected one RX load")
                counts["missing execute permission"] += 1
                if len(order) == 3:
                    # Both bodies are identical. A content search or execution test would miss this.
                    winner = spec.definitions["foo"][1]
                    other = next(i for i, data in enumerate(order) if i != winner and data != caller)
                    text = next(s for s in spec.objects[other].sections if s["name"] == ".text")
                    losing = load["vaddr"] + spec.placements[other, text["idx"]][1] + prefix
                    require(losing != destination, "expected two distinct addresses")
                    damaged = bytearray(image)
                    struct.pack_into("<i", damaged, site, losing - (load["vaddr"] + site - load["offset"] + 4))
                    expect_failure(spec, damaged, "call at")
                    counts["redirect to identical loser"] += 1
    return counts


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check-image", type=Path)
    parser.add_argument("--linker", type=Path)
    parser.add_argument("--with-proofs", action="store_true")
    parser.add_argument("objects", type=Path, nargs="*")
    args = parser.parse_args()
    if args.check_image:
        if not args.objects or args.linker or args.with_proofs:
            parser.error("--check-image needs only the image and ordered object paths")
        spec = StaticLink([p.read_bytes() for p in args.objects], reserved=False)
        print(f"Verified {len(validate(spec, args.check_image.read_bytes()))} calls")
    else:
        if args.objects:
            parser.error("objects require --check-image")
        if args.with_proofs:
            verify_policy_harnesses(["loaded_call_selects_definition"],
                                    ["two strong providers collide", "backward call to first weak provider",
                                     "forward call to later strong provider"],
                                    package="bald-elf-replace-reloc", extra_args=("-Z", "stubbing"))
        with tempfile.TemporaryDirectory() as tmp:
            print(dict(exercise(args.linker or build_linker(), Path(tmp))))
