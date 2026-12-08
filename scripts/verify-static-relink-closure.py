"""Differentially verify an actual static relink with a moved, then preempted, function."""

import argparse
import os
from pathlib import Path
import re
import struct
import subprocess
import tempfile

from elf_facts import Elf
from elf_verify import Checker
from static_elf_verification import build_linker, require, section


def assemble(work, name, body):
    subprocess.run(["as", "--64", "-o", work / f"{name}.o"],
                   input=body + '\n.section .note.GNU-stack,"",@progbits\n', text=True, check=True)


def provider(work, name, binding, value, padding):
    symbol = "target" if binding else "alternate"
    assemble(work, name, f"""
.text
.{binding or 'globl'} {symbol}
.type {symbol},@function
.local body_{name}
.type body_{name},@function
body_{name}:
{symbol}:
.cfi_startproc
.fill {padding},1,0x90
push ${value}
pop %rax
ret
.cfi_endproc
.size {symbol},.-{symbol}
.size body_{name},.-body_{name}
.data
.globl saved_{name}
saved_{name}: .quad {symbol}
""")


def inputs(work, count, compiled=False):
    calls = "".join(f"call c{i}\nadd %eax,%ebx\n" for i in range(count))
    assemble(work, "entry", ".text\n.globl _start\n_start:\nmov zero(%rip),%ebx\n" + calls +
             "add salt(%rip),%ebx\nmov %ebx,%edi\nmov $60,%eax\nsyscall\n"
             ".section .rodata\n.globl salt\nsalt: .long 1\n.bss\n.globl zero\nzero: .skip 52")
    for i in range(count):
        if compiled:
            source = (f"extern int target(void);\nint (*volatile p{i})(void) = target;\n"
                      f"int c{i}(void) {{ int direct = target(); return direct + p{i}(); }}\n")
            subprocess.run(["cc", "-O2", "-fno-pie", "-fno-pic", "-fasynchronous-unwind-tables",
                            "-fcf-protection=none", "-x", "c", "-c", "-", "-o", work / f"c{i}.o"],
                           input=source, text=True, check=True)
            continue
        assemble(work, f"c{i}", f"""
.text
.globl c{i}
.type c{i},@function
c{i}:
.cfi_startproc
call target
mov %eax,%ecx
call *p{i}(%rip)
add %ecx,%eax
ret
.cfi_endproc
.size c{i},.-c{i}
.data
.globl p{i}
p{i}: .quad target
""")


def symbols(elf):
    result = {}
    for s in elf.symbols(section(elf, ".symtab")):
        if s["name"] and s["shndx"] and s["type"] not in (3, 4):
            require(s["name"] not in result, f"duplicate symbol table entry {s['name']}")
            result[s["name"]] = s
    return result


def mapped(elf, addr, size, flags):
    loads = [p for p in elf.segments if p["type"] == 1 and p["vaddr"] <= addr
             and addr + size <= p["vaddr"] + p["memsz"]]
    require(len(loads) == 1 and loads[0]["flags"] == flags, f"mapping at {addr:#x} size {size}")
    load = loads[0]
    delta = addr - load["vaddr"]
    stored = min(size, max(0, load["filesz"] - delta))
    start = load["offset"] + delta
    return elf.data[start:start + stored] + bytes(size - stored)


def compare(work, objects, anchors):
    elf = Elf((work / "out").read_bytes())
    require((elf.type, elf.machine) == (2, 62), "wrong executable type")
    require(all(p["type"] not in (2, 3) for p in elf.segments), "dynamic executable")
    checks = Checker(elf)
    checks.structure()
    checks.segments()
    checks.symbols()
    require(not checks.problems, checks.problems)
    syms = symbols(elf)
    pieces = []
    frames = []
    for obj in objects:
        input_elf = Elf((work / obj).read_bytes())
        for s in input_elf.sections:
            if not s["flags"] & 2 or not s["size"] or s["name"] == ".eh_frame":
                continue
            anchor = anchors[obj, s["name"]]
            base = syms[anchor]["value"] - symbols(input_elf)[anchor]["value"]
            pieces.append((base, s["size"], s["name"], obj, 4 | (2 if s["flags"] & 1 else 0)
                           | (1 if s["flags"] & 4 else 0)))
            if s["name"] == ".text" and obj != "entry.o":
                # These inputs each emit one CIE followed by one FDE. The first eight
                # bytes after the FDE's CIE reference encode the relocated PC and range.
                raw = input_elf.body(section(input_elf, ".eh_frame"))
                cie_size, cie_id = struct.unpack_from("<II", raw)
                fde_at = 4 + cie_size
                fde_size, back = struct.unpack_from("<II", raw, fde_at)
                require(cie_id == 0 and fde_at + 4 == back and fde_at + 4 + fde_size == len(raw),
                        "unexpected input unwind records")
                frames.append((base, s["size"], raw[8:fde_at], raw[fde_at + 16:]))
    # Give BFD only the placement of each contribution. It resolves every name from
    # the current ET_REL inputs in link order and independently applies every fixup.
    pieces.sort()
    script = [f".piece{i} {base:#x} : {{ {obj}({name}) }}"
              for i, (base, _, name, obj, _) in enumerate(pieces)]
    (work / "layout.ld").write_text("ENTRY(_start)\nSECTIONS {\n" + "\n".join(script) +
                                    "\n/DISCARD/ : { *(.eh_frame .note.GNU-stack) }\n}\n")
    subprocess.run(["ld.bfd", "-static", "-T", "layout.ld", "-o", "oracle", *objects], cwd=work, check=True)
    reference = Elf((work / "oracle").read_bytes())
    for i, (base, size, name, obj, flags) in enumerate(pieces):
        gold = section(reference, f".piece{i}")
        require((gold["addr"], gold["size"]) == (base, size), f"reference layout for {obj}({name})")
        expected = bytes(size) if gold["type"] == 8 else reference.body(gold)
        require(mapped(elf, base, size, flags) == expected, f"bytes of {obj}({name}) at {base:#x}")
    reference_symbols = symbols(reference)
    require(("alternate" in syms) == ("alternate" in reference_symbols), "stale provider symbol")
    for name, expected in reference_symbols.items():
        actual = syms[name]
        fields = ("value", "size", "bind", "type", "vis")
        require(all(actual[k] == expected[k] for k in fields), f"symbol {name}: {actual} vs {expected}")
    require(reference.entry == elf.entry == syms["_start"]["value"], "entry address")
    # Verify the runtime search table, including its order and the FDE that each entry selects.
    hdr = section(elf, ".eh_frame_hdr")
    base = hdr["addr"]
    require(any(p["type"] == 0x6474e550 and p["vaddr"] == base and p["filesz"] == hdr["size"]
                for p in elf.segments), "PT_GNU_EH_FRAME")
    raw = mapped(elf, base, hdr["size"], 4)
    require(raw[:4] == bytes.fromhex("011b033b"), "unexpected EH encodings")
    frame, count = struct.unpack_from("<iI", raw, 4)
    require(base + 4 + frame == section(elf, ".eh_frame")["addr"] and count == len(frames), "EH frame header")
    for i, (start, size, cie_program, fde_program) in enumerate(sorted(frames)):
        key, relative_fde = struct.unpack_from("<ii", raw, 12 + i * 8)
        fde = base + relative_fde
        fde_len, cie, pc, span = struct.unpack("<IIiI", mapped(elf, fde, 16, 4))
        require(key + base == start and fde + 8 + pc == start and span == size, f"FDE for {start:#x}")
        cie_at = fde + 4 - cie
        cie_len, cie_id = struct.unpack("<II", mapped(elf, cie_at, 8, 4))
        require(cie_id == 0 and mapped(elf, cie_at + 8, cie_len - 4, 4).rstrip(b"\0") == cie_program.rstrip(b"\0"),
                "CIE instructions")
        require(mapped(elf, fde + 16, fde_len - 12, 4).rstrip(b"\0") == fde_program.rstrip(b"\0"),
                f"FDE instructions at {start:#x}")
    return syms["target"]


def verify(binary, work, count, reverse, compiled=False):
    env = dict(os.environ, BALD_CACHE=str(work / "cache"), BALD_INTERNAL_REPLACE_SPACING="0")
    inputs(work, count, compiled)
    provider(work, "left", "weak", 3, 0)
    provider(work, "right", None, 11, 16)
    providers = ["right.o", "left.o"] if reverse else ["left.o", "right.o"]
    objects = ["entry.o", *providers, *(f"c{i}.o" for i in range(count))]
    anchors = {("entry.o", ".text"): "_start", ("entry.o", ".bss"): "zero", ("entry.o", ".rodata"): "salt",
               ("left.o", ".text"): "body_left", ("right.o", ".text"): "body_right",
               ("left.o", ".data"): "saved_left", ("right.o", ".data"): "saved_right"}
    for i in range(count):
        anchors[f"c{i}.o", ".text"] = f"c{i}"
        anchors[f"c{i}.o", ".data"] = f"p{i}"
    args = [binary, "--no-fork", "--threads=1", "--stats", "-static", "--eh-frame-hdr", "--incremental",
            "--build-id=none", "-e", "_start", "-o", "out", *objects]
    previous = None
    for stage, value in enumerate((3, 5, 7, 9)):
        if stage == 1:
            provider(work, "left", "weak", value, 256)
        elif stage >= 2:
            provider(work, "right", "globl", value, 128)
        log = subprocess.run(args, cwd=work, env=env, capture_output=True, text=True, check=True).stderr
        if stage:
            require(re.search(r"bald: (replace|patch)-link:", log), f"edit {stage} was not incremental\n{log}")
        if stage in (1, 2):
            require(f"{count + stage - 1} added from unchanged inputs" in log, log)
        target = compare(work, objects, anchors)
        if stage in (1, 2):
            require(target["value"] != previous, f"edit {stage} kept the public address")
        require(target["bind"] == (2 if stage < 2 else 1), "winner strength")
        previous = target["value"]
        expected = (2 * count * value + 1) % 256
        for executable in ("out", "oracle"):
            require(subprocess.run([work / executable], timeout=5).returncode == expected,
                    f"{executable} execution after edit {stage}")

    # A second strong definition must still diagnose a duplicate after several successful commits.
    provider(work, "left", "globl", 3, 256)
    for command in (args, ["ld.bfd", "-static", "-o", "rejected", *objects]):
        result = subprocess.run(command, cwd=work, env=env, text=True, capture_output=True)
        require(result.returncode != 0 and "target" in result.stderr
                and re.search("duplicate|multiple definition", result.stderr, flags=re.I), result.stderr)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path)
    parser.add_argument("--work-dir", type=Path, help="parent on a filesystem supporting incremental output")
    args = parser.parse_args()
    binary = args.binary.resolve() if args.binary else build_linker()
    for count, compiled in ((1, False), (12, False), (12, True)):
        for reverse in (False, True):
            with tempfile.TemporaryDirectory(dir=args.work_dir) as work:
                verify(binary, Path(work), count, reverse, compiled)
    print("Checked 24 images, including 18 incremental edits, and six duplicate-definition refusals.")
