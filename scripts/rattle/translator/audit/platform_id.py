"""Check the generated program-header binding and Bald's real running-image reader."""
import argparse
import os
from pathlib import Path
import re
import shutil
import struct
import subprocess
import tempfile

import gnu_boundary
from measure import digest
from research import bazel
from verified import ROOT, TARGET, WORKSPACE, tree_hash

REQUEST = "bald-running-build-id"
LIBRARY = "bald_running_build_id"
PROGRAM = "platform_id"
MAIN = b'fn main() { let id = bald_running_build_id::hash(); println!("{id:?}"); }\n'
FIELDS = ("p_type", "p_flags", "p_offset", "p_vaddr", "p_paddr", "p_filesz", "p_memsz", "p_align")


def validated(run):
    expected, stub, translated, runtime, interface = gnu_boundary.validated(run, REQUEST)
    original = ROOT.parents[2] / "crates" / REQUEST
    if (digest(original / "src/lib.rs") != "c9ee51b96628557250007825c9801e1050148062e3426100b92d826a351a8aa2"
            or tree_hash(translated / "src") != tree_hash(original / "src")
            or expected[LIBRARY]["classification"] != "identity"):
        raise ValueError("review changed running-image reader")
    entries = interface["declarations"]
    record = entries["Elf64_Phdr"]
    fields = [{"field": name, "type": "u32" if i < 2 else "u64", "offset": 4 * i if i < 2 else 8 * (i - 1)}
              for i, name in enumerate(FIELDS)]
    if (set(entries) != {"AT_PHDR", "AT_PHNUM", "Elf64_Phdr", "getauxval"}
            or entries["getauxval"]["symbol"] != {"ifunc": False, "version": "GLIBC_2.16", "weak": True}
            or entries["getauxval"]["item"] != 'unsafe extern "C" { pub fn getauxval(v0: u64) -> u64; }'
            or entries["AT_PHDR"]["item"] != "pub const AT_PHDR: u64 = 3;"
            or entries["AT_PHNUM"]["item"] != "pub const AT_PHNUM: u64 = 5;"
            or record["layout"] != {"size": 56, "alignment": 8, "fields": fields}):
        raise ValueError("unexpected running-image dependencies")
    checks = ['#include <elf.h>', '#include <stddef.h>', '#include <stdint.h>', '#include <sys/auxv.h>',
              '_Static_assert(AT_PHDR == 3 && AT_PHNUM == 5, "auxiliary vector keys");',
              '_Static_assert(_Generic(&getauxval, unsigned long (*)(unsigned long): 1, default: 0), "signature");',
              '_Static_assert(sizeof(Elf64_Phdr) == 56 && _Alignof(Elf64_Phdr) == 8, "header");']
    for field in fields:
        name = field["field"]
        ty = "uint32_t" if field["type"] == "u32" else "uint64_t"
        checks.extend([f'_Static_assert(offsetof(Elf64_Phdr, {name}) == {field["offset"]}, "{name} offset");',
                       f'_Static_assert(_Generic(((Elf64_Phdr *)0)->{name}, {ty}: 1, default: 0), "{name} type");'])
    subprocess.run(["cc", "-std=c11", "-Wall", "-Wextra", "-Werror", "-fsyntax-only", "-xc", "-"],
                   check=True, input="\n".join(checks).encode())
    return expected, stub, translated, runtime


def reject_wrong_offset(folder, stub):
    # Mutate a private copy, never the content-addressed package.
    negative = folder / "wrong"
    shutil.copytree(stub, negative)
    lib = negative / "src/lib.rs"
    wrong = "offset_of!(Elf64_Phdr, p_memsz) == 40"
    text = lib.read_text()
    if text.count(wrong) != 1:
        raise ValueError("missing checked field")
    lib.write_text(text.replace(wrong, wrong[:-2] + "41"))
    check = subprocess.run(["rustc", "--crate-name=libc", "--crate-type=lib", "--edition=2021",
                            "--target", TARGET, "--emit=metadata", lib, "-o", folder / "libbad.rmeta"],
                           text=True, capture_output=True)
    if not check.returncode or "E0080" not in check.stderr or wrong[:-2] + "41" not in check.stderr:
        raise ValueError("wrong Rust offset control\n" + check.stderr)
    failed = bazel(f"//{folder.name}/wrong:libc", check=False)
    if (not failed.returncode or "computing this constant panics or allocates" not in failed.stderr
            or wrong[:-2] + "41" not in failed.stderr):
        raise ValueError("wrong Rattle offset control\n" + failed.stderr)
    print("C headers matched and both compilers rejected p_memsz at offset 41", flush=True)


def note(binary):
    sections = subprocess.check_output(["readelf", "-WS", binary], text=True)
    entry, = re.findall(r"\]\s+\.note\.gnu\.build-id\s+NOTE\s+\w+\s+([\da-f]+)\s+([\da-f]+)\b", sections)
    start, size = (int(n, 16) for n in entry)
    data = binary.read_bytes()
    content = data[start:start + size]
    name, length, kind = struct.unpack_from("<III", content)
    if (name != 4 or length < 4 or length > 64 or kind != 3 or content[12:16] != b"GNU\0"
            or 16 + length != size):
        raise ValueError("unexpected GNU build ID note")
    report = subprocess.check_output(["readelf", "-Wn", binary], text=True)
    value, = re.findall(r"Build ID: ([0-9a-f]+)", report)
    if bytes.fromhex(value) != content[16:]:
        raise ValueError("readelf note differs")
    return data[:start], content, data[start + size:]


def answer(description):
    if not description:
        return b"None\n"
    h = 0xcbf29ce484222325
    for byte in description:
        h = ((h ^ byte) * 0x100000001b3) % (1 << 64)
    return f"Some({h | 1})\n".encode()


def exercise(scratch, name, binary, runtime):
    symbols = subprocess.check_output(["nm", "-D", binary], text=True)
    if not re.search(r"\bU getauxval@GLIBC_2\.16$", symbols, re.M):
        raise ValueError(f"missing glibc getauxval in {name}")
    before = digest(binary)
    head, data, tail = note(binary)
    trace = scratch / (name + ".maps")
    run = subprocess.run(["strace", "-qq", "-yy", "-e", "trace=mmap", "-o", trace, binary],
                         timeout=20, capture_output=True)
    if (run.stderr or run.returncode or run.stdout != answer(data[16:]) or f"<{runtime}>" not in trace.read_text()):
        raise ValueError((name, run, data[16:]))
    # Each binary reads its own ID. Exercise known note contents in copies
    # of the test executable, keeping file length and segment layout fixed.
    cases = [(data[:8] + struct.pack("<I", 0) + data[12:], None),
             (data[:12] + b"ALT\0" + data[16:], None), (data[:4] + bytes(4) + data[8:], None)]
    size = len(data) - 16
    for n in range(1, size + 1):
        content = bytes((i * 251 + 3 * n) % 256 for i in range(n))
        header = struct.pack("<III", 4, n, 3) + b"GNU\0"
        cases.append((header + content.ljust(size, b"\0"), content))
    for description in (bytes(size), b"\xff" * size):
        cases.append((data[:16] + description, description))
    copy = scratch / ("case-" + name)
    for note_data, expected in cases:
        if len(note_data) != len(data):
            raise ValueError("changed note storage size")
        copy.write_bytes(head + note_data + tail)
        copy.chmod(0o700)
        run = subprocess.run([copy], capture_output=True, timeout=20)
        if run.returncode or run.stderr or run.stdout != answer(expected):
            raise ValueError((name, expected, run))
    if before != digest(binary):
        raise ValueError("original driver changed")
    print(name, before, "build ID", data[16:].hex(), "matched", len(cases) + 1, "images", flush=True)


def test(run):
    if any(os.getenv(k) for k in ["LD_PRELOAD", "LD_AUDIT"]):
        raise ValueError("need a clean dynamic linker environment")
    expected, stub, translated, runtime = validated(run)
    with tempfile.TemporaryDirectory() as tmp, tempfile.TemporaryDirectory(dir=WORKSPACE, prefix="image_") as ws:
        folder = Path(ws)
        scratch = Path(tmp)
        reject_wrong_offset(folder, stub)
        programs = gnu_boundary.rust(scratch, REQUEST, PROGRAM, expected, stub, translated, MAIN)
        programs["rattle"] = gnu_boundary.rattle(folder, LIBRARY, PROGRAM, expected, MAIN,
                                                "unix::linux_like::linux::gnu::getauxval")
        for name, binary in programs.items():
            exercise(scratch, name, binary, runtime)
        if (expected, stub, translated, runtime) != validated(run):
            raise ValueError("running-image inputs changed")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("probe", type=Path, help="completed probe bald-running-build-id --release")
    test(parser.parse_args().probe.resolve(strict=True))
