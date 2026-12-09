"""Check Mach-O ICF addresses and COFF swap-run header bits with the pinned native linkers."""
import argparse
from itertools import product
import os
from pathlib import Path
import shutil
import struct
import subprocess
import tempfile

from reference_lld import EXE, reference_lld


def drivers(work, bald, name, flavor):
    alias = work / (name + EXE)
    if os.name == "nt":
        shutil.copyfile(bald, alias)
    else:
        alias.symlink_to(bald)
    return [[reference_lld(name)], [str(alias), "--no-fork"], [str(bald), "-flavor", flavor, "--no-fork"]]


def assemble(work, target, text):
    subprocess.run(["clang", "--target=" + target, "-x", "assembler", "-c", "-", "-o", "in.o"],
                   cwd=work, input=text, text=True, check=True)


def link(work, command, flags, error=None):
    out = work / "image"
    out.unlink(missing_ok=True)
    proc = subprocess.run([*command, *flags], cwd=work, capture_output=True, text=True, timeout=30)
    if error is None:
        if proc.returncode or not out.is_file():
            raise ValueError((command, flags, proc.returncode, proc.stderr))
        if "safe_thunks" in proc.stderr:
            raise ValueError(("stale diagnostic", command, flags, proc.stderr))
    elif proc.returncode <= 0 or out.exists() or not proc.stderr.rstrip().endswith(error):
        raise ValueError((command, flags, proc.returncode, proc.stderr, error))
    return out


def macho(work, bald):
    commands = drivers(work, bald, "ld64.lld", "darwin")
    count = 0
    for arch, body in [("arm64", "mov w0, #11\nret"), ("x86_64", "movl $11, %eax\nret")]:
        source = "".join(f".globl {name}\n.private_extern {name}\n{name}:\n{body}\n" for name in ("_a", "_b"))
        assemble(work, arch + "-apple-macos11", ".text\n" + source + ".subsections_via_symbols\n")
        base = ["-arch", arch, "-dylib", "-platform_version", "macos", "11", "11", "-o", "image"]
        for opt, earlier, last in product([(), ("-O2",)], [(), ("--icf=all",), ("--icf=safe_thunks",)],
                                          ["--icf=none", "-no_deduplicate", "--icf=all"]):
            for command in commands:
                flags = [*base, *opt, *earlier, last, "in.o"]
                out = link(work, command, flags)
                nm = subprocess.check_output(["llvm-nm", "-n", out], text=True)
                addresses = {fields[2]: int(fields[0], 16) for line in nm.splitlines()
                             if len(fields := line.split()) == 3 and fields[2] in {"_a", "_b"}}
                if (addresses["_a"] == addresses["_b"]) != (last == "--icf=all"):
                    raise ValueError((command, flags, addresses))
                count += 1
    return count


def coff(work, bald):
    commands = drivers(work, bald, "lld-link", "lld-link")
    assemble(work, "x86_64-windows-msvc", ".text\n.globl entry\nentry: ret\n")
    count = 0
    for dll, prefix in product([False, True], ["/", "-", "/?", "-?"]):
        base = ["/entry:entry", "/nodefaultlib", "/subsystem:console", "/out:image"]
        if dll:
            base.append("/dll")
        # Set unrelated file and optional-header bits in the same image.
        for extra in [(), ("/driver:uponly,wdm", "/allowbind:no", "/allowisolation:no", "/integritycheck",
                            "/appcontainer", "/tsaware")]:
            for values, swap_bits in [((), 0), (("cD",), 0x400), (("NeT",), 0x800), (("CD,net",), 0xc00),
                                      (("net", "cd"), 0xc00), (("cd", "cd"), 0x400)]:
                for command in commands:
                    flags = [*base, *extra, *(prefix + "SwapRun:" + v for v in values), "in.o"]
                    data = link(work, command, flags).read_bytes()
                    pe, = struct.unpack_from("<I", data, 60)
                    file_bits, = struct.unpack_from("<H", data, pe + 22)
                    dll_bits, = struct.unpack_from("<H", data, pe + 24 + 70)
                    expected = (swap_bits | (0x4000 if extra else 0), (0x3a80 if extra else 0) | (0 if dll else 0x8000))
                    actual = file_bits & 0x4c00, dll_bits & 0xbe80
                    if data[pe:pe + 4] != b"PE\0\0" or actual != expected:
                        raise ValueError((command, flags, actual, expected))
                    count += 1
        for value, error in [("", "missing argument"), ("CD,", "missing argument"),
                             ("nEt,BaD", "invalid argument: BaD")]:
            for command in commands:
                link(work, command, [*base, prefix + "SwapRun:" + value, "in.o"], "/swaprun: " + error)
                count += 1
    return count


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bald", required=True, type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        bald = args.bald.resolve()
        print(f"{macho(work, bald)} Mach-O links", flush=True)
        print(f"{coff(work, bald)} COFF links")
