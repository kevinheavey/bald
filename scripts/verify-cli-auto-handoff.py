"""Check automatic backend selection, archive evidence, bitcode ambiguity and explicit flavor ordering."""
import argparse
from itertools import product
from pathlib import Path
import struct
import subprocess
import tempfile


def image_format(path):
    data = path.read_bytes()
    if data[:4] == b"\x7fELF" and data[4:6] == b"\x02\x01" and struct.unpack_from("<H", data, 18)[0] == 62:
        return "elf"
    if data[:4] == b"\xcf\xfa\xed\xfe" and struct.unpack_from("<I", data, 4)[0] == 0x0100000c:
        return "macho"
    if data[:2] == b"MZ":
        pe, = struct.unpack_from("<I", data, 0x3c)
        if data[pe:pe + 6] == b"PE\0\0\x64\x86":
            return "coff"
    if data[:8] == b"\0asm\x01\0\0\0":
        return "wasm"
    raise ValueError(f"unrecognized linked image {path}")


def survey(linker, work):
    count = 0
    archive_links = 0
    bitcode_links = 0
    rejected = 0
    for fmt, target, name in [("elf", "x86_64-linux-gnu", "entry"), ("coff", "x86_64-windows-msvc", "entry"),
                              ("macho", "arm64-apple-macos11", "_entry"), ("wasm", "wasm32", "entry")]:
        obj = work / "payload"
        subprocess.run(["clang", "--target=" + target, "-x", "c", "-c", "-", "-o", obj],
                       input=b"int entry(void) { return 7; }", check=True)
        # Given just the object's bytes, Mach-O must route to the Darwin driver
        # and diagnose its required deployment target before writing an image.
        if fmt == "macho":
            output = work / "no-platform"
            args = [linker, "--no-fork", "-e", name, "-o", output.name, obj.name]
            result = subprocess.run(args, cwd=work, capture_output=True, text=True, timeout=20)
            if result.returncode <= 0 or "must specify -platform_version" not in result.stderr or output.exists():
                raise ValueError((args, result.returncode, result.stderr))
            rejected += 1
        platform = ["-static", "-platform_version", "macos", "11", "11"] if fmt == "macho" else []
        # The non-native suffixes exercise byte-based detection. Each potential
        # target selector must remain one output operand in both positions.
        for filename in ("extensionless", "looks.wasm" if fmt != "wasm" else "looks.obj"):
            input_path = work / filename
            input_path.write_bytes(obj.read_bytes())
            for output, input_first in product(("-mwasm32", "-mi386pep", "-flavor", "-arch", "--"), (False, True)):
                dest = work / output
                dest.unlink(missing_ok=True)
                flags = ["-e", name, "-o", output]
                words = [filename, *flags] if input_first else [*flags, filename]
                args = [linker, "--no-fork", *platform, *words]
                result = subprocess.run(args, cwd=work, capture_output=True, text=True, timeout=20)
                if result.returncode or not dest.is_file() or image_format(dest) != fmt:
                    raise ValueError((fmt, args, result.returncode, result.stderr))
                count += 1
        member_archive = work / "members"
        empty_archive = work / "empty"
        member_archive.unlink(missing_ok=True)
        subprocess.run(["llvm-ar", "rcs", member_archive, obj], check=True)
        subprocess.run(["llvm-ar", "rcs", empty_archive], check=True)
        out = work / "linked"
        for inputs in [(empty_archive, obj), (obj, empty_archive), (member_archive,)]:
            # The archive-only Mach-O case supplies the architecture as ld64.lld requires.
            arch = ["-arch", "arm64"] if fmt == "macho" and len(inputs) == 1 else []
            args = [linker, "--no-fork", *arch, *platform, "-e", name, *inputs, "-o", out]
            out.unlink(missing_ok=True)
            subprocess.run(args, cwd=work, check=True, capture_output=True, timeout=20)
            if image_format(out) != fmt:
                raise ValueError((fmt, args))
            archive_links += 1

        raw = work / "raw"
        subprocess.run(["clang", "--target=" + target, "-emit-llvm", "-x", "c", "-c", "-", "-o", raw],
                       input=b"int entry(void) { return 7; }", check=True)
        driver = {"elf": "ld.lld", "coff": "lld-link", "macho": "ld64.lld", "wasm": "wasm-ld"}[fmt]
        selection = ["-flavor", driver]
        for options, message in [([], "cannot infer the target object format of raw LLVM bitcode"),
                                 (selection, "-flavor must be the first option")]:
            out.unlink(missing_ok=True)
            args = [linker, "--no-fork", *options, "-e", name, "-o", out, raw]
            result = subprocess.run(args, cwd=work, capture_output=True, text=True, timeout=20)
            if result.returncode <= 0 or message not in result.stderr or out.exists():
                raise ValueError((fmt, args, result.returncode, result.stderr))
            rejected += 1
        flags = ["-e", name, "-o", out]
        if fmt == "coff":
            flags = ["/entry:entry", "/nodefaultlib", "/subsystem:console", "/out:linked"]
        elif fmt == "macho":
            flags = ["-arch", "arm64", *platform, *flags]
        args = [linker, *selection, "--no-fork", *flags, raw]
        subprocess.run(args, cwd=work, check=True, capture_output=True, timeout=20)
        if image_format(out) != fmt:
            raise ValueError((fmt, args))
        bitcode_links += 1
    return count, archive_links, bitcode_links, rejected


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linker", required=True, type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as directory:
        count, archives, bitcode, rejected = survey(args.linker.resolve(strict=True), Path(directory))
    print(f"Verified {count} option-ownership links, {archives} archive links, {bitcode} bitcode links and {rejected} rejected invocations.")
