"""Check automatic backend selection, archive evidence, bitcode ambiguity and explicit flavor ordering."""
import argparse
from itertools import product
from pathlib import Path
import os
import struct
import subprocess
import tempfile

from reference_lld import reference_lld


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


def reference_output(fmt, name, output):
    driver, flags = {
        "elf": ("ld.lld", ["-e", name, "-o", output]),
        "wasm": ("wasm-ld", ["-e", name, "-o", output]),
        "macho": ("ld64.lld", ["-arch", "arm64", "-platform_version", "macos", "11", "11", "-dylib", "-o", output]),
        "coff": ("lld-link", ["/entry:" + name, "/nodefaultlib", "/subsystem:console", "/out:" + output]),
    }[fmt]
    return [reference_lld(driver), *flags]


def mixed_archive_links(linker, work, objects, archives, empty):
    out = work / "mixed-output"
    count = 0
    for fmt, obj in objects.items():
        name = "_entry" if fmt == "macho" else "entry"
        platform = ["-static", "-platform_version", "macos", "11", "11"] if fmt == "macho" else []
        drivers = ([linker, "--no-fork", *platform, "-e", name, "-o", out.name], reference_output(fmt, name, out.name))
        for archive, archive_first, padding in product(archives, (False, True), (0, 16)):
            # Sixteen neutral inputs also exercise selection after the native
            # detector's serial prefix. The foreign member is never requested.
            pair = [archive, obj] if archive_first else [obj, archive]
            for driver in drivers:
                out.unlink(missing_ok=True)
                args = [*driver, *([empty] * padding), *pair]
                subprocess.run(args, cwd=work, check=True, capture_output=True, timeout=20)
                if image_format(out) != fmt:
                    raise ValueError(args)
            count += 1
    return count


def archive_only_links(linker, work, fmt, name, platform, member_archive, empty, failures):
    out = work / "archive-only"
    flags = ["-arch", "arm64", *platform] if fmt == "macho" else platform
    reference = reference_output(fmt, name, out.name)
    if fmt == "macho":
        reference += ["-u", name]  # Extract the entry from the archive for the reference dylib.
    count = 0
    for padding, useful_first in [(0, True), (1, False), (1, True), (16, False), (16, True)]:
        inputs = [empty] * padding
        inputs.insert(0 if useful_first else len(inputs), member_archive)
        for driver in (reference, [linker, "--no-fork", *flags, "-e", name, "-o", out.name]):
            out.unlink(missing_ok=True)
            result = subprocess.run([*driver, *inputs], cwd=work, capture_output=True, timeout=20)
            if result.returncode or not out.is_file() or image_format(out) != fmt:
                failures.append((fmt, driver[0], padding, useful_first, result.returncode, result.stderr))
        count += 1
    return count


def native_path_links(linker, work, obj, fmt, platform, name, failures):
    if os.name != "posix":
        return 0, 0
    # Distinct invalid bytes collapse to the same Unicode replacement character.
    # Incorrect input selection fails at the linker. Incorrect output selection
    # leaves the requested path missing or overwrites the sentinel.
    wrong_input = work / os.fsdecode(b"input-\xfe")
    wrong_input.write_bytes(b"not an object")
    wrong_output = work / os.fsdecode(b"output-\xfe")
    wrong_output.write_bytes(b"sentinel")
    count = 0
    for raw_input, raw_output in ((True, False), (False, True), (True, True)):
        src = work / (os.fsdecode(b"input-\xff") if raw_input else "ordinary-input")
        dest = work / (os.fsdecode(b"output-\xff") if raw_output else "ordinary-output")
        src.write_bytes(obj.read_bytes())
        for input_first in (False, True):
            dest.unlink(missing_ok=True)
            operands = [src.name, "-o", dest.name] if input_first else ["-o", dest.name, src.name]
            args = [linker, "--no-fork", *platform, "-e", name, *operands]
            subprocess.run(args, cwd=work, check=True, capture_output=True, timeout=20)
            if image_format(dest) != fmt or wrong_output.read_bytes() != b"sentinel":
                raise ValueError((fmt, args))
            count += 1
    reference = reference_output(fmt, name, "-rpath")
    reference_count = 0
    for filename in ("input", os.fsdecode(b"i\xff")):
        src = work / filename
        src.write_bytes(obj.read_bytes())
        dest = work / "-rpath"
        dest.unlink(missing_ok=True)
        ref_args = [*reference, src.name]
        subprocess.run(ref_args, cwd=work, check=True, capture_output=True, timeout=20)
        if image_format(dest) != fmt:
            raise ValueError((fmt, ref_args))
        reference_count += 1
        dest.unlink()
        args = [linker, "--no-fork", *platform, "-e", name, "-o", dest.name, src.name]
        result = subprocess.run(args, cwd=work, capture_output=True, timeout=20)
        if result.returncode or not dest.exists() or image_format(dest) != fmt:
            failures.append((fmt, os.fsencode(filename), result.returncode, result.stderr))
        else:
            count += 1
    return count, reference_count


def survey(linker, work):
    count = 0
    archive_links = 0
    archive_only = 0
    archive_failures = []
    native_links = 0
    native_failures = []
    native_references = 0
    objects = {}
    archives = []
    empty_archive = work / "empty"
    subprocess.run(["llvm-ar", "rcs", empty_archive], check=True)
    bitcode_links = 0
    rejected = 0
    for fmt, target, name in [("elf", "x86_64-linux-gnu", "entry"), ("coff", "x86_64-windows-msvc", "entry"),
                              ("macho", "arm64-apple-macos11", "_entry"), ("wasm", "wasm32", "entry")]:
        obj = work / ("payload-" + fmt)
        objects[fmt] = obj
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
        linked, references = native_path_links(linker, work, obj, fmt, platform, name, native_failures)
        native_links += linked
        native_references += references
        member_archive = work / "members"
        member_archive.unlink(missing_ok=True)
        subprocess.run(["llvm-ar", "rcs", member_archive, obj], check=True)
        member = work / ("unused-" + fmt)
        subprocess.run(["clang", "--target=" + target, "-x", "c", "-c", "-", "-o", member],
                       input=b"int unused(void) { return 17; }", check=True)
        archive = work / ("archive-" + fmt)
        subprocess.run(["llvm-ar", "rcs", archive, member], check=True)
        archives.append(archive)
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

        archive_only += archive_only_links(linker, work, fmt, name, platform, member_archive, empty_archive,
                                           archive_failures)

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
    mixed = mixed_archive_links(linker, work, objects, archives, empty_archive)
    if native_failures or archive_failures:
        raise SystemExit("\n".join([*(f"native output ownership mismatch: {case}" for case in native_failures),
                                   *(f"archive selection mismatch: {case}" for case in archive_failures)]))
    return count, archive_links, bitcode_links, native_links, native_references, rejected, mixed, archive_only


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linker", required=True, type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as directory:
        count, archives, bitcode, native, references, rejected, mixed, archive_only = survey(args.linker.resolve(strict=True), Path(directory))
    print(f"Verified {count} option-ownership links, {archives} archive links, {bitcode} bitcode links, "
          f"{native} native-path links, {references} native-path reference links and {rejected} rejected invocations. "
          f"Compared {mixed} object/archive and {archive_only} archive-only selections with pinned reference links.")
