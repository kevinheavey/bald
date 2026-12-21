"""Compare dependent DLL load flags, surrounding object bytes and diagnostics with pinned LLD."""

from itertools import product
from pathlib import Path
import re
import struct
import subprocess

from reference_lld import EXE, reference_lld
from linker_survey import linker_alias, linker_survey


def object_file(work, bits, declared, seed=0x4000):
    field = 0x36 if bits == 32 else 0x4e
    source = "int entry(void) { return 0; }\n"
    if declared is not None:
        source += f"""
struct Config {{ unsigned size; char pad[{field - 5}]; unsigned char guard; unsigned short flags; unsigned char tail; }};
__declspec(align(8)) const struct Config _load_config_used = {{ {declared}, {{0}}, 0x91, {seed}, 0x72 }};
"""
    obj = work / f"entry-{bits}-{declared}.obj"
    target = ("i686" if bits == 32 else "x86_64") + "-windows-msvc"
    subprocess.run(["clang", "--target=" + target, "-x", "c", "-c", "-", "-o", obj],
                   input=source, text=True, check=True)
    return obj


def read_config(image, bits):
    data = image.read_bytes()
    pe, = struct.unpack_from("<I", data, 60)
    optional = pe + 24
    magic, = struct.unpack_from("<H", data, optional)
    if magic != (0x10b if bits == 32 else 0x20b):
        raise ValueError("wrong PE width")
    directory = optional + (96 if bits == 32 else 112) + 10 * 8
    rva, size = struct.unpack_from("<II", data, directory)
    if (rva, size) == (0, 0):
        return None
    count, = struct.unpack_from("<H", data, pe + 6)
    length, = struct.unpack_from("<H", data, pe + 20)
    for i in range(count):
        vsize, va, raw_size, raw = struct.unpack_from("<IIII", data, optional + length + 40 * i + 8)
        if va <= rva < va + min(raw_size, vsize):
            field = raw + rva - va + (0x36 if bits == 32 else 0x4e)
            return size, *struct.unpack_from("<BHB", data, field - 1)
    raise ValueError("unmapped load configuration")


def link(command, work, bits, coff, obj, flags):
    image = work / "out.exe"
    image.unlink(missing_ok=True)
    args = (["/entry:entry", "/subsystem:console", "/nodefaultlib", "/out:out.exe"] if coff else
            ["-m", "i386pe" if bits == 32 else "i386pep", "-e", "_entry" if bits == 32 else "entry",
             "--subsystem", "console", "-o", "out.exe"])
    result = subprocess.run([*command, *args, *flags, obj.name], cwd=work, capture_output=True, text=True, timeout=20)
    lines = tuple(re.sub(r"^.*?: (warning|error)(?:\[[^]]+\])?: ", r"\1: ", line)
                  for line in result.stderr.splitlines())
    return result.returncode, lines, read_config(image, bits) if image.exists() else None


def check_warning_controls(commands, work, bits, coff, obj, size):
    # A short load configuration raises one warning. Its promotion also
    # decides whether the image with the original configuration survives.
    message = "'_load_config_used' structure too small to include DependentLoadFlags"
    if coff:
        request = "/dependentloadflag:2048"
        toggles = [("/WX", "/WX:NO"), ("-Wx", "-wx:No"), ("/?wX", "/?Wx:nO"), ("-?wx", "-?WX:no")]
    else:
        request = "--dependent-load-flag=2048"
        toggles = [("--fatal-warnings", "--no-fatal-warnings"), ("-fatal-warnings", "-no-fatal-warnings")]
    checks = 0
    for enable, disable in toggles:
        for first, last, fatal in [(enable, disable, False), (disable, enable, True)]:
            flags = [first, request, last]
            expected = ((1, ("error: " + message,), None) if fatal else
                        (0, ("warning: " + message,), (size, 0x91, 0x4000, 0x72)))
            for command in commands:
                actual = link(command, work, bits, coff, obj, flags)
                if actual != expected:
                    raise ValueError((command, bits, flags, actual, expected))
                checks += 1
    return checks


def dependent_load_survey(bald, work):
    inventory = Path(__file__).resolve().parents[1] / "crates/bald-driver-options/tests/data"
    mingw_forms = {tuple(row.split()[1:]) for row in (inventory / "mingw-option-effects.txt").read_text().splitlines()
                   if row.startswith("dependent-load ")}
    if mingw_forms != {("joined", "--dependent-load-flag="), ("separate", "--dependent-load-flag")}:
        raise ValueError(("MinGW dependent-load grammar changed", mingw_forms))
    coff_forms = {word for row in (inventory / "coff-option-effects.txt").read_text().splitlines()
                  if row.startswith("dependent-load-flags ") for word in row.split()[1:]}
    if coff_forms != {"/dependentloadflag", "/dependentloadflag:"}:
        raise ValueError(("COFF dependent-load grammar changed", coff_forms))
    aliases = [word for row in (inventory / "coff-alias-groups.txt").read_text().splitlines()
               if coff_forms.intersection(row.split()) for word in row.split()]
    if not coff_forms.issubset(aliases):
        raise ValueError("missing COFF dependent-load aliases")
    checks = 0
    for coff, flavor in [(True, "lld-link"), (False, "ld.lld")]:
        reference = [reference_lld(flavor)]
        named = work / (flavor + EXE)
        linker_alias(bald, named)
        commands = [[named, "--no-fork"], [bald, "--no-fork"] if coff else [bald, "-flavor", flavor, "--no-fork"]]
        if coff:
            switches = [(("/dependentloadflag:0",), 0), (("/DependentLoadFlag:2048",), 2048),
                        (("/dependentloadflag:0xffff",), 65535)]
        else:
            switches = [(("--dependent-load-flag=0",), 0), (("--dependent-load-flag", "2048"), 2048),
                        (("--dependent-load-flag=0xffff",), 65535)]
        histories = [(), *((event,) for event in switches), *product(switches, repeat=2)]
        for bits in (32, 64):
            end = 0x38 if bits == 32 else 0x50
            for size in (None, end - 1, end, end + 2):
                obj = object_file(work, bits, size)
                for history in histories:
                    flags = [word for event, _ in history for word in event]
                    value = history[-1][1] if history else 0
                    warnings = ()
                    if value and size is None:
                        warnings = ("warning: _load_config_used not found, /dependentloadflag will have no effect",)
                    elif value and size < end:
                        warnings = ("warning: '_load_config_used' structure too small to include DependentLoadFlags",)
                    stored = value if value and size is not None and size >= end else 0x4000
                    expected = 0, warnings, (size, 0x91, stored, 0x72) if size is not None else None
                    for command in [reference, *commands]:
                        actual = link(command, work, bits, coff, obj, flags)
                        if actual != expected:
                            raise ValueError((command, bits, size, flags, actual, expected))
                        checks += 1
                if size == end - 1:
                    checks += check_warning_controls([reference, *commands], work, bits, coff, obj, size)
                if coff and size in (None, end - 1):
                    for clear in (False, True):
                        flags = ["/wx", "/dependentloadflag:2048"]
                        if clear:
                            flags.append("/dependentloadflag:0")
                            expected = 0, (), (size, 0x91, 0x4000, 0x72) if size is not None else None
                        else:
                            message = ("_load_config_used not found, /dependentloadflag will have no effect"
                                       if size is None else "'_load_config_used' structure too small to include DependentLoadFlags")
                            expected = 1, ("error: " + message,), None
                        for command in [reference, *commands]:
                            actual = link(command, work, bits, coff, obj, flags)
                            if actual != expected:
                                raise ValueError((command, bits, size, flags, actual, expected))
                            checks += 1
            # The LLVM personality accepts four prefixes for both the bare name and its joined value.
            if coff:
                for alias in aliases:
                    valued = alias.endswith(":")
                    flags = (alias + "0x800",) if valued else (alias,)
                    expected = ((0, (), (end + 2, 0x91, 2048, 0x72)) if valued else
                                (1, ("error: /dependentloadflag: no argument specified",), None))
                    for command in [reference, commands[0], [bald, "-flavor", flavor, "--no-fork"]]:
                        actual = link(command, work, bits, coff, obj, flags)
                        if actual != expected:
                            raise ValueError((command, bits, flags, actual, expected))
                        checks += 1
                for spelling, reason in [("/dependentloadflag", "no argument specified"),
                                         ("/dependentloadflag:", "no argument specified"),
                                         ("/dependentloadflag:65536", "invalid argument: 65536")]:
                    for flags in [(spelling,), (spelling, "/dependentloadflag:0"), ("/dependentloadflag:1", spelling)]:
                        for command in [reference, *commands]:
                            actual = link(command, work, bits, coff, obj, flags)
                            expected = 1, ("error: /dependentloadflag: " + reason,), None
                            if actual != expected:
                                raise ValueError((command, bits, flags, actual, expected))
                            checks += 1
    return checks


def dependent_load_relinks(work):
    named = work / ("lld-link" + EXE)
    checks = 0
    for bits, clear in product((32, 64), (False, True)):
        directory = work / f"warm-{bits}-{clear}"
        directory.mkdir()
        size = 0x38 if bits == 32 else 0x50
        flags = ["/dependentloadflag:2048"]
        if clear:
            flags.append("/dependentloadflag:0")
        command = [named, "--no-fork", "--stats", "/incremental", "/opt:noref,noicf", "/entry:entry",
                   "/subsystem:console", "/nodefaultlib", "/out:out.exe", *flags, "input.obj"]
        for step, seed in enumerate((0x4000, 0x8123, 0x8123)):
            if step != 2:
                object_file(directory, bits, size, seed).replace(directory / "input.obj")
            run = subprocess.run(command, cwd=directory, capture_output=True, text=True, timeout=20, check=True)
            expected = (size, 0x91, seed if clear else 2048, 0x72)
            if read_config(directory / "out.exe", bits) != expected or "warning:" in run.stderr:
                raise ValueError((bits, clear, step, expected, run.stderr))
            marker = (None, "pe-patch-write:", "null-link:")[step]
            if marker and marker not in run.stderr:
                raise ValueError((bits, clear, step, "missing " + marker, run.stderr))
            checks += 1
    return checks


if __name__ == "__main__":
    with linker_survey(__doc__) as (linker, work):
        links = dependent_load_survey(linker, work)
        print(f"Verified {links} PE links and {dependent_load_relinks(work)} incremental links.")
