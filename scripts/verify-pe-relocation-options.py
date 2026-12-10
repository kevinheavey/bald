"""Compare PE header flags and base relocations under GNU and COFF command-line rules."""

import argparse
from itertools import permutations, product
import os
import shutil
from pathlib import Path
import struct
import subprocess
import tempfile

from reference_lld import EXE, reference_lld


GNU = ("--enable-reloc-section", "--disable-reloc-section", "--dynamicbase", "--disable-dynamicbase",
       "--no-dynamicbase", "--high-entropy-va", "--disable-high-entropy-va", "--no-high-entropy-va",
       "--nxcompat", "--disable-nxcompat", "--no-nxcompat")
COFF = ("/fixed", "/fixed:no", "/dynamicbase", "/dynamicbase:no", "/highentropyva", "/highentropyva:no",
        "/nxcompat", "/nxcompat:no")
CONFLICT = "/fixed must not be specified with /dynamicbase"
ORDER_CONFLICT = "/order and /call-graph-order-file may not be used together"


def pe_fields(image, bits):
    data = image.read_bytes()
    pe, = struct.unpack_from("<I", data, 60)
    optional = pe + 24
    magic, = struct.unpack_from("<H", data, optional)
    characteristics, = struct.unpack_from("<H", data, pe + 22)
    if data[:2] != b"MZ" or data[pe:pe + 4] != b"PE\0\0" or magic != {32: 0x10b, 64: 0x20b}[bits]:
        raise ValueError("wrong PE image type")
    flags, = struct.unpack_from("<H", data, optional + 70)
    return memoryview(data)[optional:], characteristics, flags


def header(image, bits, dll):
    optional, characteristics, flags = pe_fields(image, bits)
    if bool(characteristics & 0x2000) != dll:
        raise ValueError("wrong PE image type")
    directories = 96 if bits == 32 else 112
    rva, size = struct.unpack_from("<II", optional, directories + 5 * 8)
    if bool(rva) != bool(size):
        raise ValueError("inconsistent base-relocation data directory")
    # RELOCS_STRIPPED, HIGH_ENTROPY_VA, DYNAMIC_BASE, NX_COMPAT, relocation directory.
    return bool(characteristics & 1), flags & 0x160, bool(size)


def cases(coff, bits, mingw):
    if mingw:
        # The MinGW wrapper forwards explicit COFF requests after translating
        # its GNU-looking options, including an -Xlink that appeared earlier.
        yield "--disable-reloc-section", "--Xlink=/dynamicbase"
        yield "--Xlink=/dynamicbase", "--disable-reloc-section"
        yield "--disable-reloc-section", "--Xlink=/fixed:no"
        yield "--enable-reloc-section", "--Xlink=/fixed"
        yield "--disable-dynamicbase", "--Xlink=/dynamicbase"
        yield "--Xlink=/dynamicbase", "--disable-dynamicbase"
        yield "--Xlink", "/fixed:no", "--disable-reloc-section"
        yield "--disable-reloc-section", "--Xlink", "/dynamicbase:no"
    # Binutils exposes its high-entropy options only for i386pep.
    events = COFF if coff else tuple(flag for flag in GNU if mingw or bits == 64 or "high-entropy" not in flag)
    yield ()
    yield from ((flag,) for flag in events)
    yield from product(events, repeat=2)
    if coff:
        yield "/?fixed", "-?dynamicbase:no"
        yield "-nxcompat:no", "/?NXCOMPAT"
        yield "/FIXED", "/DYNAMICBASE", "/fixed:no"
        yield "/DYNAMICBASE", "/FIXED", "/dynamicbase:no"
    else:
        yield "--disable-reloc-section", "--dynamicbase", "--disable-dynamicbase"
        if mingw or bits == 64:
            yield "--disable-high-entropy-va", "--disable-reloc-section", "--high-entropy-va"


def link(command, work, obj, bits, dll, flags, coff, read_header=header):
    image = work / ("out.dll" if dll else "out.exe")
    image.unlink(missing_ok=True)
    if coff:
        args = ["/entry:entry", "/subsystem:console", "/nodefaultlib", f"/out:{image.name}"]
        if dll:
            args.append("/dll")
    else:
        args = ["-m", "i386pe" if bits == 32 else "i386pep", "-e", "_entry" if bits == 32 else "entry",
                "--subsystem", "console", "-o", image.name]
        if dll:
            args.append("--shared")
    result = subprocess.run([*command, *args, *flags, obj], cwd=work, capture_output=True, text=True, timeout=20)
    if result.returncode:
        lines = result.stderr.lower().splitlines()
        if result.returncode > 0 and not image.exists() and len(lines) == 1:
            for message in (CONFLICT, ORDER_CONFLICT):
                if lines[0].endswith(": " + message):
                    return message
        raise ValueError(f"{command} {args} {flags}: {result.returncode} {result.stderr.strip()}")
    return read_header(image, bits, dll)


def coff_conflicts(bald, named, work, obj):
    order = "/order:@order.txt"
    graph = "/call-graph-ordering-file:graph.txt"
    (work / "order.txt").write_text("entry\n")
    (work / "graph.txt").write_text("entry entry 5\n")
    switches = ("/fixed", "/dynamicbase", order, graph)
    histories = [history for length in range(5) for history in permutations(switches, length)]
    for disable in ("/fixed:no", "/dynamicbase:no"):
        histories.extend([(*switches, disable), (disable, *switches),
                          ("/fixed", "/dynamicbase", disable), (disable, "/dynamicbase", "/fixed")])
    reference = [reference_lld("lld-link")]
    comparisons = 0
    for flags in histories:
        fixed, dynamic = False, None
        for flag in flags:
            if flag in ("/fixed", "/fixed:no"):
                fixed = flag == "/fixed"
            if flag in ("/dynamicbase", "/dynamicbase:no"):
                dynamic = flag == "/dynamicbase"
        message = None
        if fixed and dynamic:
            message = CONFLICT
        elif order in flags and graph in flags:
            message = ORDER_CONFLICT
        ref = link(reference, work, obj, 64, False, flags, True)
        if (ref if isinstance(ref, str) else None) != message:
            raise ValueError((flags, ref, message))
        for driver in (bald, named):
            actual = link([driver, "--no-fork"], work, obj, 64, False, flags, True)
            if actual != ref:
                raise ValueError((driver, flags, actual, ref))
            comparisons += 1
    return comparisons


def address_header(image, bits, _dll):
    optional, characteristics, protection = pe_fields(image, bits)
    base, = struct.unpack_from("<I", optional, 28) if bits == 32 else struct.unpack_from("<Q", optional, 24)
    return (bool(characteristics & 0x2000), bool(characteristics & 0x20),
            bool(protection & 0x20), bool(protection & 0x100), base)


def coff_address_policy(bald, named, reference, work, obj, bits):
    # Each spelling is labelled with its independent requested effect.
    switches = {"/largeaddressaware": ("large", True), "-LARGEADDRESSAWARE:NO": ("large", False),
                "/highentropyva": ("entropy", True), "/highentropyva:no": ("entropy", False),
                "-NxCompat": ("nx", True), "/nxcompat:no": ("nx", False), "/dll": ("dll", True),
                "/base:0x22000000": ("base", 0x22000000), "/BASE:0x33000000": ("base", 0x33000000)}
    inventory = Path(__file__).resolve().parents[1] / "crates/bald-driver-options/tests/data/coff-option-effects.txt"
    families = {"large-address", "high-entropy", "nx", "dll", "image-base"}
    spellings = {word for line in inventory.read_text().splitlines()
                 if (fields := line.split()) and fields[0] in families for word in fields[1:]}
    sampled = {"/base:" if word.lower().startswith("/base:") else "/" + word[1:].lower() for word in switches}
    if spellings != sampled:
        raise ValueError(("COFF address/protection inventory changed", spellings ^ sampled))
    histories = [(), *((flag,) for flag in switches), *product(switches, repeat=2)]
    histories.extend(permutations(("-LARGEADDRESSAWARE:NO", "/dll", "/base:0x22000000", "/nxcompat:no")))
    comparisons = 0
    for flags in histories:
        requested = dict(large=bits == 64, entropy=True, nx=True, dll=False, base=None)
        requested.update(switches[flag] for flag in flags)
        dll, large = requested["dll"], requested["large"]
        default = ((0x10000000 if dll else 0x400000) if bits == 32 else
                   (0x180000000 if dll else 0x140000000))
        for command, is_reference in [(reference, True), ([named, "--no-fork"], False), ([bald, "--no-fork"], False)]:
            # Bald deliberately keeps low-address x64 executables usable with absolute 32-bit relocations.
            low_exe = bits == 64 and not dll and not large and not is_reference
            preferred = requested["base"] if requested["base"] is not None else (0x400000 if low_exe else default)
            expected = dll, large, bits == 64 and requested["entropy"], requested["nx"], preferred
            # Automatic driver selection uses the ordinary COFF slash grammar.
            words = flags
            if command[0] == bald:
                words = tuple("/" + word[1:] if word.startswith("-") else word for word in flags)
            actual = link(command, work, obj, bits, False, words, True, address_header)
            if actual != expected:
                raise ValueError((command, bits, flags, actual, expected))
            comparisons += 1
    return comparisons


def gnu_header_switches(bald, named, reference, work, obj, bits):
    options = {"forceinteg": 0x0080, "no-isolation": 0x0200, "no-seh": 0x0400,
               "no-bind": 0x0800, "wdmdriver": 0x2000, "tsaware": 0x8000}
    switches = {f"--{prefix}{name}": (mask, enabled) for name, mask in options.items()
                for prefix, enabled in [("", True), ("disable-", False)]}
    inventory = Path(__file__).resolve().parents[1] / "crates/bald-driver-options/tests/data/gnu-pe-option-effects.txt"
    families = {"force-integrity", "isolation", "exception-handling", "bound-imports", "wdm-driver", "terminal-server"}
    names = {name for line in inventory.read_text().splitlines()
             if (row := line.split()) and row[0] in families for name in row[1:]}
    tested = {flag[2:] for flag in switches}
    if names != tested:
        raise ValueError(("GNU PE header spelling inventory changed", names ^ tested))
    mask = sum(options.values())

    def fields(image, width, dll):
        _, file_flags, flags = pe_fields(image, width)
        if bool(file_flags & 0x2000) != dll:
            raise ValueError(("incorrect image kind", width, dll))
        return flags & mask

    count = 0
    for dll in [False, True]:
        default = link(reference, work, obj, bits, dll, (), False, fields)
        count += 1
        histories = [(), *((flag,) for flag in switches), *product(switches, repeat=2)]
        histories += [(flag[1:],) for flag in switches]
        histories += [tuple("--" + name for name in options), tuple("-disable-" + name for name in options)]
        for flags in histories:
            expected = default
            for flag in flags:
                bit, on = switches["--" + flag.lstrip("-")]
                expected = expected | bit if on else expected & ~bit
            for command in [reference, [named, "--no-fork"], [bald, "--no-fork"]]:
                if not flags and command == reference:
                    continue
                actual = link(command, work, obj, bits, dll, flags, False, fields)
                if actual != expected:
                    raise ValueError((command, bits, dll, flags, actual, expected))
                count += 1
    return count


def reference_spelling(flag, coff, mingw):
    # BFD calls all three negatives --disable-*. LLVM accepts --no-dynamicbase.
    if not coff and (not mingw or flag != "--no-dynamicbase"):
        return flag.replace("--no-", "--disable-", 1)
    return flag


def survey(bald, bfd, work):
    count = 0
    failures = []
    conflict_checks = 0
    address_checks = 0
    gnu_header_checks = 0
    for bits, target in [(32, "i686-windows-msvc"), (64, "x86_64-windows-msvc")]:
        obj = work / f"entry{bits}.obj"
        source = "int value = 7; int *volatile pointer = &value; int entry(void) { return *pointer; }"
        subprocess.run(["clang", "--target=" + target, "-O1", "-ffunction-sections", "-x", "c", "-c", "-", "-o", obj],
                       input=source, text=True, check=True)
        for driver in ("gnu-pe", "lld-link", "ld.lld"):
            coff = driver == "lld-link"
            mingw = driver == "ld.lld"
            reference = [bfd if driver == "gnu-pe" else reference_lld(driver)]
            alias = work / (("x86_64-w64-mingw32-ld.bfd" if driver == "gnu-pe" else driver) + EXE)
            if not alias.exists():
                if os.name == "nt":
                    shutil.copy2(bald, alias)
                else:
                    alias.symlink_to(bald)
            if driver == "gnu-pe":
                gnu_header_checks += gnu_header_switches(bald, alias, reference, work, obj, bits)
            if coff:
                address_checks += coff_address_policy(bald, alias, reference, work, obj, bits)
            if coff and bits == 64:
                conflict_checks = coff_conflicts(bald, alias, work, obj)
            for dll, flags in product((False, True), cases(coff, bits, mingw)):
                reference_flags = tuple(reference_spelling(flag, coff, mingw) for flag in flags)
                expected = link(reference, work, obj, bits, dll, reference_flags, coff)
                if not flags and (expected == CONFLICT or not expected[2]):
                    raise ValueError(f"{reference} fixture produced no base relocation")
                # Question-mark prefixes belong to the explicit LLVM COFF grammar.
                # The automatic personality accepts the ordinary MSVC slash spellings.
                llvm_prefix = coff and any(flag.startswith(("/?", "-?")) for flag in flags)
                universal = [bald, "-flavor", driver] if mingw or llvm_prefix else [bald]
                for command in ([alias, "--no-fork"], [*universal, "--no-fork"]):
                    actual = link(command, work, obj, bits, dll, flags, coff)
                    count += 1
                    if actual != expected:
                        failures.append((command[0].name, bits, dll, flags, actual, expected))
    if failures:
        raise ValueError(f"{len(failures)} of {count} comparisons differed; first cases: {failures[:8]}")
    return count, conflict_checks, address_checks, gnu_header_checks


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linker", type=Path, required=True)
    parser.add_argument("--gnu-ld", default=os.environ.get("BALD_REFERENCE_GNU_LD", "ld.bfd"))
    args = parser.parse_args()
    bfd = shutil.which(args.gnu_ld)
    if bfd is None:
        parser.error(f"missing GNU ld: {args.gnu_ld}")
    with tempfile.TemporaryDirectory() as directory:
        count, conflict_checks, address_checks, gnu_header_checks = survey(
            args.linker.resolve(strict=True), Path(bfd).resolve(), Path(directory))
    print(f"Verified {count} PE relocation-policy comparisons, {conflict_checks} COFF diagnostic comparisons and {address_checks} COFF address-policy links.")
    print(f"Verified {gnu_header_checks} GNU PE header-policy links.")
