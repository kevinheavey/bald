"""Check automatic backend selection, archive evidence, bitcode ambiguity and explicit flavor ordering."""
import argparse
import errno
import shutil
from itertools import product
from pathlib import Path
import os
import struct
import subprocess
import tarfile
import tempfile

from macho_verify import LC_MAIN, MachO
from pe_verify import Checker as PeChecker, Image as PeImage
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


def input_version_diagnostics(linker, work):
    work.mkdir()
    for name, target in (("macho", "arm64-apple-macos11"), ("elf", "x86_64-linux-gnu"),
                         ("coff", "x86_64-windows-msvc"), ("wasm", "wasm32")):
        subprocess.run(["clang", "--target=" + target, "-x", "c", "-c", "-", "-o", name],
                       cwd=work, input=b"int entry(void){return 3;}", check=True)
    for name, members in (("empty.a", []), ("macho.a", ["macho"]), ("elf.a", ["elf"])):
        subprocess.run(["llvm-ar", "rcs", name, *members], cwd=work, check=True)
    (work / "opaque").write_text("unrecognized input")
    reference = reference_lld("ld64.lld")
    inventory = Path(__file__).resolve().parents[1] / "crates/bald-driver-options/tests/data/macho-option-effects.txt"
    names = [name for line in inventory.read_text().splitlines() if line.startswith("dylib-version separate ")
             for name in line.split()[2:]]
    if not names:
        raise ValueError("missing dylib-version spellings")

    def failure(command, args, reference=False):
        out = work / "rejected"
        out.unlink(missing_ok=True)
        result = subprocess.run([*command, "-o", out, *args], cwd=work, capture_output=True, text=True, timeout=20)
        prefix = ": error: " if reference else ": error[invalid-invocation]: "
        lines = result.stderr.splitlines()
        if result.returncode != 1 or result.stdout or out.exists() or not lines or prefix not in lines[0]:
            raise ValueError((command, args, result.returncode, result.stdout, result.stderr))
        # Bald renders additional lines of a single diagnostic without a second prefix.
        return tuple(line.split(prefix, 1)[-1] for line in lines)

    bald = [linker, "--no-fork"]
    comparisons = 0
    controls = 0
    for flag in names:
        for version in ([flag, "bad"], ["-undefined", "suppress", flag, "bad"], [flag], [flag, "-help"]):
            ref = failure([reference], ["-arch", "arm64", "macho", *version], reference=True)
            if ref[-2:] != ("must specify -platform_version", "missing or unsupported -arch arm64"):
                raise ValueError((version, ref))
            # As Apple's ld, Bald only checks the numbers of another output's versions.
            wanted = tuple(line.replace(": only valid with -dylib", ": malformed version") for line in ref[:-1])
            for inputs in (["macho"], ["macho", "elf"], ["opaque", "macho"], ["empty.a", "macho.a"],
                           ["--remap-inputs=elf=macho", "elf"], ["--remap-inputs=wasm=macho", "wasm"],
                           ["macho", "wasm"], ["-framework", "Unavailable"]):
                for args in ([*inputs, *version], [*version, *inputs]) if len(version) > 1 else ([*inputs, *version],):
                    actual = failure(bald, args)
                    if actual != wanted:
                        raise ValueError((args, actual, wanted))
                    comparisons += 1
        # Bald's partial linker infers its architecture and still checks the version.
        args = ["-r", "macho.a", flag, "bad"]
        if failure(bald, args) != (f"{flag} bad: malformed version",):
            raise ValueError(args)
        controls += 1
        for inputs in ([], ["elf"], ["coff"], ["elf.a"], ["elf", "macho"], ["missing"], ["opaque"],
                       ["empty.a"], ["-b", "binary", "macho"], ["/machine:x64", "macho"],
                       ["--remap-inputs=macho=elf", "macho"]):
            args = [*inputs, flag, "bad"]
            if failure(bald, args) != (f"{flag} bad: malformed version",):
                raise ValueError(args)
            controls += 1
        for inputs, option in ((["wasm"], flag), (["wasm", "macho"], flag),
                               (["--remap-inputs=elf=wasm", "elf"], "--remap-inputs=elf=wasm")):
            args = [*inputs, flag, "bad"]
            if failure(bald, args) != (f"unsupported WebAssembly option: {option}",):
                raise ValueError(args)
            controls += 1
        # Only the winning operand is validated. A successful generic parse
        # must still reach the ELF partial linker after a malformed predecessor.
        image = work / "replaced.o"
        image.unlink(missing_ok=True)
        args = [*bald, "-r", flag, "bad", flag, "1", "elf", "-o", image]
        linked = subprocess.run(args, cwd=work, capture_output=True, timeout=20)
        if (linked.returncode or linked.stdout or linked.stderr or image_format(image) != "elf"
                or struct.unpack_from("<H", image.read_bytes(), 16)[0] != 1):
            raise ValueError((args, linked.returncode, linked.stderr))
        controls += 1
    return comparisons, controls


def native_entry_selection(linker, work):
    """Read the instructions at the entry address recorded in each finished image."""
    work.mkdir()
    asm = b".text\n.globl _early,_late\n_early: mov $23,%eax\nret\n_late: mov $47,%eax\nret\n"
    total = 0
    for name, target, defaults in (
            ("ld64.lld", "x86_64-apple-macos11", ["-arch", "x86_64", "-platform_version", "macos", "11", "11"]),
            ("lld-link", "x86_64-windows-msvc", ["/nodefaultlib", "/subsystem:console"]),
            ("ld.lld", "x86_64-windows-gnu", ["-m", "i386pep", "--subsystem", "console"]),
            ("ld.bfd", "x86_64-windows-gnu", ["-m", "i386pep", "--subsystem", "console"])):
        case = work / name
        case.mkdir()
        subprocess.run(["clang", "--target=" + target, "-x", "assembler", "-c", "-", "-o", "entry.o"],
                       cwd=case, input=asm, check=True)
        if name == "ld64.lld":
            (case / "libSystem.tbd").write_text(
                "--- !tapi-tbd\ntbd-version: 4\ntargets: [ x86_64-macos ]\n"
                "install-name: /usr/lib/libSystem.B.dylib\nexports:\n"
                "  - targets: [ x86_64-macos ]\n    symbols: [ dyld_stub_binder ]\n...\n")
            defaults = [*defaults, "-L.", "-lSystem"]
        named = case / name
        named.symlink_to(linker)
        ref = shutil.which(name) if name == "ld.bfd" else reference_lld(name)
        commands = [ref, named]
        if name != "ld.bfd":
            automatic = case / "bald"
            automatic.symlink_to(linker)
            commands.append(automatic)
        for history in (("_early",), ("_late",), ("_early", "_late"), ("_late", "_early")):
            flags = []
            for symbol in history:
                flags.extend(["/entry:" + symbol] if name == "lld-link" else ["-e", symbol])
            for words in ([*flags, "entry.o"], ["entry.o", *flags]):
                for command in commands:
                    output = case / "image"
                    output.unlink(missing_ok=True)
                    destination = ["/out:image"] if name == "lld-link" else ["-o", "image"]
                    result = subprocess.run([command, *defaults, *words, *destination], cwd=case,
                                            capture_output=True, timeout=10)
                    if result.returncode or result.stderr or result.stdout:
                        raise ValueError((command, words, result.stdout, result.stderr))
                    data = output.read_bytes()
                    if name == "ld64.lld":
                        [(at, _)] = MachO(data).command(LC_MAIN)
                        offset, = struct.unpack_from("<Q", data, at + 8)
                        code = data[offset:offset + 6]
                    else:
                        image = PeImage(data)
                        code = PeChecker(image).read(image.entry, 6)
                    expected = 23 if history[-1] == "_early" else 47
                    if code != b"\xb8" + struct.pack("<I", expected) + b"\xc3":
                        raise ValueError((command, words, code, expected))
                    total += 1
    return total


def macho_rpaths(image):
    data = image.read_bytes()
    if data[:4] != b"\xcf\xfa\xed\xfe":
        raise ValueError("expected a 64-bit little-endian Mach-O image")
    count, size = struct.unpack_from("<II", data, 16)
    position = 32
    paths = []
    for _ in range(count):
        cmd, length = struct.unpack_from("<II", data, position)
        if length < 8 or position + length > 32 + size:
            raise ValueError("invalid Mach-O load command")
        if cmd == 0x8000001c:  # LC_RPATH
            offset, = struct.unpack_from("<I", data, position + 8)
            value = data[position + offset:position + length]
            paths.append(value[:value.index(0)])
        position += length
    return paths


def native_response_links(linker, work):
    if os.name != "posix":
        return 0
    work.mkdir()
    native = os.fsdecode(b"list \xff")
    try:
        (work / native).touch()
    except OSError as error:
        if error.errno == errno.EILSEQ:
            return 0
        raise
    bad, checked = [], 0
    for fmt, target in (("elf", "x86_64-linux-gnu"), ("coff", "x86_64-windows-msvc"),
                        ("macho", "arm64-apple-macos11"), ("wasm", "wasm32")):
        for name, source in (("anchor", "int clash(void){return 1;} extern int payload(void); int entry(void){return payload();}"),
                             ("good", "int payload(void){return 2;}"),
                             ("bad", "int payload(void){return 3;} int clash(void){return 4;}")):
            subprocess.run(["clang", "--target=" + target, "-x", "c", "-c", "-", "-o", name + ".o"],
                           cwd=work, input=source.encode(), check=True)
        reference, *flags = reference_output(fmt, "_entry" if fmt == "macho" else "entry", "image")
        named = work / Path(reference).name
        named.symlink_to(linker)
        for spelling, nested, contents in product(("list", native), (False, True), (None, "good.o", "bad.o")):
            # Both routes can open a real object. The losing route deliberately
            # gives the opposite outcome, so a successful link identifies the winner.
            shutil.copyfile(work / ("bad.o" if contents == "good.o" else "good.o"), work / ("@" + spelling))
            response = work / spelling
            response.unlink(missing_ok=True)
            if contents is not None:
                response.write_text(contents)
            reference_word = "@" + spelling
            if nested:
                (work / "outer.rsp").write_bytes(b'"' + os.fsencode(reference_word) + b'"')
                reference_word = "@outer.rsp"
            for force in ((False, True) if fmt == "macho" else (False,)):
                inputs = ["anchor.o", *(["-force_load"] if force else []), reference_word]
                for driver in (reference, named, linker):
                    image = work / "image"
                    image.unlink(missing_ok=True)
                    run = subprocess.run([driver, *flags, *inputs], cwd=work, capture_output=True, timeout=20)
                    checked += 1
                    if contents == "bad.o":
                        diagnostic = run.stderr.lower()
                        ok = (run.returncode > 0 and not image.exists() and b"clash" in diagnostic
                              and (b"duplicate" in diagnostic or b"multiple definition" in diagnostic))
                    else:
                        ok = run.returncode == 0 and image.exists() and image_format(image) == fmt
                    if not ok:
                        bad.append((fmt, os.fsencode(spelling), nested, contents, force, str(driver), run.stderr[:200]))
        if fmt == "macho":
            for spelling, nested, readable in product(("list", native), (False, True), (False, True)):
                response = work / spelling
                response.unlink(missing_ok=True)
                reference_word = "@" + spelling
                expected = os.fsencode(reference_word)
                if readable:
                    expected = b"@loader_path/chosen"
                    response.write_bytes(expected)
                if nested:
                    (work / "outer.rsp").write_bytes(b'"' + os.fsencode(reference_word) + b'"')
                    reference_word = "@outer.rsp"
                for driver in (reference, named, linker):
                    image = work / "image"
                    image.unlink(missing_ok=True)
                    run = subprocess.run([driver, *flags, "anchor.o", "good.o", "-rpath", reference_word],
                                         cwd=work, capture_output=True, timeout=20)
                    checked += 1
                    actual = macho_rpaths(image) if run.returncode == 0 and image.is_file() else []
                    if actual != [expected]:
                        bad.append(("LC_RPATH", os.fsencode(spelling), nested, readable, str(driver), actual, run.stderr[:200]))
    if bad:
        raise ValueError(f"{len(bad)} of {checked} response links disagreed; first cases: {bad[:6]!r}")
    return checked



def replay_native_operands(driver, work, fmt, flags, role):
    name = os.fsdecode(b"--output=x\xfe")
    if role == "output":
        words = ["entry.o", "-o", name]
    elif role == "short-output":
        (work / "capture-out").mkdir(exist_ok=True)
        words = ["entry.o", "-ocapture-out/" + name]
    elif role == "archive":
        shutil.copyfile(work / "member.a", work / name)
        words = ["entry.o", "-force_load", name]
    else:
        shutil.copyfile(work / "member.o", work / name)
        words = ["entry.o", "--", name]
    out = name if role in ("output", "short-output") else "image"
    (work / "capture.tar").unlink(missing_ok=True)
    subprocess.run([driver, *flags, "--reproduce=capture.tar", *words], cwd=work, check=True, capture_output=True)
    with tempfile.TemporaryDirectory() as directory:
        dest = Path(directory)
        with tarfile.open(work / "capture.tar") as capture:
            capture.extractall(dest, filter="data")
        replay = dest / "capture"
        subprocess.run([driver, "@response.txt"], cwd=replay, check=True, capture_output=True)
        if image_format(replay / out) != fmt:
            raise ValueError((fmt, role, os.fsencode(out)))
        if role == "archive":
            symbols = subprocess.check_output(["llvm-nm", replay / out])
            if not any(row.split()[-2:] == [b"T", b"_forced"] for row in symbols.splitlines()):
                raise ValueError("replay lost the force-loaded archive member")
    return 2


def short_output_links(linker, named, reference, flags, fmt, work):
    checked, failures = 0, []
    for suffix, nested in product((b"x", b"=x", b"x\xff", b"=x\xfe", b"x=y\xff", b"--bald-internal-native-file=00\xff"), (False, True)):
        word = b"-o" + suffix
        expected_output = work / os.fsdecode(suffix)
        image = work / "image"
        if nested:
            (work / "short.rsp").write_bytes(word)
        for driver in (reference, named, linker):
            if fmt == "coff" and driver == linker:
                continue  # The universal driver has its own unknown-option policy.
            expected_output.unlink(missing_ok=True)
            image.unlink(missing_ok=True)
            run = subprocess.run([driver, *flags, "entry.o", "@short.rsp" if nested else word],
                                 cwd=work, capture_output=True, timeout=20)
            if fmt == "elf" and driver == linker and suffix.startswith(b"="):
                # The automatic ELF driver uses GNU abbreviation rules. A literal
                # leading equal sign triggers the same diagnostic for ASCII paths.
                ok = run.returncode > 0 and word in run.stderr and b"ambiguous" in run.stderr
                ok = ok and not expected_output.exists() and not image.exists()
            elif fmt in ("elf", "wasm"):
                ok = (run.returncode == 0 and expected_output.is_file() and image_format(expected_output) == fmt
                      and not image.exists())
            else:
                ok = word in run.stderr and not expected_output.exists()
                if fmt == "coff":
                    ok = ok and run.returncode == 0 and image.is_file() and image_format(image) == fmt
                else:
                    ok = ok and run.returncode > 0 and not image.exists()
            checked += 1
            if not ok:
                failures.append((fmt, suffix, nested, str(driver), run.returncode, run.stderr[:120]))
    return checked, failures


def competing_output_links(linker, named, reference, flags, fmt, work):
    spellings = {
        "coff": ((b"/out:",), (b"-OuT:",)),
        "macho": ((b"-o", b""),),
        "elf": ((b"-o", b""), (b"-o",), (b"--output=",)),
        "wasm": ((b"-o", b""), (b"-o",)),
    }[fmt]
    names = (b"result-\xfe", b"result-\xff")
    destinations = [work / os.fsdecode(name) for name in names]
    fallback = work / "image"
    count, failures = 0, []
    for forms in product(spellings, repeat=2):
        for from_response in product((False, True), repeat=2):
            arguments = []
            for index, (form, name) in enumerate(zip(forms, names)):
                words = [*form[:-1], form[-1] + name]
                if from_response[index]:
                    rsp = work / f"selection-{index}.rsp"
                    rsp.write_bytes(b" ".join(words))
                    words = ["@" + rsp.name]
                arguments.append(words)
            for driver in (reference, named, linker):
                for path in [fallback, *destinations]:
                    path.unlink(missing_ok=True)
                run = subprocess.run([driver, *flags, *arguments[0], "entry.o", *arguments[1]],
                                     cwd=work, capture_output=True, timeout=20)
                count += 1
                if (run.returncode or fallback.exists() or destinations[0].exists()
                        or not destinations[1].is_file() or image_format(destinations[1]) != fmt):
                    failures.append((fmt, forms, from_response, str(driver), run.returncode, run.stderr[:160]))
    return count, failures


def pe_default_output_links(linker, named, reference, work):
    objects = work / "coff-inputs"
    objects.mkdir()
    native = os.fsdecode(b"n\xfd")
    shutil.copyfile(work / "entry.o", objects / (native + ".obj"))
    shutil.copyfile(work / "member.o", objects / "text.obj")
    common = ["/entry:entry", "/nodefaultlib", "/subsystem:console"]
    count, failures = 0, []
    modes = [(".exe", []), (".sys", ["/driver"]), (".dll", ["/dll", "/export:entry"]),
             (".dll", ["/dll", "/export:entry", "/noimplib"])]
    inputs = [(native,), (native, "text"), ("text", native)]
    for (extension, flags), objects_in_order, explicit, response in product(modes, inputs, (False, True), (False, True)):
        words = [*common, *flags, *(f"../coff-inputs/{stem}.obj" for stem in objects_in_order)]
        if explicit:
            words.append("/out:chosen.bin")
        image_name = "chosen.bin" if explicit else objects_in_order[0] + extension
        library = None
        if "/export:entry" in flags and "/noimplib" not in flags:
            library = Path(image_name).with_suffix(".lib").name
        expected = {image_name} if library is None else {image_name, library}
        for driver in (reference, named, linker):
            with tempfile.TemporaryDirectory(dir=work) as directory:
                cwd = Path(directory)
                args = words
                if response:
                    (cwd / "case.rsp").write_bytes(b" ".join(map(os.fsencode, words)))
                    args = ["@case.rsp"]
                run = subprocess.run([driver, *args], cwd=cwd, capture_output=True, timeout=20)
                count += 1
                created = {item.name for item in cwd.iterdir() if item.name != "case.rsp"}
                if run.returncode or created != expected or image_format(cwd / image_name) != "coff":
                    failures.append((str(driver), flags, objects_in_order, explicit, response, created, run.stderr[:160]))
                elif library and not (cwd / library).read_bytes().startswith(b"!<arch>\n"):
                    failures.append((str(driver), os.fsencode(library), "invalid import library"))
    return count, failures


def macho_ignored_operands(linker, work):
    work.mkdir()
    named = work / ("ld64.lld.exe" if os.name == "nt" else "ld64.lld")
    if os.name == "nt":
        shutil.copyfile(linker, named)
    else:
        named.symlink_to(linker)
    subprocess.run(["clang", "--target=arm64-apple-macos11", "-x", "c", "-c", "-", "-o", work / "entry.o"],
                   input=b"int entry(void) { return 7; }", check=True)
    words = {
        1: ("-A", "-Y", "-stack_addr", "-dtrace", "-segment_order", "-segalign", "-dot", "-read_only_relocs",
            "-sect_diff_relocs", "-force_symbols_not_weak_list", "-force_symbols_weak_list", "-interposable_list"),
        2: ("-move_to_rw_segment", "-move_to_ro_segment", "-section_order", "-segaddr", "-seg_page_size",
            "-sectobjectsymbols"),
    }
    image = work / "out.dylib"
    count = 0
    for driver in ([linker, "--no-fork"], [named, "--no-fork"], [reference_lld("ld64.lld")]):
        base = [*driver, "-arch", "arm64", "-platform_version", "macos", "11", "11", "-dylib", "-o", image.name]
        subprocess.run([*base, "entry.o"], cwd=work, check=True, capture_output=True, timeout=25)
        baseline = image.read_bytes()
        if image_format(image) != "macho":
            raise ValueError((base, "unexpected baseline"))
        count += 1
        for arity, flags in words.items():
            for flag in flags:
                owned = [flag, *(["-fatal_warnings"] * arity)]
                for argv in ([*owned, "entry.o"], ["entry.o", *owned]):
                    image.unlink(missing_ok=True)
                    result = subprocess.run([*base, *argv], cwd=work, capture_output=True, text=True, timeout=25)
                    warning = next((line.partition("warning: ")[2] for line in result.stderr.splitlines()
                                    if "warning: " in line and flag in line), None)
                    if result.returncode or not warning or image.read_bytes() != baseline:
                        raise ValueError((driver, argv, result.returncode, result.stderr))
                    count += 1
                for supplied in [*range(arity), arity + 1]:
                    image.unlink(missing_ok=True)
                    argv = [*base, "entry.o", flag, *(["-fatal_warnings"] * supplied)]
                    result = subprocess.run(argv, cwd=work, capture_output=True, text=True, timeout=25)
                    missing = "requires an argument" in result.stderr or "missing argument" in result.stderr
                    if (result.returncode <= 0 or flag not in result.stderr or image.exists()
                            or missing != (supplied < arity)
                            or (supplied > arity and f"error: {warning}" not in result.stderr)):
                        raise ValueError((argv, result.returncode, result.stderr))
                    count += 1
    return count


def native_operand_links(linker, work):
    if os.name != "posix":
        return 0, 0, 0
    work.mkdir()
    probe = work / os.fsdecode(b"-n\xff")
    try:
        probe.touch()
        probe.unlink()
    except OSError as error:
        if error.errno == errno.EILSEQ:
            return 0, 0, 0
        raise
    failures, checked, competing, defaults = [], 0, 0, 0
    cases = (("elf", "x86_64-linux-gnu"), ("macho", "arm64-apple-macos11"),
             ("coff", "x86_64-windows-msvc"), ("wasm", "wasm32"))
    for fmt, target in cases:
        for source, obj in ((b"int entry(void){return 0;}", "entry.o"),
                            (b"int forced(void){return 2;}", "member.o")):
            subprocess.run(["clang", "--target=" + target, "-x", "c", "-c", "-", "-o", obj],
                           cwd=work, input=source, check=True)
        archive = work / "member.a"
        archive.unlink(missing_ok=True)
        subprocess.run(["llvm-ar", "rcs", archive, "member.o"], cwd=work, check=True)
        reference, *flags = reference_output(fmt, "_entry" if fmt == "macho" else "entry", "image")
        named = work / Path(reference).name
        named.symlink_to(linker)
        for role in (["output", "unknown", "force_load", "rpath"] if fmt == "macho" else ["output", "unknown"]):
            names = (b"-n\xff",) if role == "unknown" else (b"-n\xff", b"--output=x\xfe", b"-OuT:x\xff", b"--rpath=x\xfd")
            for raw, nested in product(names, (False, True)):
                name = os.fsdecode(raw)
                if role == "output":
                    tail = ["/out:" + name] if fmt == "coff" else ["-o", name]
                elif role == "force_load":
                    shutil.copyfile(archive, work / name)
                    tail = ["-force_load", name]
                elif role == "rpath":
                    tail = ["-rpath", name]
                else:
                    tail = [name]
                if nested:
                    (work / "operand.rsp").write_bytes(b" ".join(os.fsencode(w) for w in tail))
                    tail = ["@operand.rsp"]
                # The universal driver's default unknown-option policy is independent
                # of its selected image format. Check that policy via its named drivers.
                for driver in ((reference, named) if role == "unknown" else (reference, named, linker)):
                    image = work / "image"
                    image.unlink(missing_ok=True)
                    out = work / name if role == "output" else image
                    out.unlink(missing_ok=True)
                    run = subprocess.run([driver, *flags, "entry.o", *tail], cwd=work, capture_output=True, timeout=20)
                    checked += 1
                    if role == "unknown":
                        ok = (run.returncode == 0) == (fmt == "coff") and raw in run.stderr
                        ok = ok and (image.is_file() and image_format(image) == fmt if fmt == "coff" else not image.exists())
                    else:
                        ok = run.returncode == 0 and out.is_file() and image_format(out) == fmt
                        if ok and role == "output":
                            ok = not image.exists()
                        if ok and role == "rpath":
                            ok = macho_rpaths(out) == [raw]
                        if ok and role == "force_load":
                            symbols = subprocess.check_output(["llvm-nm", out])
                            ok = any(row.split()[-2:] == [b"T", b"_forced"] for row in symbols.splitlines())
                    if not ok:
                        failures.append((fmt, role, raw, nested, str(driver), run.returncode, run.stderr[:160]))
        short_count, short_failures = short_output_links(linker, named, reference, flags, fmt, work)
        checked += short_count
        failures.extend(short_failures)
        precedence_count, precedence_failures = competing_output_links(linker, named, reference, flags, fmt, work)
        competing += precedence_count
        failures.extend(precedence_failures)
        if fmt == "coff":
            defaults, default_failures = pe_default_output_links(linker, named, reference, work)
            failures.extend(default_failures)
        replay_roles = {"macho": ("archive", "output"), "wasm": ("tail", "short-output"),
                        "elf": ("short-output",)}.get(fmt, ())
        for role in replay_roles:
            try:
                checked += replay_native_operands(named, work, fmt, flags, role)
            except subprocess.CalledProcessError as error:
                failures.append((fmt, "replay", role, error.returncode, error.stderr))
    if failures:
        raise ValueError(f"{len(failures)} native operand cases failed; first cases: {failures[:8]!r}")
    return checked, competing, defaults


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


def required_archive_links(linker, work, archives, empty):
    # The loose entry calls a symbol in the archive. A second provider
    # deliberately clashes with the loose object if its member is extracted.
    checked = 0
    out = work / "required-output"
    for fmt, target in (("elf", "x86_64-linux-gnu"), ("coff", "x86_64-windows-msvc"),
                        ("macho", "arm64-apple-macos11"), ("wasm", "wasm32")):
        for stem, body in [
            ("caller", "extern int payload(void); int clash(void){return 1;} int entry(void){return payload();}"),
            ("supply", "int payload(void){return 17;}"),
            ("conflict", "int payload(void){return 17;} int clash(void){return 2;}"),
        ]:
            subprocess.run(["clang", "--target=" + target, "-x", "c", "-c", "-", "-o", stem],
                           cwd=work, input=body.encode(), check=True)
        name = "_entry" if fmt == "macho" else "entry"
        platform = ["-static", "-platform_version", "macos", "11", "11"] if fmt == "macho" else []
        drivers = ([linker, "--no-fork", *platform, "-e", name, "-o", out.name], reference_output(fmt, name, out.name))
        for provider, thin in product(("supply", "conflict"), (False, True)):
            archive = work / "needed"
            archive.unlink(missing_ok=True)
            subprocess.run(["llvm-ar", "rcsT" if thin else "rcs", archive.name, provider], cwd=work, check=True)
            for distractor, archive_first, padding in product(archives, (False, True), (0, 16)):
                inputs = [distractor, "caller"] if archive_first else ["caller", distractor]
                for driver in drivers:
                    out.unlink(missing_ok=True)
                    args = [*driver, *([empty] * padding), *inputs, archive.name]
                    run = subprocess.run(args, cwd=work, capture_output=True, timeout=20)
                    if provider == "supply":
                        ok = run.returncode == 0 and out.is_file() and image_format(out) == fmt
                    else:
                        diagnostic = run.stderr.lower()
                        ok = (run.returncode > 0 and not out.exists() and b"clash" in diagnostic
                              and (b"duplicate" in diagnostic or b"multiple definition" in diagnostic))
                    if not ok:
                        raise ValueError((fmt, provider, thin, args, run.returncode, run.stderr[:400]))
                    checked += 1
    return checked


def check_binary_output(work, output, payloads, alignment):
    if image_format(output) != "elf":
        raise ValueError(f"binary input changed the backend for {output}")
    dump = work / "raw-data"
    dump.unlink(missing_ok=True)
    subprocess.run(["llvm-objcopy", "--dump-section", ".data=" + dump.name, output.name, "raw-copy"],
                   cwd=work, check=True, capture_output=True)
    data = dump.read_bytes()
    rows = subprocess.check_output(["llvm-nm", "--format=posix", output], text=True).splitlines()
    symbols = {row.split()[0]: row.split()[1:3] for row in rows}
    if symbols.get("entry", [None])[0] != "T":
        raise ValueError(f"missing entry function in {output}")
    consumed = 0
    for name, expected in payloads:
        start, end, size = (int(symbols[f"_binary_{name}_{key}"][1], 16) for key in ("start", "end", "size"))
        # Bald uses BFD's byte alignment. Pinned x86-64 ld.lld aligns each binary input to eight.
        aligned = (consumed + alignment - 1) // alignment * alignment
        if (start != aligned or any(data[consumed:start]) or size != len(expected)
                or end != start + size or data[start:end] != expected):
            raise ValueError(f"incorrect extent or bytes for {name} in {output}")
        consumed = end
    if consumed != len(data):
        raise ValueError(f"unaccounted data in {output}")


def binary_payload_links(linker, work, objects, empty):
    # This scope must survive backend selection. A foreign object is input data
    # here, and its byte contents and the ELF entry must both survive the link.
    output = work / "raw-output"
    blob = work / "blob"
    checked = 0
    for obj in objects.values():
        original = obj.read_bytes()
        blob.write_bytes(original)
        for joined, raw_first, padding in product((False, True), (False, True), (0, 16)):
            scoped = ["--format=binary", blob.name, "--format=default"] if joined else [
                "-b", "binary", blob.name, "-b", "elf"]
            loose = objects["elf"].name
            words = [*scoped, loose] if raw_first else [loose, *scoped]
            for driver in (linker, reference_lld("ld.lld")):
                output.unlink(missing_ok=True)
                args = [driver, "-r", *([empty] * padding), *words, "-o", output.name]
                subprocess.run(args, cwd=work, capture_output=True, check=True, timeout=20)
                check_binary_output(work, output, [(blob.name, original)], 1 if driver == linker else 8)
                checked += 1
    return checked


def check_dispatch_error(args, work, output, expected):
    previous = output.read_bytes()
    run = subprocess.run(args, cwd=work, capture_output=True, timeout=20)
    if (run.returncode != 1 or expected not in run.stderr.partition(b"\n")[0]
            or output.read_bytes() != previous):
        raise ValueError((args, expected, run.returncode, run.stderr[:400]))


def missing_header_links(linker, work, objects):
    # Each backend has a different observable outcome for the same words.
    errors = {
        "elf": ["cannot open absent-a.obj", "cannot open absent-b.obj"],
        "coff": ["--export-dynamic is not supported for PE targets", "cannot open absent-a.obj"],
        "macho": ["must specify -platform_version"],
        "wasm": ["no output file specified"],
    }
    output = work / "a.out"
    previous = b"prior default output"
    for fmt, slot in product(objects, range(3)):
        inputs = ["absent-a.obj", "absent-b.obj"]
        inputs.insert(slot, objects[fmt].name)
        output.write_bytes(previous)
        result = subprocess.run([linker, "--no-fork", "--export-dynamic", *inputs], cwd=work,
                                capture_output=True, text=True, timeout=20)
        lines = result.stderr.splitlines()
        if (result.returncode != 1 or result.stdout or len(lines) != len(errors[fmt])
                or any(text not in line for text, line in zip(errors[fmt], lines))
                or output.read_bytes() != previous):
            raise ValueError((fmt, inputs, result.returncode, result.stdout, result.stderr))
    # Compare output ownership under each native personality. GNU ld deliberately
    # removes an older ordinary image when it rejects the link.
    reference_cases = [
        (reference_lld("lld-link"), ["/out:a.out"], "coff", True),
        (reference_lld("ld64.lld"), ["-arch", "arm64", "-o", "a.out"], "macho", True),
        (reference_lld("ld.lld"), ["-o", "a.out"], "elf", True),
        (reference_lld("wasm-ld"), ["-o", "a.out"], "wasm", True),
        ("ld.bfd", ["-o", "a.out"], "elf", False),
        (linker, ["-flavor", "ld.bfd", "-o", "a.out"], "elf", False),
    ]
    for driver, flags, fmt, keep in reference_cases:
        output.write_bytes(previous)
        result = subprocess.run([driver, *flags, "absent-a.obj", objects[fmt].name, "absent-b.obj"],
                                cwd=work, capture_output=True, timeout=20)
        if (result.returncode != 1 or not result.stderr or result.stdout or output.exists() != keep
                or keep and output.read_bytes() != previous):
            raise ValueError((driver, flags, result.returncode, result.stderr))
    return len(objects) * 3 + len(reference_cases)


def binary_failure_links(linker, work, objects):
    output = work / "failed-output"
    previous = b"previous output"
    checked = 0
    for fmt, raw_first, joined, bad in product(("elf", "wasm"), (False, True), (False, True),
                                                ("--unexpected-switch", "--error-limit=invalid")):
        # Both files can have Wasm magic. Only the unscoped file can select the error handler.
        scoped = (["--format=binary", objects["wasm"], "--format=default"] if joined
                  else ["-b", "binary", objects["wasm"], "-b", "default"])
        loose = objects[fmt]
        inputs = [*scoped, loose] if raw_first else [loose, *scoped]
        reference = reference_lld("ld.lld" if fmt == "elf" else "wasm-ld")
        for driver in (reference, linker):
            output.write_bytes(previous)
            args = [driver, "-r", *inputs, bad, "-o", output.name]
            expected = (bad.split("=")[0] if fmt == "elf" else scoped[0]).encode()
            check_dispatch_error(args, work, output, expected)
            checked += 1
    return checked


def repeated_binary_scopes(linker, work, objects, empty):
    output = work / "scope-output"
    checked = 0
    # A Wasm payload before the ordinary input exposes an incorrectly retained raw scope.
    # The other payloads use three different file magics and have independent symbol extents.
    formats = ("wasm", "coff", "macho", "elf")
    for count, loose_at, final_reset in product((4, 17), (1, 3), (False, True)):
        words, payloads = [], []
        for i in range(count):
            if i == loose_at:
                words.extend(("-b", "elf", objects["elf"].name))
            name = f"part{i}"
            data = objects[formats[i % len(formats)]].read_bytes()
            (work / name).write_bytes(data)
            words.extend(("--format=binary", name) if i % 2 else ("-b", "binary", name))
            payloads.append((name, data))
        if final_reset:
            words.append("--format=default")
        for driver in (linker, reference_lld("ld.lld")):
            args = [driver, "-r", *words, "-o", output.name]
            output.unlink(missing_ok=True)
            subprocess.run(args, cwd=work, check=True, capture_output=True, timeout=20)
            check_binary_output(work, output, payloads, 1 if driver == linker else 8)
            # Force the automatic driver's second pass over the same input history.
            check_dispatch_error([*args, "--error-limit=invalid"], work, output, b"--error-limit")
            checked += 2
    # Narrowing the saved input count to a byte loses the decisive object at 256.
    # Empty archives precede that object, so even retaining one path cannot mask the error.
    for count, (first, last) in product((255, 256, 257), (("elf", "wasm"), ("wasm", "elf"))):
        words = [*([empty] * (count - 1)), objects[first], "-b", "binary", objects["wasm"],
                 "-b", "default", objects[last], "--error-limit=invalid"]
        reference = reference_lld("ld.lld" if first == "elf" else "wasm-ld")
        expected = b"--error-limit" if first == "elf" else b"-b"
        for driver in (reference, linker):
            output.write_bytes(b"previous output")
            check_dispatch_error([driver, "-r", *words, "-o", output.name], work, output, expected)
            checked += 1
    return checked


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
    missing = missing_header_links(linker, work, objects)
    print(f"Verified {missing} backend selection and output-preservation invocations with missing inputs.", flush=True)
    mixed = mixed_archive_links(linker, work, objects, archives, empty_archive)
    required = required_archive_links(linker, work, archives, empty_archive)
    raw = binary_payload_links(linker, work, objects, empty_archive)
    raw_errors = binary_failure_links(linker, work, objects)
    repeated = repeated_binary_scopes(linker, work, objects, empty_archive)
    if native_failures or archive_failures:
        raise SystemExit("\n".join([*(f"native output ownership mismatch: {case}" for case in native_failures),
                                   *(f"archive selection mismatch: {case}" for case in archive_failures)]))
    return count, archive_links, bitcode_links, native_links, native_references, rejected, mixed, archive_only, required, raw, raw_errors, repeated


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linker", required=True, type=Path)
    parser.add_argument("--native-responses-only", action="store_true", help="run the response precedence matrix alone")
    parser.add_argument("--native-operands-only", action="store_true", help="run the native option operand matrix alone")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as directory:
        work = Path(directory)
        if not args.native_responses_only:
            ignored = macho_ignored_operands(args.linker.resolve(strict=True), work / "macho-ignored")
            print(f"Verified {ignored} Mach-O ignored-option operand cases.", flush=True)
            operands, competing, defaults = native_operand_links(args.linker.resolve(strict=True), work / "operands")
            print(f"Verified {operands} native option operand invocations, {competing} competing output links "
                  f"and {defaults} PE output-name links.", flush=True)
        if args.native_operands_only:
            raise SystemExit(0)
        responses = native_response_links(args.linker.resolve(strict=True), work / "responses")
        print(f"Verified {responses} native-response precedence links.", flush=True)
        if args.native_responses_only:
            raise SystemExit(0)
        entries = native_entry_selection(args.linker.resolve(strict=True), work / "entries")
        print(f"Verified the instructions at the selected entry in {entries} native images.", flush=True)
        versions, controls = input_version_diagnostics(args.linker.resolve(strict=True), work / "version-inputs")
        print(f"Verified {versions} input-selected Mach-O version diagnostics and {controls} routing controls.", flush=True)
        (count, archives, bitcode, native, references, rejected, mixed, archive_only,
         required, raw, raw_errors, repeated) = survey(args.linker.resolve(strict=True), work)
    print(f"Verified {count} option-ownership links, {archives} archive links, {bitcode} bitcode links, "
          f"{native} native-path links, {references} native-path reference links and {rejected} rejected invocations. "
          f"Compared {mixed} object/archive and {archive_only} archive-only selections with pinned reference links. "
          f"Checked {required} required-member links, {raw} binary payload links and {raw_errors} binary diagnostic cases. "
          f"Checked {repeated} invocations across repeated binary scopes.")
