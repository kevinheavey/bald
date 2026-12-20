"""Compare PE stack and heap settings, error limits, and forwarded diagnostics with native linkers."""

import argparse
from pathlib import Path
import shutil
import struct
import tempfile

from pe_cli_headers import drivers, entry_object, inventory_operands, link, optional_header


def options(grammar, history):
    flags = []
    for i, (name, value) in enumerate(history):
        if grammar == "coff":
            flags.append(("/", "-", "/?", "-?")[i % 4] + name.upper() + ":" + value)
        elif i % 2:
            flags.extend(("--" + name, value))
        else:
            flags.append("--" + name + "=" + value)
    return flags


def header_sizes(image, bits):
    return struct.unpack_from("<4I" if bits == 32 else "<4Q", optional_header(image, bits), 72)


def sizes(command, flags, obj, work, bits, coff):
    result, image = link(command, flags, obj, work, bits, coff)
    if result.returncode:
        raise ValueError((command, flags, result.returncode, result.stderr))
    return header_sizes(image, bits)


def observed(command, flags, obj, work, bits, grammar):
    if grammar != "gnu-pe":
        return sizes(command, flags, obj, work, bits, grammar == "coff"), ()
    output = work / "emitted.def"
    output.unlink(missing_ok=True)
    header = sizes(command, [*flags, "--output-def", output.name], obj, work, bits, False)
    statements = tuple(line for line in output.read_bytes().splitlines()
                       if line.startswith((b"STACKSIZE ", b"HEAPSIZE ")))
    return header, statements


def sequences(grammar, histories, files):
    coff = grammar == "coff"
    for history in histories:
        cli = options(grammar, history)
        for names in files:
            defs = ["/def:" + name if coff else name for name in names]
            yield from dict.fromkeys([(*cli, *defs), (*defs, *cli)])
    # Each inventoried spelling participates in an override.
    for words in inventory_operands(grammar, {"stack": "4096,8192", "heap": "16384,0"}):
        yield *words, "/def:partial.def" if coff else "partial.def"


def compare(bald, gnu, work):
    # The repeated, partial and explicit-zero requests differ by driver.
    definitions = {
        "full.def": "STACKSIZE 32768,8192\nHEAPSIZE 65536,16384\n",
        "partial.def": "STACKSIZE 262144\n",
        "heap.def": "HEAPSIZE 65536,0\n",
        "repeat.def": "STACKSIZE 32768,8192\nSTACKSIZE 262144\nHEAPSIZE 131072,2048\nHEAPSIZE 0,0\n",
        "zeros.def": "STACKSIZE 0,8192\nHEAPSIZE 0,0\n",
    }
    for name, contents in definitions.items():
        (work / name).write_text(contents)
    files = [(), *((name,) for name in definitions), ("full.def", "partial.def"),
             ("partial.def", "full.def"), ("full.def", "heap.def"), ("zeros.def", "partial.def"),
             ("full.def", "partial.def", "partial.def"), ("zeros.def", "partial.def", "full.def")]
    histories = [(), (("stack", "262144,32768"),), (("heap", "131072"),),
                 (("stack", "65536,12288"), ("heap", "131072,0"), ("stack", "524288"), ("heap", "0,32768")),
                 (("heap", "131072,16384"), ("stack", "0,0"), ("heap", "65536"), ("stack", "0,8192"))]
    count = 0
    failures = []
    for bits in (32, 64):
        obj = entry_object(work, bits)
        for grammar, reference, candidates in drivers(bald, gnu, work):
            coff = grammar == "coff"
            base = ["/subsystem:console"] if coff else []
            for sequence in sequences(grammar, histories, files):
                flags = [*base, *sequence]
                expected = observed(reference, flags, obj, work, bits, grammar)
                for command in candidates:
                    got = observed(command, flags, obj, work, bits, grammar)
                    count += 1
                    if got != expected:
                        failures.append((bits, grammar, command, sequence, expected, got))
    if failures:
        raise ValueError(f"{len(failures)} of {count} PE size comparisons differed. First: {failures[0]}")
    return count


def check_alignments(bald, gnu, work):
    count = 0
    for bits in (32, 64):
        obj = entry_object(work, bits)
        for grammar, reference, candidates in drivers(bald, gnu, work):
            coff = grammar == "coff"
            base = ["/subsystem:console"] if coff else []
            families = ("file-alignment", "section-alignment")

            def words(family, value):
                return list(inventory_operands(grammar, {family: str(value)}))

            file_flag = words(families[0], 1024)[0]
            section_flag = words(families[1], 8192)[0]
            histories = [((), None)]
            for i, family in enumerate(families):
                for operand in words(family, 2048):
                    first = (file_flag, section_flag)[i]
                    other = (section_flag, file_flag)[i]
                    expected = (2048, 8192) if i == 0 else (1024, 2048)
                    histories.append(((*first, *other, *operand), expected))
                    histories.append(((*operand, *other, *first), (1024, 8192)))
            for file, section in ((16, 4096), (512, 16), (8192, 4096), (4096, 4096)):
                histories.append(((*words(families[0], file)[0], *words(families[1], section)[0]), (file, section)))
            for flags, expected in histories:
                baseline = None
                for command in [reference, *candidates]:
                    result, image = link(command, [*base, *flags], obj, work, bits, coff)
                    if result.returncode or not image.exists():
                        raise ValueError((grammar, bits, command, flags, result.stderr))
                    actual_section, actual_file = struct.unpack_from("<II", optional_header(image, bits), 32)
                    actual = (actual_file, actual_section)
                    if baseline is None:
                        baseline = actual
                    if actual != baseline or (expected is not None and actual != expected):
                        raise ValueError((grammar, bits, command, flags, actual, baseline, expected))
                count += len(candidates)
    return count


def check_widths(bald, gnu, work):
    count = 0
    for bits in (32, 64):
        obj = entry_object(work, bits)
        for grammar, reference, candidates in drivers(bald, gnu, work):
            coff = grammar == "coff"
            base = ["/subsystem:console"] if coff else []
            fields = ["/STACK reserve", "/STACK commit", "/HEAP reserve", "/HEAP commit"]
            for mask in range(16):
                values = [(1 << 32 if mask & (1 << i) else 0) + i + 1 for i in range(4)]
                history = [(name, f"{values[i]:#x},{values[i+1]:#x}") for i, name in ((0, "stack"), (2, "heap"))]
                flags = [*base, *options(grammar, history)]
                expected = tuple(value & 0xffffffff if bits == 32 else value for value in values)
                assert sizes(reference, flags, obj, work, bits, coff) == expected
                for command in candidates:
                    if bits == 64 or not mask:
                        assert sizes(command, flags, obj, work, bits, coff) == expected
                    else:
                        i = next(i for i in range(4) if mask & (1 << i))
                        message = f"{fields[i]} {values[i]:#x} does not fit a 32-bit image"
                        result, image = link(command, flags, obj, work, bits, coff)
                        if result.returncode != 1 or image.exists() or not result.stderr.rstrip().endswith(message):
                            raise ValueError((command, flags, result.returncode, result.stderr))
                    count += 1
    return count


def invalid_outcome(command, flags, obj, work, bits, grammar):
    result, image = link(command, flags, obj, work, bits, grammar == "coff")
    if result.returncode:
        if image.exists():
            raise ValueError((command, flags, "rejection produced an image"))
        if grammar == "gnu-pe":
            return result.returncode, None
        _, marker, value = result.stderr.rstrip("\r\n").partition("invalid number: ")
        if not marker:
            raise ValueError((command, flags, result.stderr))
        return result.returncode, value
    if image.exists():
        return 0, header_sizes(image, bits)
    if flags[-1] not in ("/?", "--help") or not result.stdout.strip():
        raise ValueError((command, flags, "expected a linked image or help"))
    return 0, "help"


def check_invalid_operands(bald, gnu, work):
    count = 0
    for bits in (32, 64):
        obj = entry_object(work, bits)
        for grammar, reference, candidates in drivers(bald, gnu, work):
            coff = grammar == "coff"
            base = ["/subsystem:console"] if coff else []
            histories = []
            for name, other in (("stack", "heap"), ("heap", "stack")):
                for value in ("bad", "2,", "2,4,6", "2,4oops"):
                    histories.extend([((name, value), (name, "9")), ((name, "9"), (name, value)),
                                      ((name, value), (other, "7"))])
                histories.append(((name, "bad-" + name), (other, "bad-" + other)))
            sequences = [options(grammar, history) for history in histories]
            if coff:
                sequences.extend([["/STACK:", "/STACK:9"], ["/STACK:9", "/STACK:"], ["/STACK:bad", "/?"]])
            if grammar == "mingw":
                sequences.extend([["--stack=", "--stack=9"], ["--stack=9", "--stack="], ["--stack=bad", "--help"]])
                for ordinary, forwarded in (("--stack=bad", "--Xlink=/stack:9"), ("--stack=9", "--Xlink=/stack:bad")):
                    sequences.extend([[ordinary, forwarded], [forwarded, ordinary]])
            for sequence in sequences:
                flags = [*base, *sequence]
                expected = invalid_outcome(reference, flags, obj, work, bits, grammar)
                for command in candidates:
                    actual = invalid_outcome(command, flags, obj, work, bits, grammar)
                    if actual != expected:
                        raise ValueError((command, flags, actual, expected))
                    count += 1
    return count


def diagnostic_lines(stderr):
    messages = []
    for line in stderr.splitlines():
        for prefix in (": error: ", ": error[invalid-invocation]: "):
            if prefix in line:
                line = line.split(prefix, 1)[1]
                break
        if ": warning: " in line:
            line = "warning: " + line.split(": warning: ", 1)[1]
        messages.append(line.replace("/FIXED", "/fixed").replace("/DYNAMICBASE", "/dynamicbase"))
    return tuple(messages)


def conflict_outcome(command, flags, obj, work, bits, coff):
    result, image = link(command, flags, obj, work, bits, coff)
    if result.returncode:
        if image.exists():
            raise ValueError((command, flags, "error left an image"))
        return result.returncode, diagnostic_lines(result.stderr)
    if image.exists():
        return 0, header_sizes(image, bits)
    return 0, "information" if result.stdout.strip() else "empty"


def check_size_conflicts(bald, gnu, work):
    (work / "order.txt").write_text("entry\n")
    ordering = ["/order:@order.txt", "/call-graph-ordering-file:graph.txt"]
    reloc = ["/fixed", "/dynamicbase"]
    count = 0
    for bits in (32, 64):
        symbol = "_entry" if bits == 32 else "entry"
        (work / "graph.txt").write_text(f"{symbol} {symbol} 5\n")
        obj = entry_object(work, bits, function_sections=True)
        for grammar, reference, candidates in drivers(bald, gnu, work):
            if grammar == "gnu-pe":
                continue
            coff = grammar == "coff"

            def compare(switches, expected=None):
                flags = ["/subsystem:console", *switches] if coff else switches
                baseline = conflict_outcome(reference, flags, obj, work, bits, coff)
                if expected is not None and baseline != expected:
                    raise ValueError((reference, flags, baseline, expected))
                for command in candidates:
                    got = conflict_outcome(command, flags, obj, work, bits, coff)
                    if got != baseline:
                        raise ValueError((command, flags, got, baseline))
                return len(candidates)

            def forwarded(words):
                return words if coff else ["--Xlink=" + word for word in words]

            # A winning malformed size must stop the link before order-file
            # syntax or a failed open can mask the number diagnostic.
            for invalid in ("/stack:bad", "/heap:bad"):
                for order in ("/order:@missing.txt", "/order:missing-at"):
                    for pair in ([invalid, order], [order, invalid]):
                        count += compare(forwarded(pair), (1, ("invalid number: bad",)))
            for relocations in ([], reloc, [*reloc, "/fixed:no"]):
                for order in ([], ordering):
                    for stack, heap in (("9", "8"), ("S", "8"), ("9", "H"), ("S", "H")):
                        history = options(grammar, (("heap", heap), ("stack", stack)))
                        for limit in (0, 1, 2):
                            controls = forwarded([*order, *relocations, f"/errorlimit:{limit}"])
                            flags = history + controls if limit == 1 else controls + history
                            count += compare(flags)
            if coff:
                # A later limit can enable or cancel truncation through every inventoried prefix.
                for value, prior in (("1", "0"), ("0", "1"), ("-1", "1")):
                    for words in inventory_operands("coff", {"diagnostic-limit": value}):
                        count += compare([*reloc, f"/errorlimit:{prior}", "/heap:H", *words])
            for info in (("/?",) if coff else ("--help", "--version")):
                invalid = forwarded([*reloc, *ordering, "/stack:S"])
                for sequence in ([info, *invalid], [*invalid, info]):
                    count += compare(sequence, (0, "information"))
    return count


def limit_outcome(command, flags, obj, work, bits, coff):
    result, image = link(command, flags, obj, work, bits, coff)
    if result.returncode and image.exists():
        raise ValueError((command, flags, "failure left an image"))
    output = result.stdout.strip().lower()
    if not output:
        action = None
    elif len(output.splitlines()) == 1 and "lld" in output:
        if coff and "compatible with gnu linkers" in output:
            raise ValueError((command, flags, "COFF reported the GNU version banner"))
        action = "version"
    elif ("/out:" if coff else "--subsystem") in output:
        action = "help"
    else:
        raise ValueError((command, flags, "unexpected information text", output[:80]))
    return result.returncode, diagnostic_lines(result.stderr), action, header_sizes(image, bits) if image.exists() else None


def check_limit_operands(bald, gnu, work):
    count = 0
    for bits in (32, 64):
        obj = entry_object(work, bits)
        for grammar, reference, candidates in drivers(bald, gnu, work):
            if grammar == "gnu-pe":
                continue
            coff = grammar == "coff"
            limits = ["", "bad", "other", "+1", "-1", "0", "1", "2147483647", "-2147483648",
                      "2147483648", "-2147483649"]
            histories = []
            for value in limits:
                words = inventory_operands("coff", {"diagnostic-limit": value}) if coff else [("/errorlimit:" + value,)]
                for word, in words:
                    for prior in ("/errorlimit:1", "/errorlimit:bad"):
                        histories.append(([prior, word, "/fixed", "/dynamicbase", "/heap:H"], []))
                        histories.append(([word, prior], []))
            for info in (["/?", "--version"] if coff else ["--help", "--version"]):
                for first, last in (("first", "2"), ("1", "last")):
                    before, after = "/errorlimit:" + first, "/errorlimit:" + last
                    for left, right in (([], [before, after]), ([before], [after]), ([before, after], [])):
                        histories.append((left, [info, *right]))
            if coff:
                for info in (["--version", "/?"], ["/?", "--version"]):
                    histories.append((info, ["/errorlimit:last"]))
                    histories.append((["/errorlimit:first", *info], ["/errorlimit:2"]))
            for left, tail in histories:
                def translate(arg):
                    return arg if coff or not arg.startswith("/") else "--Xlink=" + arg
                flags = (["/subsystem:console"] if coff else []) + [translate(arg) for arg in [*left, *tail]]
                expected = limit_outcome(reference, flags, obj, work, bits, coff)
                for command in candidates:
                    actual = limit_outcome(command, flags, obj, work, bits, coff)
                    if actual != expected:
                        raise ValueError((command, flags, actual, expected))
                    count += 1
    return count


def check_forwarded_assignments(bald, gnu, work):
    """A forwarded assignment may recover only its own translated value."""
    count = 0
    for bits in (32, 64):
        obj = entry_object(work, bits)
        _, reference, candidates = next(row for row in drivers(bald, gnu, work) if row[0] == "mingw")
        families = [("image-base", "0x41000000" if bits == 32 else "0x150000000"),
                    ("section-alignment", "8192"), ("file-alignment", "1024"),
                    ("threads", "2"), ("subsystem", "windows,5.3")]

        def observe(command, flags, succeeds):
            result, image = link(command, flags, obj, work, bits, False)
            if result.returncode != (0 if succeeds else 1) or image.exists() != succeeds:
                raise ValueError((command, flags, result.returncode, result.stderr))
            if succeeds:
                header = optional_header(image, bits)
                base, = struct.unpack_from("<I", header, 28) if bits == 32 else struct.unpack_from("<Q", header, 24)
                alignments = struct.unpack_from("<II", header, 32)
                version = struct.unpack_from("<HH", header, 48)
                subsystem, = struct.unpack_from("<H", header, 68)
                return base, alignments, version, subsystem

        for i, (family, value) in enumerate(families):
            bad = f"--{family}=bad"
            unrelated = f"--{families[i - 1][0]}=bad"
            for word, in inventory_operands("coff", {family: value}):
                forward = "--Xlink=" + word
                for flags, succeeds in [([bad, forward], True), ([forward, bad], True), ([unrelated, forward], False)]:
                    expected = observe(reference, flags, succeeds)
                    for command in candidates:
                        actual = observe(command, flags, succeeds)
                        if actual != expected:
                            raise ValueError((command, flags, actual, expected))
                        count += 1
    return count


def check_forwarded_limits(bald, gnu, work):
    count = 0
    for bits in (32, 64):
        obj = entry_object(work, bits)
        _, reference, candidates = next(row for row in drivers(bald, gnu, work) if row[0] == "mingw")
        for value in ("-?ErrorLimit:bad", "-ERRORLIMIT:1", "/?ErrorLimit:0", "-unknown-not-real"):
            (work / "forward.rsp").write_text(value + "\n")
            for word in (value, "@forward.rsp"):
                for wrapped in inventory_operands("mingw", {"coff-forwarding": word}):
                    for suffix in ([], ["--Xlink=/fixed", "--Xlink=/dynamicbase", "--stack=S"]):
                        flags = [*wrapped, *suffix]
                        expected = limit_outcome(reference, flags, obj, work, bits, False)
                        for command in candidates:
                            actual = limit_outcome(command, flags, obj, work, bits, False)
                            if actual != expected:
                                raise ValueError((command, flags, actual, expected))
                            count += 1
    return count


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bald", required=True, type=Path)
    parser.add_argument("--gnu-ld", default="ld.bfd")
    args = parser.parse_args()
    gnu = shutil.which(args.gnu_ld)
    if not gnu:
        parser.error(f"missing GNU PE linker {args.gnu_ld}")
    with tempfile.TemporaryDirectory() as directory:
        work = Path(directory)
        bald = args.bald.resolve(strict=True)
        print(f"Verified {compare(bald, gnu, work)} PE size precedence comparisons.")
        print(f"Verified {check_alignments(bald, gnu, work)} PE file and section alignment comparisons.")
        print(f"Verified {check_widths(bald, gnu, work)} PE size-width cases.")
        print(f"Verified {check_invalid_operands(bald, gnu, work)} PE malformed-size cases.")
        print(f"Verified {check_size_conflicts(bald, gnu, work)} combined PE diagnostic cases.")
        print(f"Verified {check_limit_operands(bald, gnu, work)} COFF error-limit comparisons.")
        print(f"Verified {check_forwarded_assignments(bald, gnu, work)} translated MinGW assignment comparisons.")
        print(f"Verified {check_forwarded_limits(bald, gnu, work)} MinGW forwarding comparisons.")
