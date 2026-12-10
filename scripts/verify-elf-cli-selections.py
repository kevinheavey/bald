"""Compare ELF option selection, output metadata and diagnostics with GNU ld and LLD."""
import argparse
import os
from itertools import product
from pathlib import Path
import re
import shutil
import struct
import subprocess
import tempfile

from elf_facts import Elf
from elf_library_search_verification import gnu_library_survey, rooted_script_library_survey
from reference_lld import reference_lld
from static_elf_verification import (assemble, build_linker, require, verify_loader_string_harnesses,
                                     verify_output_conflict_harnesses, verify_policy_harnesses)


def outcome(work, driver, options):
    image = work / "result"
    image.unlink(missing_ok=True)
    p = subprocess.run([*driver, "-o", image, *options, work / "entry.o"],
                       capture_output=True, text=True, timeout=10)
    if p.returncode:
        require(p.returncode > 0 and not image.exists(), (driver, options, p.stderr))
        for diagnostic in ("--thinlto-jobs: invalid job count: 0x2", "unknown --build-id style: bad"):
            if diagnostic in p.stderr:
                return "error", diagnostic
        raise ValueError((driver, options, p.stderr))
    elf = Elf(image.read_bytes())
    notes = [s for s in elf.sections if s["name"] == ".note.gnu.build-id"]
    require(len(notes) <= 1, (driver, options, notes))
    descriptor = None
    if notes:
        note = notes[0]
        data = elf.body(note)
        namesz, descsz, kind = struct.unpack_from("<III", data)
        require((namesz, kind, data[12:16]) == (4, 3, b"GNU\0") and len(data) >= 16 + descsz,
                (driver, options, data))
        descriptor = data[16:16 + descsz]
        if options[-1] == "--build-id":
            descriptor = len(descriptor)  # The hashed ELF images have different contents.
    if "warning" in p.stderr.lower():
        require("unrecognized --build-id style ignored" in p.stderr, (driver, options, p.stderr))
        return "warning", descriptor
    return "ok", descriptor


ENTRY_SYMBOLS = ("_start", "start", "from_script", "early", "late")


def selected_entry(image):
    elf = Elf(image.read_bytes())
    table = next(section for section in elf.sections if section["name"] == ".symtab")
    entries = {sym["value"]: sym["name"] for sym in elf.symbols(table) if sym["name"] in ENTRY_SYMBOLS}
    require(elf.type == 2 and len(entries) == len(ENTRY_SYMBOLS), (image, entries))
    return entries.get(elf.entry, elf.entry)


def script_entry_survey(work, driver, reference, lld):
    image = work / "selected-entry"

    def selected(command, flags):
        image.unlink(missing_ok=True)
        result = subprocess.run([*command, *flags, "entry.o", "-o", image], cwd=work, capture_output=True, timeout=10)
        require(result.returncode == 0 and not result.stderr and not result.stdout, (command, flags, result.stderr))
        return selected_entry(image)

    checked = 0
    for script_entry, layout in product((False, True), repeat=2):
        script = work / "entry.ld"
        script.write_text(("ENTRY(from_script)\n" if script_entry else "")
                          + ("SECTIONS { . = 0x401000; .text : { *(.text) } }\n" if layout else ""))
        script_flags = ["-T", script] if script_entry or layout else []
        default = "from_script" if script_entry else "start" if layout and not lld else "_start"
        cases = [(script_flags, default)]
        for option in (["-e", "late"], ["-elate"], ["--entry", "late"], ["--entry=late"],
                       ["-entry", "late"], ["-entry=late"]):
            cases.append((["-e", "early", *option, *script_flags], "late"))
            cases.append(([*script_flags, *option, "--entry=early"], "early"))
        for empty in (["-e", ""], ["--entry", ""], ["--entry="], ["-entry", ""], ["-entry="]):
            for before in (True, False):
                history = ["-eearly", *empty]
                flags = [*history, *script_flags] if before else [*script_flags, *history]
                cases.append((flags, default if lld else 0))
                cases.append(([*flags, "--entry=late"], "late"))
        for flags, expected in cases:
            for command in ([reference], driver):
                actual = selected(command, flags)
                require(actual == expected, (command, flags, expected, actual))
            checked += 1
    return checked


def ordered_script_search_survey(root, drivers):
    work = root / "ordered-script-search"
    work.mkdir()
    (work / "entry.o").write_bytes(assemble(work, ".globl _start\n_start: call pick\nadd $script_mark,%eax\n"
                                            "mov %eax,%edi\nmov $60,%eax\nsyscall\n"))
    for name, mark in (("a", 1), ("b", 2), ("z", 4)):
        directory = work / name
        directory.mkdir()
        (directory / "pick.o").write_bytes(assemble(work, f".globl pick\npick: mov ${mark},%eax\nret\n"))
        subprocess.run(["ar", "crs", "pick.a", "pick.o"], cwd=directory, check=True)
        (directory / "mark.ld").write_text(f"script_mark = {16 * mark};\n")
    # The decoy always has both files. Using either one changes the exit code.
    (work / "z" / "libpick.a").hardlink_to(work / "z" / "pick.a")
    (work / "z" / "select.ld").write_text("script_mark = 64;\n")
    count = 0
    availability = ((s, a) for s, a in product(range(4), repeat=2) if s or a)
    for scripts, archives in availability:
        for name, bit in (("a", 1), ("b", 2)):
            directory = work / name
            for filename, source, mask in (("select.ld", "mark.ld", scripts), ("libpick.a", "pick.a", archives)):
                path = directory / filename
                path.unlink(missing_ok=True)
                if mask & bit:
                    path.hardlink_to(directory / source)
        for reverse, late, output in product((False, True), (False, True), ("-Lz", "--")):
            order = (("b", 2), ("a", 1)) if reverse else (("a", 1), ("b", 2))
            dirs = ["-L", order[0][0], "-L" + order[1][0]]
            inputs = ["-T", "select.ld", "entry.o", "-lpick"]
            words = ["-o", output, *(inputs + dirs if late else dirs + inputs)]
            expected = None
            if scripts and archives:
                script = next(bit for _, bit in order if scripts & bit)
                archive = next(bit for _, bit in order if archives & bit)
                expected = 16 * script + archive
            for driver in drivers:
                image = work / output
                image.unlink(missing_ok=True)
                p = subprocess.run([*driver, *words], cwd=work, capture_output=True, timeout=10)
                if expected is not None:
                    ok = (p.returncode == 0 and not p.stdout and not p.stderr
                          and image.read_bytes()[:6] == b"\x7fELF\x02\x01"
                          and subprocess.run([image], timeout=5).returncode == expected)
                else:
                    missing = b"select.ld" if not scripts else b"-lpick"
                    ok = p.returncode == 1 and not p.stdout and missing in p.stderr and not image.exists()
                require(ok, (driver, words, scripts, archives, p.returncode, p.stderr))
                count += 1
    return count


def default_script_survey(work, drivers, lld):
    image = work / "default-entry"
    for prefix, symbol in (("first", "early"), ("last", "late"), ("explicit", "from_script")):
        (work / (prefix + ".ld")).write_text(f"ENTRY({symbol})\n")
        (work / (prefix + ".bad")).write_text("not_a_script_command : {\n")
    (work / "augment.ld").write_text("ENTRY(late) SECTIONS { .extra : { *(.extra) } } INSERT AFTER .text;\n")

    def check(command, flags, expected):
        image.unlink(missing_ok=True)
        result = subprocess.run([*command, *flags, "entry.o", "-o", image], cwd=work, capture_output=True,
                                text=True, timeout=10)
        if expected in ("version", "help"):
            ok = (result.returncode == 0 and result.stdout.strip() and not result.stderr and not image.exists()
                  and ("usage:" in result.stdout.lower()) == (expected == "help"))
        elif expected == "missing anchor":
            ok = (result.returncode == 1 and not result.stdout and not image.exists()
                  and result.stderr.rstrip().endswith(".text not found for insert"))
        elif isinstance(expected, str):
            ok = (result.returncode == 0 and not result.stdout and not result.stderr and image.is_file()
                  and selected_entry(image) == expected)
        else:
            # Each backend adds its own category and location. Compare the offending files in order.
            files = re.findall(r"(?:first|last)\.(?:missing|bad)\b", result.stderr)
            ok = result.returncode == 1 and not result.stdout and not image.exists() and files == expected
        require(ok, (command, flags, expected, result.returncode, result.stdout[:120], result.stderr))

    cases = []
    default = (lambda name: ["-dT", name], lambda name: ["--default-script=" + name],
               lambda name: ["--default-script", name])
    for first, last, position in product(("ld", "bad", "missing"), ("ld", "bad", "missing"),
                                         ("none", "before", "between", "after")):
        left, right = "first." + first, "last." + last
        i = len(cases)
        groups = [default[i % 3](left), default[(i + 1) % 3](right)]
        if position != "none":
            groups.insert(("before", "between", "after").index(position), ["--script=explicit.ld"])
        missing = ([left] if lld and first == "missing" else []) + (
            [right] if last == "missing" and (lld or position == "none") else [])
        expected = missing or ("from_script" if position != "none" else [right] if last == "bad" else "late")
        cases.append(([word for group in groups for word in group], expected))

    for arg in ("-T", "-dT"):
        for extra in ([], ["-e", "early"]):
            cases.append(([arg, "augment.ld", *extra], "early" if extra else "late" if lld else "_start"))
    (work / "replace.ld").write_text("ENTRY(early) SECTIONS { . = 0x401000; .text : { *(.text) } }\n")
    for other, (insert_flag, other_flag), insert_first in product(
            ("first.ld", "replace.ld"), (("-T", "-T"), ("-T", "-dT"), ("-dT", "-T")), (True, False)):
        insert, plain = [insert_flag, "augment.ld"], [other_flag, other]
        flags = insert + plain if insert_first else plain + insert
        if insert_flag == "-dT":
            expected = "early"
        elif lld:
            expected = "late" if other_flag == "-dT" or insert_first else "early"
        elif other == "first.ld" or (other_flag == "-T" and not insert_first):
            expected = "missing anchor"
        else:
            expected = "early"
        cases.append((flags, expected))
    late = work / "late-dir"
    late.mkdir(exist_ok=True)
    (late / "located.ld").write_text("ENTRY(early)\n")
    cases.extend([(["-dT", "located.ld", "-dT", "last.ld", "-Llate-dir"], "late"),
                  (["-dT", "first.missing", "-dT", "last.missing", "--version"], "version"),
                  (["-dT", "first.missing", "-dT", "last.missing", "--help"], "help")])
    for flags, expected in cases:
        for command in drivers:
            check(command, flags, expected)
    return len(cases)


def filtee_survey(work, reference, bald, automatic, lld):
    image = work / "filtees.so"
    commands = [[reference], bald, *([automatic] if lld else [])]
    filter_tag, aux_tag = 0x7fffffff, 0x7ffffffd
    filter_msg = "-F may not be used without -shared"
    aux_msg = "-f may not be used without -shared"
    limit_msg = "too many errors emitted, stopping now (use --error-limit=0 to see all errors)"

    def check(flags, expected, inputs=("entry.o",)):
        for index, command in enumerate(commands):
            image.unlink(missing_ok=True)
            result = subprocess.run([*command, *flags, *inputs, "-o", image], cwd=work, capture_output=True,
                                    text=True, timeout=10)
            if result.returncode == 0 and expected in ("help", "version"):
                ok = (result.stdout.strip() and not result.stderr and not image.exists()
                      and ("usage:" in result.stdout.lower()) == (expected == "help"))
            elif result.returncode == 0 and image.is_file() and isinstance(expected, tuple):
                elf = Elf(image.read_bytes())
                dynamic = next(sec for sec in elf.sections if sec["name"] == ".dynamic")
                strings = elf.body(elf.sections[dynamic["link"]])
                sonames, filtees = [], []
                for tag, offset in struct.iter_unpack("<QQ", elf.body(dynamic)):
                    if tag in (14, filter_tag, aux_tag):
                        name = strings[offset:strings.index(0, offset)].decode()
                        if tag == 14:
                            sonames.append(name)
                        else:
                            filtees.append((tag, name))
                ok = not result.stderr and not result.stdout and elf.type == 3 and (sonames, filtees) == expected
            else:
                lines = result.stderr.splitlines()
                if expected == "missing input":
                    message_ok = len(lines) == 1 and "absent.o" in lines[0] and "No such file" in lines[0]
                else:
                    messages = [line.rsplit(": ", 1)[-1] for line in lines]
                    message_ok = messages == expected and (index == 0 or "error[invalid-invocation]" in lines[0])
                ok = result.returncode == 1 and not result.stdout and not image.exists() and message_ok
            require(ok, (command, flags, inputs, expected, result.returncode, result.stdout[:100], result.stderr))

    # Duplicate and empty names are distinct occurrences. Read the strings through the dynamic tags' offsets.
    tokens = [(filter_tag, "a"), (filter_tag, ""), (aux_tag, "a"), (aux_tag, "b")]
    cases = 0
    for events in product(tokens, repeat=3):
        args = []
        for tag, value in events:
            args.extend(["-F" if tag == filter_tag else "-f", value])
        filters = [x for x in events if x[0] == filter_tag]
        auxiliaries = [x for x in events if x[0] == aux_tag]
        check(["-h", "old", *args, "-shared", "--soname", "new"],
              (["new"], (filters if lld else filters[-1:]) + auxiliaries))
        cases += 1

    exercised = set()
    for tag, name, short in ((filter_tag, "filter", "-F"), (aux_tag, "auxiliary", "-f")):
        spellings = [[short, "-shared"]]
        for dash in ("-", "--"):
            spellings.extend([[dash + name, "-shared"], [dash + name + "=-shared"]])
        if not lld:
            spellings.append([short + "-shared"])
        for words in spellings:
            check(["-shared", *words], ([], [(tag, "-shared")]))
            cases += 1
            if lld:
                exercised.add(("separate", words[0]) if len(words) == 2 else ("joined", words[0].partition("=")[0] + "="))
    if lld:
        inventory = Path(__file__).resolve().parents[1] / "crates/bald-driver-options/tests/data/elf-option-effects.txt"
        listed = set()
        for line in inventory.read_text().splitlines():
            if line.startswith("dynamic-filters "):
                _, form, *words = line.split()
                listed.update((form, word) for word in words)
        require(exercised == listed, ("ELF filter spellings", listed - exercised, exercised - listed))

    for args, messages in [(["-F", ""], [filter_msg]), (["-f", ""], [aux_msg]),
                           (["-F", "x", "-f", "y"], [filter_msg, aux_msg] if lld else [filter_msg]),
                           (["-f", "y", "-F", "x"], [filter_msg, aux_msg] if lld else [filter_msg])]:
        for mode in ([], ["-pie"], ["-r"], ["--noinhibit-exec"]):
            check([*mode, *args], messages)
            cases += 1
    both = ["-f", "y", "-F", "x"]
    for inputs in ((), ("absent.o",)):
        check(both, (["no input files"] if not inputs else "missing input") if lld else [filter_msg], inputs)
        cases += 1
    if not lld:
        for modes in product(("-r", "-pie", "-shared", "-no-pie"), repeat=3):
            for earlier, later in zip(modes, modes[1:]):
                if "-r" in (earlier, later) and ({"-pie", "-shared"} & {earlier, later}):
                    conflict = earlier if later == "-r" else later
                    message = f"-r and {conflict} may not be used together"
                    check([modes[0], "-F", "x", modes[1], "-f", "y", modes[2]], [message])
                    cases += 1
                    break
    for request in ("help", "version"):
        check([*both, "--" + request], request)
        cases += 1
    if lld:
        for earlier, later in ((0, 1), (1, 2), (2, 0)):
            check([f"--error-limit={earlier}", *both, f"--error-limit={later}"],
                  [filter_msg, limit_msg if later == 1 else aux_msg])
            cases += 1
    return cases


def lld_conflict_aliases(check):
    partial_shared = ["-r and -shared may not be used together", "-r and --export-dynamic may not be used together"]
    groups = [
        ("output-kind", ("-shared", "--shared", "-Bshareable", "--Bshareable"), ["-r"], partial_shared),
        ("output-kind", ("-r", "-relocatable", "--relocatable"), ["-shared"], partial_shared),
        ("position-independent", ("-pie", "--pie", "-pic-executable", "--pic-executable"),
         ["-r"], ["-r and -pie may not be used together"]),
        ("position-independent", ("-no-pie", "--no-pie"), ["-r", "-pie"], []),
        ("debug-information", ("--gdb-index",), ["-r"], ["-r and --gdb-index may not be used together"]),
        ("debug-information", ("--no-gdb-index",), ["-r", "--gdb-index"], []),
        ("identical-code-folding", ("--icf=all", "-icf=all", "--icf=safe", "-icf=safe"),
         ["-r"], ["-r and --icf may not be used together"]),
        ("identical-code-folding", ("--icf=none", "-icf=none"), ["-r", "--icf=all"], []),
        ("symbol-exports", ("-E", "-export-dynamic", "--export-dynamic"), ["-r"],
         ["-r and --export-dynamic may not be used together"]),
        ("symbol-exports", ("-no-export-dynamic", "--no-export-dynamic"), ["-r", "-E"], []),
    ]
    exercised = set()
    for family, spellings, earlier, messages in groups:
        for word in spellings:
            check([*earlier, word], messages, 1)
            exercised.add((family, "flag", word))
    for words, form, spelling in ((["--error-limit", "1"], "separate", "--error-limit"),
                                  (["--error-limit=1"], "joined", "--error-limit=")):
        check(["-shared", "-r", *words], [partial_shared[0],
              "too many errors emitted, stopping now (use --error-limit=0 to see all errors)"], None)
        exercised.add(("diagnostic-format", form, spelling))

    inventory = Path(__file__).resolve().parents[1] / "crates/bald-driver-options/tests/data/elf-option-effects.txt"
    listed = set()
    for line in inventory.read_text().splitlines():
        if not line or line.startswith("#"):
            continue
        family, form, *words = line.split()
        for word in words:
            if (family in ("output-kind", "position-independent")
                or family == "debug-information" and "gdb-index" in word
                or family == "identical-code-folding" and word.lstrip("-").startswith("icf=")
                or family == "symbol-exports" and form == "flag"
                or family == "diagnostic-format" and "error-limit" in word):
                listed.add((family, form, word))
    require(exercised == listed, ("ELF output-conflict spellings", listed - exercised, exercised - listed))
    return len(exercised)


def lld_output_conflict_survey(work, drivers):
    image = work / "mode-output"
    notice = "too many errors emitted, stopping now (use --error-limit=0 to see all errors)"

    def check(flags, messages, elf_type, inputs=("entry.o",)):
        for driver_index, driver in enumerate(drivers):
            image.unlink(missing_ok=True)
            if messages:
                image.write_bytes(b"prior output")
            result = subprocess.run([*driver, *flags, *inputs, "-o", image], cwd=work, text=True,
                                    capture_output=True, timeout=10)
            if messages:
                lines = result.stderr.splitlines()
                prefix = "ld.lld: error: " if driver_index == 0 else "bald: error[invalid-invocation]: "
                ok = (result.returncode == 1 and lines and lines[0].startswith(prefix)
                      and [line.removeprefix(prefix) for line in lines] == messages
                      and image.read_bytes() == b"prior output")
            else:
                ok = result.returncode == 0 and not result.stderr and Elf(image.read_bytes()).type == elf_type
            require(ok and not result.stdout, (driver, flags, messages, elf_type, result.returncode, result.stderr))

    count = 0
    for active in product((False, True), repeat=8):
        shared, pie, partial, filters, auxiliary, index, icf, export = active
        groups = [words for use, words in zip(active, (["-shared"], ["-pie"], ["-r"], ["-F", "x"], ["-f", "y"],
                                                         ["--gdb-index"], ["--icf=all"], ["-E"])) if use]
        expected = [message for condition, message in (
            (shared and pie, "-shared and -pie may not be used together"),
            (filters and not shared, "-F may not be used without -shared"),
            (auxiliary and not shared, "-f may not be used without -shared"),
            (partial and shared, "-r and -shared may not be used together"),
            (partial and index, "-r and --gdb-index may not be used together"),
            (partial and icf, "-r and --icf may not be used together"),
            (partial and pie, "-r and -pie may not be used together"),
            (partial and (shared or export), "-r and --export-dynamic may not be used together"),
        ) if condition]
        elf_type = 1 if partial else 3 if shared or pie else 2
        for ordered in (groups, reversed(groups)):
            flags = [word for group in ordered for word in group]
            for limit in ((0, 1, 2) if expected else (0,)):
                messages = expected[:limit] + [notice] if limit and len(expected) > limit else expected
                check([*flags, f"--error-limit={limit}"], messages, elf_type)
                count += 1

    partial_shared = ["-r and -shared may not be used together", "-r and --export-dynamic may not be used together"]
    for final_limit in (1, 2, 3):
        check(["--error-limit=0", "-E", "--gdb-index", "-pie", "--icf=safe", "-r", "-shared",
               "--no-export-dynamic", "--no-gdb-index", "-no-pie", "--icf=none", f"--error-limit={final_limit}"],
              [partial_shared[0], notice] if final_limit == 1 else partial_shared, None)
        count += 1
    (work / "no-input.ld").write_text("SECTIONS {}\n")
    for extra in ([], ["--defsym=x=1"], ["-T", "no-input.ld"], ["-m", "elf_x86_64"], ["--start-lib", "--end-lib"]):
        for flags in (["-shared", "-pie"], ["-r", "-E", "--icf=safe"], ["-r", "-pie", "-F", "x"]):
            check([*flags, *extra, "--error-limit=1"], ["no input files"], None, inputs=())
            count += 1
    check(["-shared", "-pie", "--just-symbols=entry.o"], ["-shared and -pie may not be used together"], None, inputs=())
    return count + 1 + lld_conflict_aliases(check)


def lld_information_survey(work, drivers):
    image = work / "information-output"

    def invoke(command, flags, existing=False):
        image.unlink(missing_ok=True)
        if existing:
            image.write_bytes(b"prior output")
        result = subprocess.run([*command, "-o", image, *flags], cwd=work, capture_output=True, timeout=10)
        output = image.read_bytes() if image.exists() else None
        require(result.returncode == 0 and not result.stderr and output == (b"prior output" if existing else None),
                (command, flags, result.stderr))
        return result.stdout

    modes = (("-shared", "-pie"), ("-pie", "-shared"), ("-r", "-pie"), ("-r", "-shared"),
             ("-shared", "-r", "-pie"), ("-pie", "-no-pie", "-shared"))
    count = 0
    exercised = set()
    for command in drivers:
        help_text = invoke(command, ["--help"])
        version = invoke(command, ["--version"])
        require(b"usage:" in help_text.lower() and b"LLD" in version and help_text != version, command)
        for mode, inputs in product(modes, ([], ["entry.o"], ["missing-input.o"])):
            requests = [(["--help"], help_text), (["--version"], version), (["-help"], help_text),
                        (["-version"], version), (["--help", "--version"], help_text), (["--version", "--help"], help_text),
                        (["-v", "--version"], version), (["--version", "-V"], version),
                        (["-V", "--help"], help_text), (["--help", "-v"], help_text),
                        (["-e", "--help", "--version"], version), (["-e", "--version", "--help"], help_text)]
            if not inputs:
                requests.extend([(["-v"], version), (["-V"], version)])
            for flags, expected in requests:
                if len(flags) == 1:
                    exercised.add(flags[0])
                for words in ([*flags, *mode, *inputs], [mode[0], *flags, *inputs, *mode[1:]], [*mode, *inputs, *flags]):
                    require(invoke(command, words, existing=count % 2 == 1) == expected, (command, words))
                    count += 1
    inventory = Path(__file__).resolve().parents[1] / "crates/bald-driver-options/tests/data/elf-option-effects.txt"
    listed = set()
    for line in inventory.read_text().splitlines():
        if line.startswith("driver-information "):
            _, form, *words = line.split()
            listed.update((form, word) for word in words)
    # The two verbose spellings can continue linking.
    terminating = listed - {("flag", "--verbose"), ("flag", "-verbose")}
    checked = {("flag", word) for word in exercised}
    require(checked == terminating, ("ELF information spellings", terminating - checked, checked - terminating))
    return count


def version_handoff_survey(work, elf_drivers, wasm_drivers):
    image = work / "version-output"
    prior = b"previous output"

    def invoke(command, flags, stdout_image=False):
        image.write_bytes(prior)
        result = subprocess.run([*command, *flags, "-o", "-" if stdout_image else image], cwd=work,
                                capture_output=True, timeout=10)
        return result, image.read_bytes()

    count = 0
    for wasm, drivers in ((False, elf_drivers), (True, wasm_drivers)):
        obj = "probe.o" if wasm else "entry.o"
        for index, command in enumerate(drivers):
            control, saved = invoke(command, ["--version", obj])
            version = control.stdout
            require(control.returncode == 0 and not control.stderr and version.count(b"\n") == 1
                    and b"LLD" in version and (b"GNU" in version) != wasm and saved == prior, command)
            for short in (["-v"], ["-V"], ["-v", "-V"]):
                cases = [
                    (["-r", obj], None, True),
                    (["-r", "-pie", obj], b"-r and -pie may not be used together", False),
                    (["-r", "-E", obj], None if wasm else b"-r and --export-dynamic may not be used together", wasm),
                    (["--version", "-r", "-pie", obj], None, False),
                ]
                if wasm:
                    cases.extend([
                        (["--section-start=.x=q", obj], b"--section-start=.x=q", False),
                        (["--section-start=.x=q", "--version", obj], b"--section-start=.x=q", False),
                        (["--global-base=q", obj], b"global", False),
                    ])
                else:
                    cases.extend([
                        (["--section-start=.x=q", obj], b"invalid argument" if index == 0 else b"cannot parse address", False),
                        (["-r", "-pie", "--just-symbols=missing"], None, False),
                    ])
                for flags, error, linked in cases:
                    for words in ([*short, *flags], [*flags, *short]):
                        result, data = invoke(command, words)
                        require(result.returncode == int(error is not None) and result.stdout == version
                                and (error in result.stderr if error else not result.stderr),
                                (command, words, result.returncode, result.stdout, result.stderr))
                        if linked:
                            require(data.startswith(b"\0asm\x01\0\0\0") if wasm else Elf(data).type == 1, words)
                        else:
                            require(data == prior, (command, words, "replaced output"))
                        count += 1

            # In both grammars -e consumes the following word even when it spells a version switch.
            result, _ = invoke(command, ["-r", "-e", "-v", obj])
            require(not result.stdout and b"entry" in result.stderr, (command, result.stdout, result.stderr))
            count += 1
            if index:
                # Bald reserves stdout for the image. ELF rejects a report collision while Wasm uses stderr.
                result, data = invoke(command, ["-r", "-v", obj], stdout_image=True)
                if wasm:
                    ok = result.returncode == 0 and result.stdout.startswith(b"\0asm") and result.stderr == version
                else:
                    ok = (result.returncode == 1 and not result.stdout
                          and b"both the linked image and text reports" in result.stderr)
                require(ok and data == prior, (command, result.returncode, result.stderr))
                count += 1
    return count


def short_version_inputs_survey(work, elf_drivers, wasm_drivers):
    output = work / "short-version-result"
    prior = b"keep this image"
    (work / "version-input.ld").write_text("INPUT(entry.o)\n")
    native_name = os.fsdecode(b"version-\xff.o")
    (work / native_name).write_bytes((work / "entry.o").read_bytes())
    for name, obj in (("elf", "entry.o"), ("wasm", "probe.o")):
        subprocess.run(["llvm-ar", "rcs", f"libversion-{name}.a", obj], cwd=work, check=True)

    def run(command, words):
        output.write_bytes(prior)
        result = subprocess.run([*command, *words, "-o", output], cwd=work, capture_output=True, timeout=10)
        require(output.read_bytes() == prior, (command, words, "version or rejection replaced output"))
        return result

    inventories = Path(__file__).resolve().parents[1] / "crates/bald-wasm-args/tests/data/option-effects.txt"
    families = {words[0]: words[1:] for line in inventories.read_text().splitlines()
                if (words := line.split()) and words[0] in ("version", "version-and-link")}
    count = 0
    for wasm, drivers in ((False, elf_drivers), (True, wasm_drivers)):
        for index, driver in enumerate(drivers):
            control = run(driver, ["--version", "probe.o" if wasm else "entry.o"])
            require(control.returncode == 0 and not control.stderr and (b"GNU" in control.stdout) != wasm, driver)
            for long in families["version"]:
                check = run(driver, [long, "probe.o" if wasm else "entry.o", "-r", "-pie"])
                # Wasm validates link-only conflicts after a terminating version.
                require(check.returncode == 0 and not check.stderr and check.stdout == control.stdout, (driver, long))
                count += 1
            library = "version-wasm" if wasm else "version-elf"
            cases = [(["-L.", "-l" + library], False), (["-L", ".", "-l", library], False)]
            if not wasm:
                cases += [(["-lmissing"], False), (["-T", "version-input.ld"], False),
                          (["--just-symbols=missing", "-lmissing"], False), (["version-input.ld"], True),
                          (["-L.", "-l" + library, native_name], True), ([native_name, "-L.", "-l" + library], True)]
            else:
                cases += [(["-L.", "-l" + library, "probe.o"], True)]
                if index != 2:  # An absent library supplies no evidence to the automatic driver.
                    cases += [(["-lmissing"], False)]
            for short, (inputs, conflict) in product(families["version-and-link"], cases):
                for words in ([short, "-r", *inputs, "-pie"], [*inputs, "-pie", "-r", short]):
                    result = run(driver, words)
                    require(result.stdout == control.stdout and result.returncode == int(conflict)
                            and (b"-r and -pie may not be used together" in result.stderr if conflict else not result.stderr),
                            (driver, words, result.returncode, result.stdout, result.stderr))
                    count += 1
    return count


def output_format_survey(work, drivers, lld):
    marker = bytes.fromhex("b8 13 57 24 68 c3")
    obj = work / "writer.o"
    obj.write_bytes(assemble(work, ".globl _start\n_start: .byte " + ",".join(map(str, marker))
                             + '\n.section .note.GNU-stack,"",@progbits\n'))
    names = ("elf64-x86-64", "binary")
    for position, name in product(("a", "b"), names):
        (work / f"{position}-{name}.ld").write_text(f"OUTPUT_FORMAT({name})\n")
    output = work / "writer-image"
    count = 0
    # Exercise both argument forms in the winning position, including when
    # they supersede an invalid name. A new LLD spelling must join the survey.
    inventory = Path(__file__).resolve().parents[1] / "crates/bald-driver-options/tests/data/elf-option-effects.txt"
    forms = {tuple(line.split()[1:]) for line in inventory.read_text().splitlines()
             if line.startswith("output-format ")}
    require(forms == {("joined", "--oformat="), ("separate", "--oformat")}, forms)
    for first, second in product(names, repeat=2):
        scripts = ["-T", f"a-{first}.ld", "-T", f"b-{second}.ld"]
        cases = [(scripts, first == "binary")]
        for old, winner in product((*names, "overwritten-invalid"), names):
            raw = winner == "binary" or lld and first == "binary"
            for cli in ([f"--oformat={old}", "--oformat", winner], ["--oformat", old, f"--oformat={winner}"]):
                cases.extend(((scripts + cli, raw), (cli + scripts, raw)))
        for flags, raw in cases:
            for driver in drivers:
                output.unlink(missing_ok=True)
                result = subprocess.run([*driver, *flags, obj, "-o", output], cwd=work,
                                        capture_output=True, timeout=10)
                require(result.returncode == 0 and not result.stderr and not result.stdout,
                        (driver, flags, result.stderr))
                data = output.read_bytes()
                if raw:
                    require(data == marker, (driver, flags, "raw output did not match .text", data[:32]))
                else:
                    elf = Elf(data)
                    code = [elf.body(section) for section in elf.sections if section["name"] == ".text"]
                    require(elf.type == 2 and code == [marker], (driver, flags, elf.type, code))
                count += 1
    return count


def lld_input_errors_survey(work, drivers):
    output = work / "rejected-inputs"
    prior = b"preserve the previous output"
    limit_notice = "too many errors emitted, stopping now (use --error-limit=0 to see all errors)"
    cases = []
    for slot, (limit_words, limit), warnings in product(
        range(4), (([], 20), (["--error-limit=0"], 0), (["--error-limit=1"], 1),
                   (["--error-limit=3", "--error-limit", "2"], 2)),
        ([], ["-w"], ["--fatal-warnings"], ["--noinhibit-exec"]),
    ):
        words = [["absent-one.o"], ["-l", "absent"], ["absent-two.o"]]
        words.insert(slot, ["entry.o"])
        cases.append(([*warnings, *limit_words, *(word for group in words for word in group)], limit,
                      ["cannot open absent-one.o: No such file or directory", "unable to find library -labsent",
                       "cannot open absent-two.o: No such file or directory"]))
    for size in (15, 16, 17, 19, 20, 21):
        absent = [f"absent-{index}.o" for index in range(size)]
        cases.append((["--threads=2", *absent, "entry.o"], 20,
                      [f"cannot open {name}: No such file or directory" for name in absent]))
    for words, limit, errors in cases:
        expected = errors[:limit] + [limit_notice] if limit and len(errors) > limit else errors
        for command in drivers:
            output.write_bytes(prior)
            result = subprocess.run([*command, *words, "-o", output], cwd=work,
                                    capture_output=True, text=True, timeout=10)
            lines = [re.sub(r"^(?:ld\.lld: error|bald: error(?:\[environment\])?): ", "", line)
                     .removesuffix(" (os error 2)") for line in result.stderr.splitlines()]
            require(result.returncode == 1 and not result.stdout and lines == expected and output.read_bytes() == prior,
                    (command, words, expected, result.stdout, result.stderr))
    return len(cases) * len(drivers)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linker", type=Path, help="run the native comparisons with this universal bald binary")
    args = parser.parse_args()
    if args.linker:
        linker = args.linker.resolve(strict=True)
    else:
        verify_policy_harnesses(("final_cli_entry_replaces_every_prior_source_and_preserves_empty_option_semantics",),
                                ("an LLVM empty option clears a native script name", "GNU retains an explicit empty entry",
                                 "a frontend may request an explicit empty entry", "a four-byte UTF-8 name reaches the handoff"),
                                package="bald-args-common", extra_args=("-Z", "stubbing"))
        verify_policy_harnesses(("explicit_elf_entry_overrides_script_entry_and_script_defaults",
                                 "elf_script_entry_preserves_symbol_bytes",
                                 "an_augmenting_script_preserves_the_gnu_builtin_entry_when_no_script_replaces_it"),
                                ("explicit && has_script_entry && replaces_sections",
                                 "!explicit && !has_script_entry && replaces_sections && !lld",
                                 "len == 1 && bytes[0] == 0xff", "!cli && !lld && !replaces"), extra_args=("-Z", "stubbing"))
        verify_policy_harnesses(("superseded_default_scripts_are_checked_by_lld_and_only_the_winner_is_interpreted",
                                 "directive_only_replacements_require_resolution_of_retained_gnu_insert_anchors",
                                 "a_named_gnu_insertion_uses_anchors_from_the_selected_layout"),
                                ("lld && absent && result.is_err()", "!lld && explicit && !replaces && result.is_ok()",
                                 "replacement resolves retained anchors", "insertions follow the active layout"),
                                package="bald-args-script-command", extra_args=("-Z", "stubbing", "-Z", "restrict-vtable"))
        verify_policy_harnesses(
            ("build_id_replacement", "build_id_hex_replacement", "build_id_uuid_replacement"),
            ("UUID descriptor selected", "entropy failure reported"), package="bald-args-build-id",
            extra_args=("-Z", "stubbing"))
        verify_policy_harnesses(("thread_selection_and_thinlto_override",),
                                ("explicit ThinLTO jobs override the spelling",), package="bald-args-spelling")
        verify_policy_harnesses(("non_shared_filtee_diagnostics_follow_driver_order_and_limit",),
                                ("filter && aux && !shared && lld && limit == 1",), package="bald-elf-error-policy")
        verify_policy_harnesses(("gnu_relocatable_conflicts_identify_the_active_mode_and_preserve_state",),
                                ("a superseded shared request precedes the conflict", "the active shared request conflicts"),
                                package="bald-args-output-mode")
        verify_policy_harnesses(("elf_information_precedence_respects_option_ownership_in_every_output_mode",),
                                ("help survives a later version in conflicting modes", "an entry named --help is data"),
                                package="bald-args-parse-a", extra_args=("-Z", "stubbing"))
        verify_policy_harnesses(("elf_input_errors_keep_command_order_and_only_limit_a_nonempty_suffix",),
                                ("all inputs succeed", "the final real error exactly fills the budget",
                                 "two ordered failures are followed by a truncation notice"),
                                package="bald-args-diagnostics", extra_args=("-Z", "stubbing"))
        verify_policy_harnesses(("rejected_elf_options_share_the_input_budget_in_argv_order",),
                                ("format error exhausts the budget ahead of an input",
                                 "ordered symbol donors include a tie before the first file",
                                 "all inputs succeed and reveal the mode conflict"),
                                package="bald-args-diagnostics",
                                extra_args=("-Z", "stubbing", "-Z", "restrict-vtable", "--solver", "minisat"),
                                cbmc_args=("--arrays-uf-never", "--object-bits", "12"))
        verify_policy_harnesses(("first_script_format_and_final_cli_format_select_the_elf_writer",),
                                ("script binary survives an explicit ELF format in LLD",
                                 "an explicit ELF format overrides script binary in GNU",
                                 "a later binary directive cannot replace an earlier ELF directive"),
                                package="bald-args-state",
                                extra_args=("-Z", "stubbing", "-Z", "restrict-vtable", "--solver", "minisat"),
                                cbmc_args=("--arrays-uf-always", "--object-bits", "12"))
        verify_policy_harnesses(("only_llvm_style_script_search_can_see_later_directories",),
                                ("mode == ParserDriver::Native && policy == ScriptSearch::AtExplicitScript",),
                                package="bald-args-pe-gnu")
        verify_policy_harnesses(("lld_search_path_operand_role",), (), package="bald-driver-options")
        verify_policy_harnesses(("first_existing_candidate_and_miss_prefix",),
                                ("actual == Some(5) && exact",), package="bald-input-selection")
        verify_policy_harnesses(("rooted_native_exact_library_keeps_each_search_directory",),
                                ("actual == Some(b'b')",), package="bald-input-selection")
        verify_output_conflict_harnesses()
        verify_loader_string_harnesses()
        linker = build_linker("bald")
    with tempfile.TemporaryDirectory(prefix="bald-selections-") as directory:
        work = Path(directory)
        code = ".text\n.space 16\n" + "".join(f".globl {name}\n{name}: ret\n" for name in ENTRY_SYMBOLS)
        (work / "entry.o").write_bytes(assemble(work, code + '.section .note.GNU-stack,"",@progbits\n'))

        def bald(name):
            path = work / name
            path.symlink_to(linker)
            return [path, "--no-fork", "--no-incremental", "--threads=1"]

        automatic = bald("bald")
        # The standalone ELF binary can pass every ELF case, even when invoked as "bald".
        subprocess.run(["clang", "--target=wasm32", "-x", "c", "-c", "-", "-o", "probe.o"], cwd=work,
                       input=b"int probe(void) { return 1; }", check=True)
        subprocess.run([*automatic, "-r", "probe.o", "-o", "probe.out"], cwd=work, check=True)
        require((work / "probe.out").read_bytes()[:8] == b"\0asm\x01\0\0\0", "expected automatic Wasm dispatch")
        entries = defaults = auto_scripts = filtees = auto_filtees = writers = 0
        for name in ["ld.bfd", "ld.lld"]:
            ref = reference_lld(name) if name == "ld.lld" else shutil.which(name)
            require(ref, f"{name} must be on PATH")
            driver = bald(name)
            entries += script_entry_survey(work, driver, ref, name == "ld.lld")
            if name == "ld.lld":
                entries += script_entry_survey(work, automatic, ref, True)
            drivers = [[ref], driver]
            if name == "ld.lld":
                drivers.append(automatic)
            if name == "ld.bfd":
                gnu_searches = gnu_library_survey(work, drivers)
            else:
                rooted_searches = rooted_script_library_survey(work, drivers)
            writers += output_format_survey(work, drivers, name == "ld.lld")
            count = default_script_survey(work, drivers, name == "ld.lld")
            defaults += count
            if name == "ld.lld":
                searches = ordered_script_search_survey(work, drivers)
                auto_scripts = count
                information = lld_information_survey(work, drivers)
                failures = lld_input_errors_survey(work, drivers)
                modes = lld_output_conflict_survey(work, drivers)
                wasm_drivers = [[reference_lld("wasm-ld")], bald("wasm-ld"), automatic]
                banners = version_handoff_survey(work, drivers, wasm_drivers)
                version_inputs = short_version_inputs_survey(work, drivers, wasm_drivers)
            count = filtee_survey(work, ref, driver, automatic, name == "ld.lld")
            filtees += count
            if name == "ld.lld":
                auto_filtees = count
            options = ("--build-id=bad", "--build-id=0x12345678", "--build-id=none", "--build-id")
            cases = list(product(options, repeat=2))
            if name == "ld.lld":
                cases.extend([("--threads=0x2",), ("--threads=0x2", "--thinlto-jobs=3"),
                              ("--thinlto-jobs=3", "--threads=0x2"), ("--threads=0x2", "--threads=2"),
                              ("--threads=2", "--threads=0x2")])
            for flags in cases:
                expected = outcome(work, [ref], flags)
                actual = outcome(work, driver, flags)
                require(actual == expected, (name, flags, expected, actual))
        native = bald("bald-elf")
        for disable in ("--no-build-id", "--build-id=none"):
            require(outcome(work, native, ("--build-id=bad", disable)) == ("ok", None), disable)
    print(f"Verified {gnu_searches} GNU positional library searches, {rooted_searches} rooted script library searches, {searches} ordered script and archive searches, {writers} output format selections, {entries} paired entry selections, {defaults} paired script selections, "
          f"{auto_scripts} automatic script selections, {filtees} paired filtee selections, "
          f"{auto_filtees} automatic filtee selections, {information} information invocations, {modes} output-mode cases "
          f"on each of three drivers, {banners} version handoffs, {version_inputs} version/input selections, {failures} input failure invocations, 37 paired build-ID or job selections and two native regressions.")


if __name__ == "__main__":
    main()
