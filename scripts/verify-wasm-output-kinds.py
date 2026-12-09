"""Compare WebAssembly output-kind diagnostics and linked artifacts with LLVM wasm-ld."""
import argparse
from itertools import combinations, permutations, product
from pathlib import Path
import re
import subprocess
import tempfile


def artifact(image):
    yaml = subprocess.check_output(["obj2yaml", image], text=True)
    if not yaml.startswith("--- !WASM"):
        raise ValueError(f"expected a WebAssembly file at {image}")
    sections = re.split(r"^  - Type:\s+", yaml, flags=re.M)[1:]
    metadata, imports, exports = set(), set(), set()
    for section in sections:
        kind, _, contents = section.partition("\n")
        if kind == "CUSTOM":
            name = re.search(r"^    Name:\s+(\S+)", contents, re.M)[1]
            if name in ("linking", "dylink.0"):
                metadata.add(name)
        elif kind == "IMPORT":
            imports.update(re.findall(r"- Module:\s+(\S+)\n\s+Field:\s+(\S+)\n\s+Kind:\s+(\S+)", contents))
        elif kind == "EXPORT":
            exports.update(re.findall(r"- Name:\s+(\S+)\n\s+Kind:\s+(\S+)", contents))
    return frozenset(metadata), frozenset(imports), frozenset(exports)


def table_artifact(image):
    yaml = subprocess.check_output(["obj2yaml", image], text=True)
    imported = re.search(r"^        Field:\s+__indirect_function_table\n        Kind:\s+TABLE$", yaml, re.M)
    defined = re.search(r"^  - Type:\s+TABLE$", yaml, re.M)
    exported = bool(re.search(r"- Name:\s+__indirect_function_table\n\s+Kind:\s+TABLE$", yaml, re.M))
    if imported and defined:
        raise ValueError("the fixture has both a defined and an imported table")
    section = imported or defined
    if not section:
        if exported:
            raise ValueError("exported table without an import or definition")
        return None
    limits = re.match(r"\n\s+(?:Table|Tables):\n\s+-? *Index:\s+0\n\s+ElemType:\s+(\S+)\n\s+Limits:\n"
                      r"(?:\s+Flags:\s+\[ ([^\]]+) \]\n)?\s+Minimum:\s+(\S+)(?:\n\s+Maximum:\s+(\S+))?",
                      yaml[section.end():])
    if not limits:
        raise ValueError(("unreadable ABI table", yaml[section.end():][:250]))
    element, flags, minimum, maximum = limits.groups()
    return bool(imported), exported, element, flags, int(minimum, 0), int(maximum, 0) if maximum else None


def outcome(driver, flags, obj, image, read_image=artifact, *, provide_output=True, include_stdout=False):
    image.unlink(missing_ok=True)
    command = [driver, *flags, obj]
    if provide_output:
        command.extend(["-o", image])
    result = subprocess.run(command, capture_output=True, text=True, timeout=15)
    if ("--help" in flags or "--version" in flags) and not result.stdout:
        raise ValueError((command, "missing information banner"))
    if result.returncode < 0:
        raise ValueError((command, result.returncode))
    if result.returncode:
        if include_stdout and result.stdout:
            raise ValueError((command, "rejected link wrote a report", result.stdout))
        if image.exists():
            raise ValueError((command, "rejected link produced a file"))
        # Strip only the driver-specific error prefix. Keep every diagnostic in order.
        lines = result.stderr.strip().splitlines()
        return result.returncode, tuple(re.sub(r"^.*?: error(?:\[[^]]+\])?: ", "", line) for line in lines)
    if result.stderr:
        raise ValueError((command, result.stderr))
    if "--help" in flags or "--version" in flags:
        if image.exists() or not result.stdout:
            raise ValueError((command, "expected information without a linked file"))
        return "information"
    contents = read_image(image)
    return (contents, result.stdout) if include_stdout else contents


def compare(linker, reference, work):
    flags = ("-r", "--shared", "--pie", "--no-pie")
    cases = {seq for length in range(4) for seq in product(flags, repeat=length)}
    cases.update(permutations(flags))
    for reloc in ("-r", "-relocatable", "--relocatable"):
        for shared in ("-shared", "--shared"):
            for pie in ("-pie", "--pie"):
                for cancel in ("-no-pie", "--no-pie"):
                    cases.add((reloc, shared, pie, cancel))
                    cases.add((cancel, shared, reloc, pie))
    for mode in ((), ("-r",), ("--shared",), ("--pie",), ("-r", "--shared")):
        for option in ("--no-entry", "--no-gc-sections", "--export-dynamic", "--no-export-dynamic"):
            cases.add((*mode, option))
    for opt in ("--version", "--help", "--error-limit=0", "--error-limit=1", "--error-limit=2"):
        cases.add(("--pie", "--shared", "-r", opt))
    cases = {("--experimental-pic", *seq) for seq in cases}
    # LLD 22 additionally warns that PIC is experimental. Bald follows the
    # pinned LLD 23 here, including when warnings are promoted to errors.
    reference_version = subprocess.check_output([reference, "--version"], text=True)
    if not re.search(r"\bLLD 22\.", reference_version):
        for seq in ((), ("-r",), ("--shared",), ("--pie",), ("-r", "--shared"), ("-r", "--pie", "--shared"),
                    ("--pie", "--no-pie", "-r")):
            cases.add(seq)
            cases.add((*seq, "--fatal-warnings"))
    for width in (32, 64):
        obj = work / f"start{width}.o"
        subprocess.run(["clang", f"--target=wasm{width}", "-fPIC", "-x", "c", "-c", "-", "-o", obj],
                       input='void _start(void) {} __attribute__((visibility("default"))) int visible(void) { return 7; }',
                       text=True, check=True)
        canonical = {}
        for seq in sorted(cases):
            args = (f"-mwasm{width}", *seq)
            expected = outcome(reference, args, obj, work / "ref.wasm")
            got = outcome(linker, args, obj, work / "bald.wasm")
            if got != expected:
                raise ValueError((args, expected, got))
            if seq[:1] == ("--experimental-pic",) and seq[1:] in ((), ("-r",), ("--shared",), ("--pie",), ("-r", "--shared")):
                canonical[seq[1:]] = expected
        if len(set(canonical.values())) != 5 or canonical["-r", "--shared"][0] != {"linking", "dylink.0"}:
            raise ValueError(("the fixture must distinguish all five output kinds", canonical))
    return len(cases) * 2


def compare_tables(linker, reference, work):
    options = ["--import-table", "--export-table", "--growable-table", "--shared-memory"]
    if "--cooperative-threading" in subprocess.check_output([reference, "--help"], text=True):
        options.append("--cooperative-threading")
    modes = ((), ("-r",), ("--shared",), ("--pie",), ("-r", "--shared"))
    cases = {(*mode, *flags) for mode in modes for length in range(len(options) + 1)
             for flags in combinations(options, length)}
    for mode in modes:
        for flags in ((), ("--import-table",), ("--export-table",), ("--growable-table",)):
            cases.add((*mode, *flags, "--export-all"))
    for tail in ("--help", "--version", "--error-limit=0", "--error-limit=1", "--error-limit=2"):
        for flags in (("--import-table", "--export-table"), ("-r", "--export-table"), ("--pie", "--export-table"),
                      ("--pie", "--shared", "--export-table"), ("-r", "--shared", "--export-table", "--growable-table")):
            cases.add((*flags, tail))
    # Configuration errors precede the version early exit. Exercise every
    # truncation boundary with errors from numeric, table, memory and thread flags.
    numeric = ("--initial-heap=x", "--initial-memory=y", "--max-memory=1", "--no-growable-memory", "--page-size=z")
    interfaces = ("-r", "--shared", "--export-table", "--growable-table", "--export-memory", "--shared-memory")
    if "--cooperative-threading" in options:
        interfaces += ("--cooperative-threading",)
        for order in permutations(("--shared-memory", "--cooperative-threading")):
            for tail in ((), ("--version",), ("--help",), (order[0], "--version")):
                cases.add((*order, *tail))
    for flags in ((*numeric, *interfaces), tuple(reversed((*numeric, *interfaces)))):
        cases.add((*flags, "--help"))
        for limit in range(12):
            cases.add((*flags, f"--error-limit={limit}", "--version"))
    for flags in (("--export-table", "--pie", "--no-pie"), ("--export-table", "--no-pie", "--pie"),
                  ("--growable-table", "--growable-table", "-r"), ("--export-table", "--import-table", "-r")):
        cases.add(flags)
    count = 0
    for width in (32, 64):
        for used in (False, True):
            source = "void _start(void) {}"
            if used:
                source += ' __attribute__((export_name("call"))) int call(int (*f)(void)) { return f(); }'
            obj = work / "table.o"
            subprocess.run(["clang", f"--target=wasm{width}", "-O2", "-fPIC", "-matomics", "-mbulk-memory",
                            "-x", "c", "-c", "-", "-o", obj], input=source, text=True, check=True)
            for seq in sorted(cases):
                args = (f"-mwasm{width}", "--experimental-pic", *seq)
                expected = outcome(reference, args, obj, work / "ref.wasm", table_artifact)
                got = outcome(linker, args, obj, work / "bald.wasm", table_artifact)
                if got != expected:
                    raise ValueError((args, "live indirect call" if used else "unused table", expected, got))
                if not seq and (expected is not None) != used:
                    raise ValueError(("fixture failed to distinguish live and unused tables", used, expected))
                count += 1
    return count


def partial_shape(image):
    yaml = subprocess.check_output(["obj2yaml", image], text=True)
    elements = re.findall(r"- Offset:\n\s+Opcode:\s+(I(?:32|64)_CONST)\n\s+Value:\s+(\d+)\n"
                          r"\s+Functions:\s+\[ ([^\]]+) \]", yaml)
    code = tuple(re.findall(r"^        Body:\s+(\S+)", yaml, re.M))
    if len(elements) != 1 or not code:
        raise ValueError(("expected one active element segment and live code", image, elements))
    opcode, base, functions = elements[0]
    return table_artifact(image), opcode, int(base), tuple(map(int, functions.split(", "))), code


def compare_partial_bases(linker, reference, work):
    source = """
        static int a(void) { return 7; }
        static int b(void) { return 9; }
        __attribute__((export_name("first"))) unsigned long first(void) { return (unsigned long)&a; }
        __attribute__((export_name("again"))) unsigned long again(void) { return (unsigned long)&a; }
        __attribute__((export_name("second"))) unsigned long second(void) { return (unsigned long)&b; }
        void _start(void) {}
    """
    count = 0
    for width in (32, 64):
        obj = work / "addresses.o"
        subprocess.run(["clang", f"--target=wasm{width}", "-O2", "-fPIC", "-x", "c", "-c", "-", "-o", obj],
                       input=source, text=True, check=True)
        for base in (0, 7, 127):
            partials = (work / "llvm.o", work / "bald.o")
            args = (f"-mwasm{width}", "-r", f"--table-base={base}")
            shapes = [outcome(driver, args, obj, path, partial_shape)
                      for driver, path in zip((reference, linker), partials)]
            descriptor, opcode, start, functions, _ = shapes[0]
            if (shapes[0] != shapes[1] or not descriptor[0] or opcode != f"I{width}_CONST"
                    or start != max(1, base) or len(set(functions)) != len(functions) or len(functions) != 2
                    or descriptor[-2:] != (start + 2, None)):
                raise ValueError(("partial table, active elements or patched code differ", args, shapes))
            count += 1
            for consumer in (reference, linker):
                args = (f"-mwasm{width}", "--table-base=13")
                final = [outcome(consumer, args, path, work / "final.wasm", partial_shape) for path in partials]
                if final[0] != final[1] or final[0][2] != 13:
                    raise ValueError(("second-stage link differs", consumer, width, base, final))
                count += 1
    return count


def memory_interface(image):
    yaml = subprocess.check_output(["obj2yaml", image], text=True)
    # Compare the scalar spellings from the same reader, including quoted empty names.
    imports = re.findall(r"^      - Module: +(.+)\n        Field: +(.+)\n        Kind: +MEMORY$", yaml, re.M)
    definitions = re.findall(r"^  - Type: +MEMORY$", yaml, re.M)
    exports = re.findall(r"^      - Name: +(.+)\n        Kind: +MEMORY\n        Index: +(\d+)$", yaml, re.M)
    if len(imports) + len(definitions) != 1 or len(exports) > 1 or any(index != "0" for _, index in exports):
        raise ValueError(("invalid memory interface", imports, definitions, exports))
    return tuple(imports), tuple(exports)


def compare_memory_interfaces(linker, reference, work):
    cases = set()
    for mode in ((), ("-r",), ("--pie",), ("--shared",), ("-r", "--shared")):
        for imp in ((), ("--import-memory",), ("--import-memory=heap",), ("--import-memory=host,field",)):
            for exp in ((), ("--export-memory",), ("--export-memory=public",)):
                cases.add((*mode, *imp, *exp))
        for flag in ("--import-memory", "--export-memory"):
            for operands in (("",), (",",), (",field",), ("host,",), ("host,a,b",), ("δοκιμή,名=1",),
                             (None, "old", "new"), ("old", None), ("old", "new", None), ("old", "", None)):
                cases.add((*mode, *(flag if name is None else f"{flag}={name}" for name in operands)))
        cases.add((*mode, "--import-memory=host,field", "--export-memory=visible", "--export-all"))
        cases.add((*mode, "--export-memory=visible", "--import-memory", "--export-memory", "--import-memory=x,"))
    for mode in (("--shared",), ("-r", "--shared"), ("--pie", "--shared"),
                 ("-r", "--pie", "--shared", "--no-pie")):
        for table in ((), ("--export-table",), ("--export-table", "--growable-table")):
            for tail in ((), ("--version",), ("--help",), ("--error-limit=0",),
                         ("--error-limit=1",), ("--error-limit=2",), ("--error-limit=3",)):
                cases.add((*mode, "--export-memory=", *table, *tail))
    for width in (32, 64):
        obj = work / "memory-name.o"
        subprocess.run(["clang", f"--target=wasm{width}", "-O2", "-fPIC", "-x", "c", "-c", "-", "-o", obj],
                       input="void _start(void) {}", text=True, check=True)
        for seq in sorted(cases):
            args = (f"-mwasm{width}", "--experimental-pic", *seq)
            reference_interface = outcome(reference, args, obj, work / "ref.wasm", memory_interface)
            got = outcome(linker, args, obj, work / "bald.wasm", memory_interface)
            if got != reference_interface:
                raise ValueError((args, reference_interface, got))
    return len(cases) * 2


def strip_artifact(image):
    yaml = subprocess.check_output(["obj2yaml", image], text=True)
    names = set(re.findall(r"^    Name: +([^\n]+)$", yaml, re.M))
    bodies = tuple(re.findall(r"^        Body: +([A-Fa-f0-9]+)$", yaml, re.M))
    if not bodies:
        raise ValueError(("missing code", image))
    return ".debug_info" in names, "name" in names, bodies


def compare_link_checks(linker, reference, work):
    count = 0
    maximal = ("--shared", "--pie", "-r", "--compress-relocations", "-eentry", "--gc-sections",
               "-uforced", "--shared-memory", "--global-base=64", "--table-base=12")
    cases = set()
    for seq in (maximal, tuple(reversed(maximal)),
                ("--import-table", "--export-table", "--compress-relocations"),
                ("-r", "--compress-relocations")):
        for output in (False, True):
            for limit in range(14):
                cases.add(((*seq, f"--error-limit={limit}"), output))
            for info in ("--help", "--version"):
                cases.add(((*seq, info), output))
    for mode in (("-r",), ("-r", "--shared"), ("--pie",), ("--shared",)):
        for flag in ("--global-base=1", "--table-base=2", "--gc-sections", "-eentry", "-uforced", "--shared-memory"):
            cases.add(((*mode, flag, "--compress-relocations"), True))
    # Repairs must clear exactly their own request, regardless of earlier operands.
    for repair in (("--no-entry",), ("--no-gc-sections",), ("--no-pie",), ("--global-base=0",),
                   ("--table-base=0",), ("-s",), ("-S",)):
        cases.add(((*maximal, *repair), True))
    for width in (32, 64):
        obj = work / "strip.o"
        subprocess.run(["clang", f"--target=wasm{width}", "-O1", "-g", "-fPIC", "-matomics", "-mbulk-memory",
                        "-x", "c", "-c", "-", "-o", obj], check=True, text=True,
                       input="__attribute__((noinline)) int step(int a){return a+1;} int _start(int x){return step(x);}")
        def check(seq, output=True):
            args = (f"-mwasm{width}", "--experimental-pic", "-O2", *seq)
            expected = outcome(reference, args, obj, work / "ref.wasm", strip_artifact, provide_output=output)
            actual = outcome(linker, args, obj, work / "bald.wasm", strip_artifact, provide_output=output)
            if actual != expected:
                raise ValueError((args, output, expected, actual))
            return actual

        for flags, output in sorted(cases):
            check(flags, output)
            count += 1
        shapes = {}
        for strip in ((), ("-S",), ("-s",), ("--strip-all", "-S"), ("--strip-debug", "-s")):
            for compress in ((), ("--compress-relocations",)):
                shapes[strip, compress] = check((*compress, *strip))
                count += 1
        debug, names, uncompressed = shapes[(), ()]
        compressed = shapes[("-S",), ("--compress-relocations",)][2]
        if not (debug and names and shapes[("-S",), ()] == (False, True, uncompressed)
                and shapes[("-s",), ()] == (False, False, uncompressed)
                and shapes[("--strip-all", "-S"), ("--compress-relocations",)] == (False, False, compressed)
                and sum(map(len, compressed)) < sum(map(len, uncompressed))):
            raise ValueError(("fixture did not exercise stripping and compression", shapes))
    return count


def compare_workers(linker, reference, work):
    obj = work / "workers.o"
    subprocess.run(["clang", "--target=wasm32", "-x", "c", "-c", "-", "-o", obj],
                   input="void _start(void) {}", text=True, check=True)
    cases = set()
    for option, valid in (("--threads", "010"), ("--thinlto-jobs", ""), ("--lto-partitions", "4294967297")):
        bad, good = f"{option}=bad", f"{option}={valid}"
        for seq in ((bad,), (bad, good), (good, bad)):
            for mode in ((), ("--help",), ("--version",)):
                cases.add((*seq, *mode))
    for threads in ("0x2", "010", "0", "bad"):
        for jobs in ("", "0", "all", "02", "+2", "4294967295", "4294967296"):
            pair = (f"--threads={threads}", f"--thinlto-jobs={jobs}")
            cases.update((pair, pair[::-1]))
    for errors in (("--lto-partitions=bad", "--page-size=x", "-threads=0", "-r", "--export-table"),
                   ("--thinlto-jobs=bad", "--lto-partitions=4294967296", "-r", "--compress-relocations"),
                   ("--thinlto-jobs=bad", "--lto-partitions=0", "--import-table", "--export-table"),
                   ("--entry=_start", "--thinlto-jobs=bad", "--compress-relocations", "--lto-partitions=0", "-r")):
        for seq in (errors, tuple(reversed(errors))):
            for mode in (("--help",), ("--version",), *((f"--error-limit={n}",) for n in range(6))):
                cases.add((*seq, *mode))
    for flags in sorted(cases):
        expected = outcome(reference, flags, obj, work / "ref.wasm")
        actual = outcome(linker, flags, obj, work / "bald.wasm")
        if expected != actual:
            raise ValueError((flags, expected, actual))
    return len(cases)


def compare_entries(linker, reference, work):
    modes = ((), ("--pie",), ("--shared",), ("-r",), ("-r", "--shared"), ("--pie", "--shared", "--no-pie"))
    selections = ((), ("--no-entry",), ("-e", "pick"), ("--entry=archive_entry",),
                  ("--entry=missing", "--no-entry"), ("--entry", ""), ("--no-entry", "-entry=pick"),
                  ("-epick", "--export-if-defined", "--no-entry"), ("--no-entry", "-e=pick"),
                  ("--allow-undefined", "--entry=missing"), ("--warn-unresolved-symbols", "--entry=missing"),
                  ("--no-entry", "-export-dynamic=bad"), ("-end-lib=f",), ("-emit-relocs=",),
                  ("-error-unresolved-symbols=a=b",), ("--no-entry", "--export-dynamic=bad"))
    cases = {(*mode, *selection) for mode in modes for selection in selections}
    for tail in ((), ("--version",), ("--help",), ("--error-limit=1",), ("--error-limit=2",)):
        cases.add(("-r", "--entry=pick", "--pie", "--shared", *tail))
    witnesses = {("--entry=archive_entry",): {"archive_entry"}, ("--no-entry",): set(),
                 ("--no-entry", "-export-dynamic=bad"): {"xport-dynamic=bad"}}
    for width in (32, 64):
        obj, member, archive = (work / name for name in ("entry.o", "member.o", "entry.a"))
        for path, code in ((obj, 'void _start(void) {} int pick(void) { return 7; } '
                            'int joined(void) __asm__("xport-dynamic=bad"); int joined(void) { return 73; }'),
                           (member, "int archive_entry(void) { return 11; }")):
            subprocess.run(["clang", f"--target=wasm{width}", "-fPIC", "-fvisibility=hidden", "-ffunction-sections",
                            "-x", "c", "-c", "-", "-o", path], input=code, text=True, check=True)
        subprocess.run(["llvm-ar", "rcs", archive, member], check=True)
        for flags in sorted(cases):
            args = (f"-mwasm{width}", "--experimental-pic", *flags, archive)
            expected = outcome(reference, args, obj, work / "ref.wasm")
            actual = outcome(linker, args, obj, work / "bald.wasm")
            if actual != expected:
                raise ValueError((args, expected, actual))
            # Confirm that selecting a hidden archive symbol really extracted and
            # exported it, and that disabling the entry kept it out of the image.
            if flags in witnesses:
                names = {name.strip("'") for name, kind in actual[2] if kind == "FUNCTION"}
                if names != witnesses[flags]:
                    raise ValueError(("entry fixture", flags, names))
    return 2 * len(cases)


def named_function_bodies(image):
    yaml = subprocess.check_output(["obj2yaml", image], text=True)
    names = re.search(r"^    FunctionNames:\n((?:      - Index: +\d+\n        Name: +[^\n]+\n)+)", yaml, re.M)
    if not names:
        raise ValueError(("missing function names", image))
    code = re.search(r"^  - Type: +CODE\n(.*?)(?=^  - Type:|^\.\.\.)", yaml, re.M | re.S)[1]
    by_index = dict(re.findall(r"Index: +(\d+)\n        Name: +(\S+)", names[1]))
    bodies = re.findall(r"^      - Index: +(\d+)\n(?:        .*\n)*?        Body: +(\w+)$", code, re.M)
    return [(by_index[index], body) for index, body in bodies if index in by_index]


def gc_functions(image):
    return {name: body for name, body in named_function_bodies(image)
            if name in ("live_root", "live_leaf", "dead_function")}


def compare_gc(linker, reference, work):
    count = 0
    modes = ((), ("--shared",), ("--pie",), ("-r",), ("--shared", "-r"), ("--pie", "-r", "--no-pie"))
    gc_flags = ((), ("--gc-sections",), ("-no-gc-sections",), ("-gc-sections", "--no-gc-sections"),
                ("--no-gc-sections", "--gc-sections"))
    report_flags = ((), ("--print-gc-sections",), ("-print-gc-sections", "--no-print-gc-sections"),
                    ("--no-print-gc-sections", "--print-gc-sections"))
    for width in (32, 64):
        obj = work / f"gc{width}.o"
        subprocess.run(["clang", f"--target=wasm{width}", "-O0", "-fPIC", "-fvisibility=hidden", "-ffunction-sections",
                        "-x", "c", "-c", "-", "-o", obj], check=True, text=True,
                       input="__attribute__((noinline)) int live_leaf(void) { return 17; }"
                             "int live_root(void) { volatile int x = live_leaf(); return x; } int dead_function(void) { return 37; }")
        common = (f"-mwasm{width}", "--experimental-pic", "--no-entry", "--export=live_root")
        for mode, gc, report in product(modes, gc_flags, report_flags):
            flags = (*common, *gc, *mode, *report)
            reference_result = outcome(reference, flags, obj, work / "ref.wasm", gc_functions, include_stdout=True)
            actual = outcome(linker, flags, obj, work / "bald.wasm", gc_functions, include_stdout=True)
            if actual != reference_result:
                raise ValueError((flags, reference_result, actual))
            count += 1
            collect = gc[-1] in ("--gc-sections", "-gc-sections") if gc else "-r" not in mode
            if "-r" in mode and collect:
                if actual != (1, ("-r and --gc-sections may not be used together",)):
                    raise ValueError((flags, actual))
                continue
            functions, text = actual
            print_report = bool(report and report[-1] == "--print-gc-sections" and collect)
            expected = {"live_root", "live_leaf"} if collect else {"live_root", "live_leaf", "dead_function"}
            removed = f"removing unused section {obj}:(dead_function)"
            if set(functions) != expected or (removed in text.splitlines()) != print_report or (text and not print_report):
                raise ValueError((flags, functions, text))

        for mode in (("-r",), ("-r", "--shared", "--no-gc-sections"), ("--no-gc-sections",),
                     ("--gc-sections", "--no-gc-sections"),
                     ("--no-print-gc-sections", "--gc-sections")):
            flags = (*common, "--print-gc-sections", *mode, obj)
            for driver in (linker, reference):
                # The module name records the basename of -o. Match it in both outputs.
                image = work / "-"
                file_link = subprocess.run([driver, *flags, "-o", image], capture_output=True, check=True)
                stream_link = subprocess.run([driver, *flags, "-o", "-"], capture_output=True, check=True)
                if (file_link.stdout or file_link.stderr or stream_link.stderr or not stream_link.stdout.startswith(b"\0asm")
                        or stream_link.stdout != image.read_bytes()):
                    raise ValueError((driver, flags, "expected clean module on stdout"))
            count += 1
        # Bald protects binary stdout when an active report can write text there.
        for flags in (("--print-gc-sections",), ("--no-gc-sections", "--print-gc-sections", "--print-map")):
            result = subprocess.run([linker, *common, *flags, obj, "-o", "-"], capture_output=True)
            if result.returncode != 1 or result.stdout or b"text reports to standard output" not in result.stderr:
                raise ValueError((flags, result.returncode, result.stderr))

        for flag in ("--no-gc-sections", "--gc-sections"):
            image = work / f"cached-{width}{flag}.wasm"
            command = [linker, *common, "--incremental", "--no-fork", "--stats", f"--cache={image}.cache",
                       "--print-gc-sections", flag, obj, "-o", image]
            first = subprocess.run(command, capture_output=True, check=True)
            initial = image.read_bytes()
            second = subprocess.run(command, capture_output=True, check=True)
            reports = flag == "--gc-sections"
            if (initial != image.read_bytes() or first.stdout != second.stdout or bool(second.stdout) != reports
                    or (b"null-link:" in second.stderr) == reports):
                raise ValueError(("cached GC report", command, second.stdout, second.stderr))
    return count


def compare_worker_gc(linker, reference, work):
    # Two large direct objects qualify for the worker pool and dense GC.
    # Each has a full first word, a partly live second word, empty words,
    # and a last word containing exactly one function.
    count = 8193
    keep = [*range(64), 65, 127, 128, count - 1]
    names = [f"gc_{side}_{i}" for side in ("left", "right") for i in range(count)]
    roots = [f"gc_{side}_{i}" for side in ("left", "right") for i in keep]

    def compile_object(name, source):
        obj = work / f"{name}.o"
        subprocess.run(["clang", "--target=wasm32", "-O1", "-fvisibility=hidden", "-ffunction-sections",
                        "-x", "c", "-c", "-", "-o", obj], input=source, text=True, check=True)
        return obj

    objects = []
    for side in ("left", "right"):
        base = count if side == "right" else 0
        source = "\n".join(f"int gc_{side}_{i}(void) {{ return {base + i}; }}" for i in range(count))
        objects.append(compile_object(side, source))
    declarations = "\n".join(f"int {name}(void);" for name in roots)
    calls = " + ".join(f"{name}()" for name in roots)
    objects.append(compile_object("root", f"{declarations}\nint root(void) {{ return {calls}; }}"))
    report_prefixes = tuple(f"removing unused section {obj}:" for obj in objects)
    retained = set(roots)
    removed = [f"removing unused section {obj}:(gc_{side}_{i})" for side, obj in zip(("left", "right"), objects)
               for i in range(count) if f"gc_{side}_{i}" not in retained]
    # LLD 22 omits the synthetic stack pointer from its removal report.
    reference_version = subprocess.check_output([reference, "--version"], text=True)
    llvm22 = bool(re.search(r"\bLLD 22\.", reference_version))
    comparisons = 0
    for collect, flags in ((True, ("--no-gc-sections", "--gc-sections")),
                           (False, ("--gc-sections", "--no-gc-sections"))):
        expected_names = (roots if collect else names) + ["root"]
        reference_output = None
        for driver, threads in ((reference, 1), (linker, 1), (linker, 4)):
            image = work / "worker-gc.wasm"
            image.unlink(missing_ok=True)
            command = [driver, f"--threads={threads}", "--no-entry", "--export=root", "--print-gc-sections",
                       *flags, *objects, "-o", image]
            result = subprocess.run(command, capture_output=True, text=True, check=True, timeout=30)
            report = result.stdout.splitlines()
            input_report = [line for line in report if line.startswith(report_prefixes)]
            if input_report != (removed if collect else []) or (not collect and result.stdout) or result.stderr:
                raise ValueError((driver, threads, flags, "unexpected GC report", result.stderr))
            functions = [(name, body) for name, body in named_function_bodies(image) if name.startswith("gc_") or name == "root"]
            if [name for name, _ in functions] != expected_names:
                raise ValueError((driver, threads, flags, "wrong function order or membership"))
            if llvm22:
                report = [line for line in report if line != "removing unused section <internal>:(__stack_pointer)"]
            if reference_output is None:
                reference_output = (functions, report)
            elif (functions, report) != reference_output:
                raise ValueError((driver, threads, flags, "function bodies or removal report differ from wasm-ld"))
            else:
                comparisons += 1
    return comparisons


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linker", type=Path, required=True)
    parser.add_argument("--reference", default="wasm-ld")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as directory:
        count = compare(args.linker.resolve(strict=True), args.reference, Path(directory))
        tables = compare_tables(args.linker.resolve(strict=True), args.reference, Path(directory))
        partial = compare_partial_bases(args.linker.resolve(strict=True), args.reference, Path(directory))
        names = compare_memory_interfaces(args.linker.resolve(strict=True), args.reference, Path(directory))
        checks = compare_link_checks(args.linker.resolve(strict=True), args.reference, Path(directory))
        gc = compare_gc(args.linker.resolve(strict=True), args.reference, Path(directory))
        worker_gc = compare_worker_gc(args.linker.resolve(strict=True), args.reference, Path(directory))
        entries = compare_entries(args.linker.resolve(strict=True), args.reference, Path(directory))
        workers = compare_workers(args.linker.resolve(strict=True), args.reference, Path(directory))
    print(f"Verified {worker_gc} large worker GC, {gc} garbage-collection, {entries} entry-point, {workers} worker-control, {count} output-kind, {tables} table and threading, {partial} partial-link and {names} memory-interface and {checks} link-validation comparisons.")
