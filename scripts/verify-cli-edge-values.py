#!/usr/bin/env python3
"""Run every valued option of each driver grammar with edge-case values.

The option lists come from the spelling inventories the CLI proof index
uses. Each option gets values that parsers tend to get wrong: empty, signs,
radix prefixes, the 32- and 64-bit limits and one past them, separators,
missing directories and option-looking words. Bald and the reference
linker link the same minimal object with the option added, each in its own
scratch directory, and the survey reports:

- crashes: a Bald panic, signal or internal-invariant error, always a bug;
- rejects: the reference links and Bald refuses;
- accepts: Bald links and the reference refuses;
- headers: both link, but option-controlled PE header fields differ.

Known deliberate differences live in scripts/expectations/cli-edge-values.txt
as tab-separated `grammar option value outcome` lines. A value of `*`
matches every value and `>N` matches integers above N. An exact case
that no longer differs is reported as stale. The exit status is non-zero for any crash,
unlisted difference or stale entry.

    scripts/verify-cli-edge-values.py --linker target/debug/bald [--grammar elf ...]

References: the pinned rust-lld flavors (see reference_lld.py), and GNU ld
2.44 from BALD_REFERENCE_GNU_LD and BALD_REFERENCE_MINGW_LD
(scripts/build-gnu-ld.sh builds both); a grammar whose reference is missing
is skipped with a note.
"""

import argparse
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

from reference_lld import reference_lld

ROOT = Path(__file__).resolve().parent.parent
DATA = ROOT / "crates/bald-driver-options/tests/data"
EXPECTATIONS = ROOT / "scripts/expectations/cli-edge-values.txt"

VALUES = (
    "", "0", "1", "-1", "+1", "010", "0x10", "0X10", "0x", "0b101", "1k", "4096", "65536",
    "2147483648", "4294967295", "4294967296", "0xffffffff", "0x100000000",
    "9223372036854775808", "18446744073709551615", "18446744073709551616", "0xffffffffffffffff",
    "1.2", "1.2.3", "1.2.3.4.5", "1,2", "1,", ",1", "a,b", "a:b", "a=b", ":", ",", "=",
    "x", "nodir/x", "-", "--", "@", "-o", "a" * 300, "é",
)

# Options whose value changes what the link reads or where it writes beyond
# the scratch directory, or that hand the link to another program.
SKIP = re.compile(
    r"(^|[-/])(plugin|plugin-opt|lto-adapter|cache|fork|linkrepro|repro|reproduce|"
    r"error-handling-script|wrapper|thinlto-distributor|thinlto-remote-compiler|"
    r"mllvm|lto-newpm-passes|load-pass-plugin|time-trace|dependency-file|"
    r"trace-symbol|vfsoverlay|diasdkdir|winsdkdir|vctoolsdir|sysroot|syslibroot)"
)

CRASH = re.compile(r"panicked at|internal-invariant|RUST_BACKTRACE|stack overflow")
# A reference that dies proves nothing about the value: lld runs out of
# memory on huge thread or partition counts, for one.
REFERENCE_CRASH = re.compile(r"LLVM ERROR|out of memory|memory exhausted|PLEASE submit a bug report|std::bad_alloc")
# Address space for the reference, so such a value fails fast instead of
# calling the OOM killer onto the survey.
REFERENCE_MEMORY = 3 << 30


def llvm_rows(grammar):
    """(option, form) for each valued spelling; form is joined or separate."""
    rows = []
    for line in (DATA / f"{grammar}-option-effects.txt").read_text().splitlines():
        if not line.strip() or line.startswith("#"):
            continue
        _, kind, *spellings = line.split()
        if kind in ("joined", "joined-or-separate"):
            # Prefer the long spelling: short joined forms such as -L read
            # any following text as their value.
            rows.append((max(spellings, key=len), "joined"))
        elif kind == "separate":
            rows.append((max(spellings, key=len), "separate"))
    return rows


def coff_rows():
    rows = []
    for line in (DATA / "coff-option-effects.txt").read_text().splitlines():
        if not line.strip() or line.startswith("#"):
            continue
        for spelling in line.split()[1:]:
            # A leading + marks a Bald extension, which lld-link lacks.
            if spelling.endswith((":", "=")) and not spelling.startswith("+"):
                rows.append((spelling, "joined"))
    return rows


def gnu_elf_rows():
    rows = []
    for line in (DATA / "gnu-elf-option-effects.txt").read_text().splitlines():
        if not line.strip() or line.startswith("#"):
            continue
        _, policy, *names = line.split()
        if policy.endswith(("required_argument", "optional_argument")):
            rows.extend((f"--{name}=", "joined") for name in names if len(name) > 1)
    return rows


def gnu_pe_rows():
    rows = []
    for line in (DATA / "gnu-pe-option-effects.txt").read_text().splitlines():
        if not line.strip() or line.startswith("#"):
            continue
        rows.extend((f"--{name}", "joined") for name in line.split()[1:] if name.endswith("="))
    return rows


def wasm_rows():
    separate = set(re.findall(r'"([\w-]+)"', (ROOT / "crates/bald-args-spelling/src/wasm.rs").read_text()))
    numeric = {"initial-memory", "max-memory", "global-base", "table-base", "initial-heap", "page-size",
               "lto-O", "lto-CGO", "lto-partitions", "error-limit", "thinlto-jobs", "build-id", "Map",
               "compress-relocations", "features", "extra-features", "export-memory", "import-memory"}
    rows = []
    for line in (ROOT / "crates/bald-wasm-args/tests/data/option-effects.txt").read_text().splitlines():
        if not line.strip() or line.startswith("#"):
            continue
        for spelling in line.split()[1:]:
            name = spelling.lstrip("-")
            if spelling.startswith("--") and (name in separate or name in numeric):
                rows.append((spelling + "=", "joined"))
    return rows


def write_tbd(path):
    path.write_text(
        "--- !tapi-tbd\ntbd-version: 4\ntargets: [ arm64-macos ]\n"
        "install-name: '/usr/lib/libSystem.B.dylib'\ncurrent-version: 1351\n"
        "exports:\n  - targets: [ arm64-macos ]\n    symbols: [ dyld_stub_binder ]\n...\n"
    )


def compile_inputs(work):
    """Minimal objects for each format, compiled once."""
    def cc(target, source, output, *flags):
        (work / "in.c").write_text(source)
        subprocess.run(["clang", f"--target={target}", "-c", "-O1", *flags, "in.c", "-o", output],
                       cwd=work, check=True)

    cc("x86_64-linux-gnu", "void _start(void) { for (;;) ; }\n", "elf.o", "-fno-asynchronous-unwind-tables")
    cc("x86_64-w64-windows-gnu", "int mainCRTStartup(void) { return 0; }\n", "mingw.o")
    cc("x86_64-pc-windows-msvc", "int main(void) { return 0; }\n", "coff.obj")
    cc("arm64-apple-macos11", "int main(void) { return 0; }\n", "macho.o")
    cc("wasm32", "int f(void) { return 0; }\n", "wasm.o")
    write_tbd(work / "libSystem.tbd")


GRAMMARS = {
    # name: (rows, Bald argv0, reference, base arguments before the option, output)
    "elf": (lambda: llvm_rows("elf"), "ld.lld", lambda _: reference_lld("ld.lld"), ["elf.o"], ["-o", "out"]),
    "gnu-elf": (gnu_elf_rows, "ld.bfd", lambda env: env.get("BALD_REFERENCE_GNU_LD"), ["elf.o"], ["-o", "out"]),
    "mingw": (lambda: llvm_rows("mingw"), "ld.lld", lambda _: reference_lld("ld.lld"),
              ["-m", "i386pep", "-e", "mainCRTStartup", "mingw.o"], ["-o", "out.exe"]),
    "gnu-pe": (gnu_pe_rows, "ld.bfd", lambda env: env.get("BALD_REFERENCE_MINGW_LD"),
               ["-m", "i386pep", "-e", "mainCRTStartup", "mingw.o"], ["-o", "out.exe"]),
    "coff": (coff_rows, "lld-link", lambda _: reference_lld("lld-link"),
             ["/nodefaultlib", "/entry:main", "/subsystem:console", "coff.obj"], ["/out:out.exe"]),
    "macho": (lambda: llvm_rows("macho"), "ld64.lld", lambda _: reference_lld("ld64.lld"),
              ["-arch", "arm64", "-platform_version", "macos", "11.0", "12.0", "macho.o", "libSystem.tbd"],
              ["-o", "out"]),
    "wasm": (wasm_rows, "wasm-ld", lambda _: reference_lld("wasm-ld"), ["--no-entry", "wasm.o"], ["-o", "out.wasm"]),
}

# PE optional-header fields that options set; addresses and sizes of
# content are left out, as the two linkers lay sections out differently.
PE_FIELDS = ("ImageBase", "SectionAlignment", "FileAlignment", "MajorOperatingSystemVersion",
             "MinorOperatingSystemVersion", "MajorImageVersion", "MinorImageVersion",
             "MajorSubsystemVersion", "MinorSubsystemVersion", "Subsystem", "SizeOfStackReserve",
             "SizeOfStackCommit", "SizeOfHeapReserve", "SizeOfHeapCommit")


def pe_header(path):
    if not path.is_file():
        return None
    run = subprocess.run(["llvm-readobj", "--file-headers", str(path)], capture_output=True, text=True)
    fields = {}
    for line in run.stdout.splitlines():
        name, _, value = line.strip().partition(":")
        if name in PE_FIELDS:
            fields[name] = value.strip()
    return tuple(sorted(fields.items())) or None


def limit_memory():
    import resource
    resource.setrlimit(resource.RLIMIT_AS, (REFERENCE_MEMORY, REFERENCE_MEMORY))


def link(program, arguments, inputs, scratch, limited=False):
    work = Path(tempfile.mkdtemp(dir=scratch))
    for item in inputs.iterdir():
        (work / item.name).symlink_to(item)
    env = dict(os.environ, BALD_INCREMENTAL="0", LC_ALL="C")
    env.pop("LINK", None)
    env.pop("_LINK_", None)
    try:
        run = subprocess.run([program, *arguments], cwd=work, env=env, capture_output=True,
                             timeout=60, stdin=subprocess.DEVNULL, preexec_fn=limit_memory if limited else None)
        stderr = run.stderr.decode(errors="replace")
        status = run.returncode
    except subprocess.TimeoutExpired:
        stderr, status = "timed out", -999
    header = pe_header(work / "out.exe") if status == 0 else None
    shutil.rmtree(work, ignore_errors=True)
    return status, stderr, header


def case(grammar, bald, reference, option, form, value, inputs, scratch):
    _, _, _, base, output = GRAMMARS[grammar]
    added = [option + value] if form == "joined" else [option, value]
    # Output first, so a value that swallows the next word cannot take it.
    arguments = [*base, *output, *added]
    mine = link(bald, arguments, inputs, scratch)
    theirs = link(reference, arguments, inputs, scratch, limited=True)
    crashed = mine[0] < 0 or mine[0] == 101 or bool(CRASH.search(mine[1]))
    if crashed:
        outcome = "crash"
    elif theirs[0] < 0 or REFERENCE_CRASH.search(theirs[1]):
        return None
    elif theirs[0] == 0 and mine[0] != 0:
        outcome = "rejects"
    elif mine[0] == 0 and theirs[0] != 0:
        outcome = "accepts"
    elif mine[0] == 0 and mine[2] != theirs[2]:
        outcome = "headers"
    else:
        return None
    if outcome == "headers":
        detail = f"{dict(mine[2] or ())} vs {dict(theirs[2] or ())}"
    else:
        lines = (theirs if outcome == "accepts" else mine)[1].strip().splitlines()
        detail = next((line for line in lines if "error" in line), lines[0] if lines else "")
    return grammar, option, value, outcome, detail[:240]


def above(value, limit):
    try:
        return int(value, 0) > limit
    except ValueError:
        return False


def expected():
    # Only exact entries go stale. A reference may exhaust resources
    # before it can accept a large count, depending on the machine.
    exact, optional = set(), set()
    if EXPECTATIONS.is_file():
        for line in EXPECTATIONS.read_text().splitlines():
            if not line or line.startswith("#"):
                continue
            grammar, option, value, outcome = line.split("\t")
            if value == "*" or value.startswith(">"):
                limit = None if value == "*" else int(value[1:])
                optional.update((grammar, option, v, outcome) for v in VALUES if limit is None or above(v, limit))
            else:
                exact.add((grammar, option, value, outcome))
    return exact, optional


def shown(value):
    return value if len(value) < 20 else value[:8] + f"...({len(value)})"


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("--linker", type=Path, required=True)
    parser.add_argument("--grammar", action="append", choices=sorted(GRAMMARS))
    parser.add_argument("--jobs", type=int, default=os.cpu_count())
    args = parser.parse_args()
    linker = args.linker.resolve(strict=True)
    exact, optional = expected()
    failures = []
    seen = set()
    with tempfile.TemporaryDirectory() as directory:
        scratch = Path(directory)
        inputs = scratch / "inputs"
        inputs.mkdir()
        compile_inputs(inputs)
        aliases = scratch / "bin"
        aliases.mkdir()
        for name in {flavor for _, flavor, _, _, _ in GRAMMARS.values()}:
            (aliases / name).symlink_to(linker)
        for grammar in args.grammar or sorted(GRAMMARS):
            rows, flavor, find_reference, _, _ = GRAMMARS[grammar]
            reference = find_reference(os.environ)
            if not reference:
                print(f"{grammar}: skipped, no reference linker", flush=True)
                continue
            options = sorted({row for row in rows() if not SKIP.search(row[0])})
            cases = [(option, form, value) for option, form in options for value in VALUES]
            def compare(operands):
                return case(grammar, aliases / flavor, reference, *operands, inputs, scratch)

            # In serial mode, leave the available threads to the linkers.
            if args.jobs == 1:
                results = list(map(compare, cases))
            else:
                with ThreadPoolExecutor(args.jobs) as pool:
                    results = list(pool.map(compare, cases))
            differences = [result for result in results if result]
            print(f"{grammar}: {len(options)} options, {len(cases)} cases, {len(differences)} differences",
                  flush=True)
            for grammar_, option, value, outcome, detail in differences:
                key = (grammar_, option, value, outcome)
                seen.add(key)
                if outcome == "crash" or (key not in exact and key not in optional):
                    failures.append(key)
                    print(f"  {outcome:8} {option} {shown(value)!r}: {detail}", flush=True)
            for key in sorted(exact):
                if key[0] == grammar and key not in seen:
                    failures.append(key)
                    print(f"  stale    {key[1]} {shown(key[2])!r} {key[3]}", flush=True)
    print(f"{len(failures)} unexpected outcomes")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
