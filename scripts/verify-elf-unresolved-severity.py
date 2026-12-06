"""Check unresolved diagnostic severity, link status and executable publication on x86-64 Linux."""

import argparse
from collections import deque
from itertools import product
from pathlib import Path
import shutil
import subprocess
import tempfile

from elf_facts import Elf
from static_elf_verification import assemble, build_linker, require, section, verify_policy_harnesses


WARN, ERROR = "--warn-unresolved-symbols", "--error-unresolved-symbols"
FATAL, NONFATAL = "--fatal-warnings", "--no-fatal-warnings"
KEEP, QUIET = "--noinhibit-exec", "-w"
OPTIONS = (WARN, ERROR, FATAL, NONFATAL, KEEP, QUIET)
INTERP = "/lib64/ld-linux-x86-64.so.2"


def policy(flags, lld):
    severity = next((flag for flag in reversed(flags) if flag in (WARN, ERROR)), ERROR)
    fatal = next((flag for flag in reversed(flags) if flag in (FATAL, NONFATAL)), NONFATAL)
    quiet = QUIET in flags
    keep = KEEP in flags or (quiet and not lld)
    return severity == WARN, fatal == FATAL, quiet, keep


def cases(lld):
    # Reach each prefix policy, then exercise all six next options.
    pending = deque([()])
    visited = {policy((), lld)}
    yield (), ()
    while pending:
        prefix = pending.popleft()
        for option in OPTIONS:
            flags = (*prefix, option)
            yield flags, flags
            after = policy(flags, lld)
            if after not in visited:
                visited.add(after)
                pending.append(flags)
    require(len(visited) == (16 if lld else 12), "incomplete severity prefix coverage")
    for option in OPTIONS:
        alias = "--no-warnings" if option == QUIET else option[1:]
        yield (option,), (alias,)
    if not lld:
        for alias in ("--noinhibit_exec", "-noinhibit_exec", "-no-warnings"):
            yield (QUIET if alias == "-no-warnings" else KEEP,), (alias,)


def expected(flags, lld, report):
    warn, fatal, quiet, keep = policy(flags, lld)
    if not report:
        return "silent", True
    if lld:
        if not (warn or keep):
            return "error", False
        if quiet:
            return "silent", True
        return ("error", False) if fatal else ("warning", True)
    return ("silent" if quiet else "warning" if warn else "error"), keep or (warn and not fatal)


def fixtures(work, gnu):
    sources = {
        "entry": ".text\n.globl _start\n_start: call get_value@PLT\nmov %eax,%edi\nmov $60,%eax\nsyscall",
        "object": ".data\nslot: .quad missing\n.text\n.globl get_value\nget_value: xor %eax,%eax\n"
                  "cmpq $0,slot(%rip)\nsete %al\nimul $42,%eax\nret",
        "consumer": ".data\nslot: .quad missing\n.text\n.globl get_value\n.type get_value,@function\n"
                    "get_value: mov slot(%rip),%rax\nmov (%rax),%eax\nret",
        "provider": ".data\n.globl missing\nmissing: .long 42",
    }
    for name, source in sources.items():
        (work / (name + ".o")).write_bytes(assemble(work, source + '\n.section .note.GNU-stack,"",@progbits\n'))
    for name in ("consumer", "provider"):
        soname = name + ".so"
        subprocess.run([gnu, "-shared", "-soname", soname, "-o", soname, name + ".o"], cwd=work, check=True)


def check(work, driver, flags, argv, lld, dso, report):
    output = work / "image"
    output.unlink(missing_ok=True)
    # For the ignore case suppress only the class containing this reference.
    control = () if report else ("--unresolved-symbols=ignore-in-" + ("shared-libs" if dso else "object-files"),)
    interpreter = ("--dynamic-linker=" + INTERP,) if dso else ()
    result = subprocess.run([*driver, *argv, *control, *interpreter, "entry.o",
                             "consumer.so" if dso else "object.o", "-o", output], cwd=work,
                            capture_output=True, text=True, env={"LC_ALL": "C"}, timeout=10)
    why = f"{driver[0]} {argv} dso={dso} report={report}: {result.stderr}"
    diagnostic, publish = expected(flags, lld, report)
    require(result.returncode == (0 if publish else 1) and output.is_file() == publish, why)
    # A GNU error can be unprefixed, and GNU fatal warnings keep their warning label.
    actual = ("silent" if "missing" not in result.stderr else
              "warning" if "warning:" in result.stderr else "error")
    require(actual == diagnostic, why)
    if diagnostic == "silent":
        require(not result.stderr.strip(), why)
    else:
        require("undefined" in result.stderr, why)
        if lld and diagnostic == "error":
            require("error:" in result.stderr or "error[" in result.stderr, why)
    if not publish:
        return
    elf = Elf(output.read_bytes())
    require(elf.type == 2 and elf.machine == 62 and elf.entry != 0, why)
    syms = elf.symbols(section(elf, ".symtab"))
    require(any(s["name"] == "get_value" and bool(s["shndx"]) != dso for s in syms), why)
    # The executable checks that the regular reference became zero. For a
    # DSO the loader must resolve its reference from the separate preload.
    env = {"LD_LIBRARY_PATH": str(work), "LD_PRELOAD": str(work / "provider.so")} if dso else {}
    run = subprocess.run([output], env=env, cwd=work, capture_output=True, timeout=5)
    require(run.returncode == 42, f"{why}: runtime result {run.returncode}, {run.stderr!r}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linker", type=Path, help="check complete links only using this bald-elf")
    linker = parser.parse_args().linker
    if linker is None:
        verify_policy_harnesses(("unresolved_severity_defaults", "unresolved_severity_transition"),
                                ("LLD forced output rejected after a fatal warning",
                                 "GNU forced output survives a fatal warning",
                                 "LLD rejects the GNU retention alias"),
                                package="bald-args-parse-a")
        linker = build_linker()
    linker = linker.resolve(strict=True)
    refs = {name: shutil.which(name) for name in ("ld.bfd", "ld.lld")}
    require(all(refs.values()), "GNU ld.bfd and LLVM ld.lld must be on PATH")
    checked = 0
    with tempfile.TemporaryDirectory(prefix="bald-unresolved-severity-") as tmp:
        work = Path(tmp)
        fixtures(work, refs["ld.bfd"])
        for name, reference in refs.items():
            bald = work / name
            bald.symlink_to(linker)
            lld = name == "ld.lld"
            if lld:
                # Forced output and warning suppression cannot recover an unknown option.
                for driver, alias in product(([reference], [bald, "--no-fork"]), ("--noinhibit_exec", "-noinhibit_exec")):
                    output = work / "alias-output"
                    output.unlink(missing_ok=True)
                    result = subprocess.run([*driver, KEEP, QUIET, alias, "entry.o", "object.o", "-o", output],
                                            cwd=work, capture_output=True, text=True, timeout=10)
                    require(result.returncode == 1 and alias in result.stderr and not output.exists(),
                            f"{driver} failed to reject {alias}: {result.stderr}")
                    checked += 1
            for flags, argv in cases(lld):
                for driver, dso, report in product(([reference], [bald, "--no-incremental", "--no-fork", "--threads=1"]),
                                                   (False, True), (False, True)):
                    check(work, driver, flags, argv, lld, dso, report)
                    checked += 1
    print(f"Verified {checked} unresolved-severity links.")


if __name__ == "__main__":
    main()
