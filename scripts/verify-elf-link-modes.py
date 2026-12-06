"""Check GNU and LLD output kinds, option conflicts and positional library selection."""

import argparse
from itertools import product
from pathlib import Path
import shutil
import subprocess
import tempfile

from elf_facts import Elf
from static_elf_verification import assemble, build_linker, require, section, verify_policy_harnesses


MODES = ("-r", "-shared", "-pie", "-no-pie")
SEARCH = ("-static", "-Bstatic", "-Bdynamic")
PUSH, POP, LIB = "--push-state", "--pop-state", "-lchoice"
INTERP = "/lib64/ld-linux-x86-64.so.2"


def expected(tokens, lld):
    # GNU changes one output type immediately. LLD checks independent requests after parsing.
    requested = set()
    archive = False
    stack = []
    snapshot = None
    for token in tokens:
        if token == LIB:
            snapshot = archive
        elif token == PUSH:
            stack.append(archive)
        elif token == POP:
            if not stack:
                return None
            archive = stack.pop()
        elif token in SEARCH:
            archive = token != "-Bdynamic"
        elif lld:
            if token == "-no-pie":
                requested.discard("-pie")
            else:
                requested.add(token)
        else:
            if (token == "-r" and requested & {"-shared", "-pie"}
                    or "-r" in requested and token in ("-shared", "-pie")):
                return None
            requested = set() if token == "-no-pie" else {token}
            if token == "-r":
                archive = True
    if len(requested) > 1:
        return None
    kind = next(iter(requested), "-no-pie")
    return kind, snapshot or kind == "-r"


def fixtures(work, gnu):
    note = '\n.section .note.GNU-stack,"",@progbits\n'
    entry = ".globl _start\n_start: call choice@PLT\nmov %eax,%edi\nmov $60,%eax\nsyscall"
    (work / "entry.o").write_bytes(assemble(work, entry + note))
    for name, result in (("archive", 23), ("dynamic", 37)):
        src = f".globl choice\n.type choice,@function\nchoice: mov ${result},%eax\nret"
        (work / (name + ".o")).write_bytes(assemble(work, src + note))
    subprocess.run(["ar", "rcs", "libchoice.a", "archive.o"], cwd=work, check=True)
    subprocess.run([gnu, "-shared", "-soname", "libchoice.so", "-o", "libchoice.so", "dynamic.o"], cwd=work, check=True)
    # GNU retains its nonpaged layout after a canceled -r. Cover the PHDR in
    # that case to isolate the output-mode decision from the default script.
    (work / "mode.ld").write_text("PHDRS { header PT_PHDR PHDRS; load PT_LOAD FILEHDR PHDRS; dynamic PT_DYNAMIC; } "
                                  "SECTIONS { . = SIZEOF_HEADERS; .text : { *(.text*) } :load "
                                  ".data : { *(.data*) } .dynamic : { *(.dynamic) } :load :dynamic }")


def check(work, driver, lld, tokens, argv=None, execute=False):
    result = expected(tokens, lld)
    image = work / "image"
    image.unlink(missing_ok=True)
    script = []
    if not lld and "-r" in tokens and result and (result[0] == "-pie" or result == ("-no-pie", False)):
        script = ["-T", "mode.ld"]
    args = [*driver, "-L.", "--dynamic-linker=" + INTERP, *script, "entry.o", *(tokens if argv is None else argv),
            "-o", image]
    out = subprocess.run(args, cwd=work, capture_output=True, text=True, timeout=10)
    if result is None:
        require(out.returncode > 0 and not image.exists() and
                any(word in out.stderr for word in ("-r ", "-shared", "-pie", "pop-state", "before popping")),
                f"{args}: missing option-conflict diagnostic: {out.stderr}")
        return
    require(out.returncode == 0, f"{args}: {out.stderr}")
    kind, archive = result
    elf = Elf(image.read_bytes())
    require(elf.type == {"-r": 1, "-no-pie": 2, "-shared": 3, "-pie": 3}[kind], f"{args}: e_type {elf.type}")
    needed = []
    pie = False
    for dyn in (s for s in elf.sections if s["type"] == 6):
        strings = elf.sections[dyn["link"]]
        for i in range(dyn["offset"], dyn["offset"] + dyn["size"], dyn["entsize"]):
            tag, value = elf.u("qQ", i)
            if tag == 1:
                needed.append(elf.cstr(strings["offset"] + value))
            if tag == 0x6ffffffb:
                pie = bool(value & 0x08000000)
    require(pie == (kind == "-pie"), f"{args}: DF_1_PIE={pie}")
    choices = [s for s in elf.symbols(section(elf, ".symtab")) if s["name"] == "choice"]
    require(len(choices) == 1 and bool(choices[0]["shndx"]) == archive, f"{args}: provider {choices}")
    require(needed == ([] if archive else ["libchoice.so"]), f"{args}: DT_NEEDED={needed}")
    if execute and kind == "-no-pie":
        status = subprocess.run([image], env={"LD_LIBRARY_PATH": str(work)}, timeout=5).returncode
        require(status == (23 if archive else 37), f"{args}: exit status {status}")


def aliases(lld):
    for canonical, names in (("-pie", ("pie", "pic-executable")), ("-shared", ("shared", "Bshareable")),
                             ("-r", ("relocatable",)), ("-no-pie", ("no-pie",)),
                             ("-Bstatic", ("Bstatic", "dn", "non_shared")), ("-static", ("static",)),
                             ("-Bdynamic", ("Bdynamic", "dy", "call_shared")),
                             (PUSH, ("push-state",)), (POP, ("pop-state",))):
        for name, dash in product(names, ("-", "--")):
            yield canonical, (dash + name,)
    if not lld:
        for spelling in ("-Ur", "--Ur", "-i"):
            yield "-r", (spelling,)
        yield "-shared", ("-G",)
        for mode in ("archive", "shared", "default"):
            for spelling in (("-a", mode), ("-a" + mode,)):
                yield "-Bstatic" if mode == "archive" else "-Bdynamic", spelling


def cases(lld):
    for length in range(4):
        for flags in product(MODES + SEARCH, repeat=length):
            yield (*flags, LIB), None
            if "-r" in flags:
                yield (LIB, *flags), None
    for mode, inner in product(MODES, SEARCH):
        # A pop restores search only; the output-kind selection persists.
        seq = (PUSH, "-Bstatic", PUSH, mode, inner, POP, POP)
        for pos in (2, 5, 6, 7):
            yield (*seq[:pos], LIB, *seq[pos:]), None
    for option, spelling in aliases(lld):
        prefix = (PUSH, "-Bstatic") if option == POP else ("-Bstatic",) if option == "-Bdynamic" else ()
        suffix = ("-Bstatic", POP, LIB) if option == PUSH else (LIB,)
        yield (*prefix, option, *suffix), (*prefix, *spelling, *suffix)
    operands = [("-l", "choice"), ("--library", "choice"), ("--library=choice",)]
    if lld:
        operands.extend([("-library", "choice"), ("-library=choice",)])
    for spelling in operands:
        yield ("-Bstatic", LIB), ("-Bstatic", *spelling)
    yield (POP, LIB), None


def leading_static(work, driver, lld):
    # With a leading static request GNU may disallow the selected DSO even
    # though a later -Bdynamic restores normal library search. Both files exist.
    checked = 0
    for flag, mode, interpreter in product(("-static", "-Bstatic"), ((), ("-shared",), ("-pie",), ("-r",)),
                                          ((), ("--no-dynamic-linker",), ("--dynamic-linker=" + INTERP,))):
        image = work / "leading"
        image.unlink(missing_ok=True)
        args = [*driver, flag, "-Bdynamic", *mode, *interpreter, "-L.", "entry.o", LIB, "-o", image]
        out = subprocess.run(args, cwd=work, capture_output=True, text=True, timeout=10)
        if not lld and mode in ((), ("-pie",)) and not interpreter:
            require(out.returncode > 0 and "libchoice.so" in out.stderr and not image.exists(),
                    f"{args}: expected rejected DSO: {out.stderr}")
        else:
            require(out.returncode == 0, f"{args}: {out.stderr}")
            elf = Elf(image.read_bytes())
            choice = next(s for s in elf.symbols(section(elf, ".symtab")) if s["name"] == "choice")
            require(bool(choice["shndx"]) == (mode == ("-r",)), f"{args}: wrong selected provider")
        checked += 1
    return checked


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linker", type=Path, help="run complete links only, with this bald-elf")
    supplied = parser.parse_args().linker
    if supplied is None:
        verify_policy_harnesses(
            ("link_mode_defaults", "link_mode_transition", "scoped_partial_library_search", "format_output_transitions"),
            ("LLD clears a pending PIE conflict", "GNU remembers a superseded shared output",
             "Mach-O dylib with PIE preserves absent ELF shared history"),
            package="bald-args-parse-a")
        linker = build_linker()
    else:
        linker = supplied.resolve(strict=True)
    refs = {name: shutil.which(name) for name in ("ld.bfd", "ld.lld")}
    require(all(refs.values()), "GNU ld.bfd and LLVM ld.lld must be on PATH")
    checked = 0
    with tempfile.TemporaryDirectory(prefix="bald-link-mode-") as tmp:
        work = Path(tmp)
        fixtures(work, refs["ld.bfd"])
        for name, reference in refs.items():
            bald = work / name
            bald.symlink_to(linker)
            for driver in ([reference], [bald, "--no-incremental", "--no-fork", "--threads=1"]):
                checked += leading_static(work, driver, name == "ld.lld")
                for tokens, argv in cases(name == "ld.lld"):
                    check(work, driver, name == "ld.lld", tokens, argv, execute=tokens == ("-r", "-no-pie", LIB))
                    checked += 1
                if driver[0] == bald and name == "ld.bfd":
                    # Bald's mold/gold extensions in GNU syntax, outside BFD's grammar.
                    for flag in ("-nopie", "--nopie", "-no-pic-executable", "--no-pic-executable"):
                        check(work, driver, False, ("-pie", "-no-pie", LIB), ("-pie", flag, LIB))
                        checked += 1
    print(f"Verified {checked} output-mode and library-selection links.")


if __name__ == "__main__":
    main()
