"""Verify mixed ELF option sequences from a positional -l operand to a published file."""

import argparse
from concurrent.futures import ThreadPoolExecutor
from itertools import product
from pathlib import Path
import shutil
import subprocess
import tempfile

from elf_facts import Elf
from static_elf_verification import assemble, build_linker, require, section, verify_policy_harnesses


INTERP = "/lib64/ld-linux-x86-64.so.2"
MODES = ((), ("-pie",), ("-shared",), ("-r",), ("-shared", "-no-pie"))
PREFERENCES = (None, True, False)
PAIR = {(True, True): "report-all", (False, True): "ignore-in-object-files",
        (True, False): "ignore-in-shared-libs", (False, False): "ignore-all"}


def fixtures(work, gnu):
    sources = {
        "entry": ".globl _start\n_start: call choice@PLT\nmov %eax,%edi\nmov $60,%eax\nsyscall",
        "defs": ".data\n.globl missing_dso,missing_archive\nmissing_dso: .quad 1\nmissing_archive: .quad 2",
    }
    for name, code in (("archive", 23), ("dso", 37)):
        sources[name] = (f".text\n.globl choice\n.type choice,@function\nchoice: mov ${code},%eax\nret\n"
                         f".data\n.quad missing_{name}")
    for name, asm in sources.items():
        (work / (name + ".o")).write_bytes(assemble(work, asm + '\n.section .note.GNU-stack,"",@progbits\n'))
    subprocess.run(["ar", "rcs", "libchoice.a", "archive.o"], cwd=work, check=True)
    for obj, lib in (("dso.o", "libchoice.so"), ("defs.o", "defs.so")):
        subprocess.run([gnu, "-shared", "-soname", lib, "-o", lib, obj], cwd=work, check=True)
    # A second executable calls choice from any shared image the checker writes.
    subprocess.run([gnu, "-shared", "-soname", "image", "-o", "bootstrap.so", "archive.o", "defs.o"], cwd=work, check=True)
    subprocess.run([gnu, "--dynamic-linker=" + INTERP, "-o", "run-shared", "entry.o", "bootstrap.so"],
                   cwd=work, check=True)


def policy_flags(objects, libraries, joined):
    if None not in (objects, libraries):
        value = PAIR[objects, libraries]
        return ("--unresolved-symbols=" + value,) if joined else ("--unresolved-symbols", value)
    if objects is not None:
        return ("-z", "defs" if objects else "undefs")
    if libraries is not None:
        return ("--no-allow-shlib-undefined" if libraries else "--allow-shlib-undefined",)
    return ()


def diagnosis(lld, report, warn, fatal, quiet, keep):
    if not report:
        return "silent", True
    if lld:
        if not (keep or warn):
            return "error", False
        if quiet:
            return "silent", True
        return ("error", False) if fatal else ("warning", True)
    return ("silent" if quiet else "warning" if warn else "error"), quiet or keep or (warn and not fatal)


def check_image(work, kind, archive, follow_partial, gnu):
    image = work / "image"
    elf = Elf(image.read_bytes())
    require(elf.machine == 62 and elf.type == {"exec": 2, "shared": 3, "pie": 3, "partial": 1}[kind],
            "wrong output kind")
    symbols = elf.symbols(section(elf, ".symtab"))
    choice = [s for s in symbols if s["name"] == "choice"]
    require(len(choice) == 1 and bool(choice[0]["shndx"]) == archive, "wrong definition of choice")
    needed = []
    pie = False
    for dyn in (s for s in elf.sections if s["type"] == 6):
        strings = elf.sections[dyn["link"]]
        for off in range(dyn["offset"], dyn["offset"] + dyn["size"], dyn["entsize"]):
            tag, value = elf.u("qQ", off)
            if tag == 1:
                needed.append(elf.cstr(strings["offset"] + value))
            if tag == 0x6ffffffb:
                pie = bool(value & 0x08000000)
    require(pie == (kind == "pie") and needed == ([] if archive else ["libchoice.so"]), "wrong dynamic flags or dependencies")
    env = {"LD_LIBRARY_PATH": str(work.parent), "LD_PRELOAD": str(work.parent / "defs.so")}
    if kind == "partial":
        index = next(i for i, s in enumerate(symbols) if s["name"] == "missing_archive" and not s["shndx"])
        rel = section(elf, ".rela.data")
        require(any(elf.u("QQq", off)[1] >> 32 == index
                    for off in range(rel["offset"], rel["offset"] + rel["size"], rel["entsize"])), "lost relocation")
        if not follow_partial:
            return
        subprocess.run([gnu, "-o", "completed", image, "../defs.o"], cwd=work, check=True, timeout=10)
        program = work / "completed"
    elif kind == "shared":
        # The launcher needs a DSO named image. Its own dependencies live in the parent.
        env["LD_LIBRARY_PATH"] = str(work) + ":" + str(work.parent)
        program = work.parent / "run-shared"
    else:
        program = image
    result = subprocess.run([program], env=env, cwd=work, capture_output=True, timeout=5)
    require(result.returncode == (23 if archive else 37), f"provider returned {result.returncode}: {result.stderr!r}")


def check_driver(root, name, driver, lld, gnu):
    work = root / name
    work.mkdir()
    image = work / "image"
    checked = 0
    for mode, captured, obj, dso, warn, fatal, quiet, keep in product(
            MODES, (False, True), PREFERENCES, PREFERENCES, *((False, True),) * 4):
        kind = {(): "exec", ("-pie",): "pie", ("-shared",): "shared", ("-r",): "partial",
                ("-shared", "-no-pie"): "shared" if lld else "exec"}[mode]
        archive = captured or kind == "partial"
        policy = obj if archive else dso
        report = kind != "partial" and ("-shared" not in mode if policy is None else policy)
        diagnostic, publish = diagnosis(lld, report, warn, fatal, quiet, keep)
        search = "-Bstatic" if captured else "-Bdynamic"
        other = "-Bdynamic" if captured else "-Bstatic"
        controls = policy_flags(obj, dso, checked % 2 == 0)
        severity = "--warn-unresolved-symbols" if warn else "--error-unresolved-symbols"
        promotion = "--fatal-warnings" if fatal else "--no-fatal-warnings"
        # Capture either inside or after the scope. Change search after capture
        # in both cases. Apply global controls on both sides of the operand.
        if checked % 3:
            tokens = (other, "--push-state", *controls, search, "-lchoice", *mode, "--pop-state", severity)
        else:
            tokens = (search, "--push-state", other, severity, "--pop-state", "-lchoice", other, *mode, *controls)
        interpreter = ("--dynamic-linker=" + INTERP,) if kind == "pie" or (kind == "exec" and not archive) else ()
        args = [*driver, "-L..", *interpreter, "../entry.o", *(("-w",) if quiet else ()),
                *(("--noinhibit-exec",) if keep else ()), *tokens, promotion, "-o", image]
        image.unlink(missing_ok=True)
        result = subprocess.run(args, cwd=work, capture_output=True, text=True, env={"LC_ALL": "C"}, timeout=10)
        try:
            require(result.returncode == (0 if publish else 1) and image.is_file() == publish, "wrong status or publication")
            if diagnostic == "silent":
                require(not result.stderr.strip(), "unexpected diagnostic")
            else:
                symbol = "missing_archive" if archive else "missing_dso"
                require(symbol in result.stderr and "undefined" in result.stderr, "wrong unresolved reference")
                require(("warning:" in result.stderr) == (diagnostic == "warning"), "wrong severity")
            if publish:
                check_image(work, kind, archive, (not quiet and not keep and not fatal and not warn), gnu)
        except Exception as exc:
            raise AssertionError(f"{name}, expected {kind}, {diagnostic}, publish={publish}: {args}\n{result.stderr}") from exc
        checked += 1
    # A recoverable symbol error and an invalid invocation have different publication rules.
    for flags, accepted_type in ((("-r", "-pie", "-no-pie"), 1 if lld else None),
                                 (("-shared", "-pie"), None if lld else 3),
                                 (("--pop-state",), None), (("-r", "-shared"), None)):
        for keep in ((), ("--noinhibit-exec",)):
            image.unlink(missing_ok=True)
            args = [*driver, "../entry.o", "-L..", "-Bstatic", "-lchoice", "../defs.o", *keep, *flags, "-o", image]
            result = subprocess.run(args, cwd=work, capture_output=True, text=True, timeout=10)
            if accepted_type is None:
                require(result.returncode == 1 and not image.exists()
                        and any(word in result.stderr for word in ("-pie", "-shared", "pop-state", "popping")),
                        f"{args}: {result.stderr}")
            else:
                require(result.returncode == 0 and Elf(image.read_bytes()).type == accepted_type,
                        f"{args}: {result.stderr}")
            checked += 1
    return checked


def check_script_search(root, driver, name):
    work = root / name
    work.mkdir()
    for path, code in (("ghost", 47), ("real", 19)):
        (work / path).mkdir()
        (work / path / "select.ld").write_text(f"chosen = {code};\n")
    (work / "entry.o").write_bytes(assemble(work, '.globl _start\n_start: mov $chosen,%edi\nmov $60,%eax\nsyscall\n'
                                             '.section .note.GNU-stack,"",@progbits\n'))
    # The same word can be an output filename, a map filename, or a search path.
    cases = [
        (("-o", "-Lghost", "-Lreal"), "-Lghost", 19),
        (("-Map", "-Lghost", "--library-path=real", "-o", "image"), "image", 19),
        (("-o", "-Lghost"), "-Lghost", None),
        (("-Lghost", "-Lreal", "-o", "image"), "image", 47),
        (("-L", "real", "-Lghost", "-o", "image"), "image", 19),
    ]
    for flags, filename, status in cases:
        image = work / filename
        image.unlink(missing_ok=True)
        args = [*driver, "-T", "select.ld", "entry.o", *flags]
        result = subprocess.run(args, cwd=work, capture_output=True, text=True, timeout=10)
        if status is None:
            require(result.returncode == 1 and not image.exists() and "select.ld" in result.stderr, str(args))
        else:
            require(result.returncode == 0 and subprocess.run([image], timeout=5).returncode == status,
                    f"{args}: wrong script selected: {result.stderr}")
    return len(cases)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linker", type=Path, help="run the complete links only with this bald-elf")
    linker = parser.parse_args().linker
    if linker is None:
        verify_policy_harnesses(("cli_contract_defaults", "cli_contract_transition", "cli_contract_outcome"),
                                ("partial output changes the provider", "GNU preserves the DSO default after shared output",
                                 "LLD fatal warning blocks forced archive output"), package="bald-args-parse-a")
        verify_policy_harnesses(("lld_search_path_operand_role",), (), package="bald-driver-options")
        linker = build_linker()
    linker = linker.resolve(strict=True)
    gnu, llvm = shutil.which("ld.bfd"), shutil.which("ld.lld")
    require(gnu and llvm, "GNU ld and LLVM LLD must be on PATH")
    with tempfile.TemporaryDirectory(prefix="bald-cli-contract-") as tmp:
        root = Path(tmp)
        fixtures(root, gnu)
        with ThreadPoolExecutor(max_workers=4) as pool:
            jobs = []
            for lld, ref in ((False, gnu), (True, llvm)):
                name = "ld.lld" if lld else "ld.bfd"
                bald = root / name
                bald.symlink_to(linker)
                for label, driver in (("reference", [ref]), ("bald", [bald, "--no-incremental", "--threads=1", "--no-fork"])):
                    jobs.append(pool.submit(check_driver, root, label + "-" + name, driver, lld, gnu))
                    if lld:
                        jobs.append(pool.submit(check_script_search, root, driver, label + "-scripts"))
            total = sum(job.result() for job in jobs)
    print(f"Verified {total} mixed CLI links across four drivers.")


if __name__ == "__main__":
    main()
