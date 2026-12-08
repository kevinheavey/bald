"""Check nested positional ELF library selection against the emitted and executed images."""

import argparse
from itertools import chain, product
from pathlib import Path
import shutil
import subprocess
import tempfile

from elf_facts import Elf
from static_elf_verification import assemble, build_linker, require, section, verify_policy_harnesses


STATES = tuple(product((False, True), repeat=3))
STACK_NOTE = '\n.section .note.GNU-stack,"",@progbits\n'
INTERPRETER = "/lib64/ld-linux-x86-64.so.2"


def flags(state):
    static, needed, whole = state
    return ["-Bstatic" if static else "-Bdynamic", "--as-needed" if needed else "--no-as-needed",
            "--whole-archive" if whole else "--no-whole-archive"]


def operands(index):
    return [f"-lchoice{index}", f"-lspare{index}", f"bare{index}.a"]


def fixtures(work, gnu):
    def obj(filename, source):
        (work / filename).write_bytes(assemble(work, source + STACK_NOTE))

    obj("anchor.o", ".text\n.globl anchor\n.type anchor,@function\nanchor: ret")
    subprocess.run([gnu, "-shared", "-soname", "libanchor.so", "-o", "libanchor.so", "anchor.o"], cwd=work, check=True)
    calls = [f"call choice{i}@PLT\nadd %eax,%r12d" for i in range(5)]
    obj("entry.o", ".text\n.globl _start\n_start: call anchor@PLT\nxor %r12d,%r12d\n" + "\n".join(calls)
        + "\nmov %r12d,%edi\nmov $60,%eax\nsyscall")
    for i in range(5):
        for stem in ("choice", "spare", "bare"):
            name = f"{stem}{i}"
            code = f".text\n.globl {name}\n.type {name},@function\n{name}: mov "
            member = name + ".o"
            obj(member, code + f"${1 << i},%eax\nret")
            archive = ("" if stem == "bare" else "lib") + name + ".a"
            subprocess.run(["ar", "rcs", archive, member], cwd=work, check=True)
            if stem != "bare":
                obj("dynamic.o", code + "$0,%eax\nret")
                soname = "lib" + name + ".so"
                subprocess.run([gnu, "-shared", "-soname", soname, "-o", soname, "dynamic.o"], cwd=work, check=True)


def needed_libraries(elf):
    needed = []
    for dyn in (s for s in elf.sections if s["type"] == 6):
        strings = elf.sections[dyn["link"]]
        for i in range(dyn["offset"], dyn["offset"] + dyn["size"], dyn["entsize"]):
            tag, value = elf.u("qQ", i)
            if tag == 1:
                needed.append(elf.cstr(strings["offset"] + value))
    return needed


def check_image(work, path, snapshots):
    elf = Elf(path.read_bytes())
    require((elf.machine, elf.type) == (62, 2), "expected an x86-64 executable")
    table = elf.symbols(section(elf, ".symtab"))
    defined = {s["name"] for s in table if s["bind"] == 1 and s["shndx"] != 0}
    needed = needed_libraries(elf)
    expected_needed = ["libanchor.so"]
    exit_status = 0
    for i, (static, as_needed, whole) in enumerate(snapshots):
        for stem, present in (("choice", static), ("spare", static and whole), ("bare", whole)):
            symbol = f"{stem}{i}"
            require((symbol in defined) == present, f"{symbol}: expected archive definition={present}")
        if static:
            exit_status += 1 << i
        else:
            expected_needed.append(f"libchoice{i}.so")
            if not as_needed:
                expected_needed.append(f"libspare{i}.so")
    require(needed == expected_needed, f"DT_NEEDED: got {needed}, expected {expected_needed}")
    status = subprocess.run([path], env={"LD_LIBRARY_PATH": str(work)}, timeout=5).returncode
    require(status == exit_status, f"Linux returned {status}, expected {exit_status}")


def cases():
    for a, b, c in product(STATES, repeat=3):
        args = [*flags(a), *operands(0), "--push-state", *flags(b), *operands(1),
                "--push-state", *flags(c), *operands(2), "--pop-state", *operands(3),
                "--pop-state", *operands(4)]
        yield args, (a, b, c, b, a)
    # Change just one switch: the other two must retain their previous values.
    for before, axis, value in product(STATES, range(3), (False, True)):
        after = tuple(value if i == axis else flag for i, flag in enumerate(before))
        args = [*flags(before), *operands(0), "--push-state", flags(after)[axis], *operands(1), *operands(2),
                "--pop-state", *operands(3), *operands(4)]
        yield args, (before, after, after, before, before)
    # Defaults and unclosed frames are both observable at end of parsing.
    all_inputs = [token for i in range(5) for token in operands(i)]
    yield all_inputs, (STATES[0],) * 5
    yield ["--push-state", *flags(STATES[-1]), "--push-state", *all_inputs], (STATES[-1],) * 5
    for brackets in (["--pop-state"], ["--push-state", "--push-state", "--pop-state", "--pop-state", "--pop-state"]):
        yield brackets + all_inputs, None


def copy_dependency_cases(work, gnu, drivers):
    # The program needs leaf directly, but only names its parent on the command line.
    for name, body in (("leaf", ".globl leaf\n.type leaf,@function\nleaf: mov $37,%eax\nret"),
                       ("parent", ".globl parent\n.type parent,@function\nparent: jmp leaf@PLT"),
                       ("consumer", ".globl _start\n_start: call parent@PLT\ncall leaf@PLT\n"
                                    "mov %eax,%edi\nmov $60,%eax\nsyscall")):
        (work / (name + ".o")).write_bytes(assemble(work, ".text\n" + body + STACK_NOTE))
        if name != "consumer":
            soname = "lib" + name + ".so"
            deps = ["-L.", "-lleaf"] if name == "parent" else []
            subprocess.run([gnu, "-shared", "-soname", soname, "-o", soname, name + ".o", *deps], cwd=work, check=True)
    count = 0
    for a, b, c in product((False, True), repeat=3):
        option = {True: "--copy-dt-needed-entries", False: "--no-copy-dt-needed-entries"}
        for position, copy in enumerate((a, b, c, b, a)):
            args = []
            for i, opts in enumerate(([option[a]], ["--push-state", option[b]], ["--push-state", option[c]],
                                      ["--pop-state"], ["--pop-state"])):
                args.extend(opts)
                if i == position:
                    args.append("-lparent")
            image = work / "image"
            for driver in drivers:
                image.unlink(missing_ok=True)
                run = subprocess.run([*driver, "--dynamic-linker", INTERPRETER, "-L.", "-rpath-link=.",
                                      "-o", image, "consumer.o", *args], cwd=work, capture_output=True, text=True,
                                     env={"LC_ALL": "C"}, timeout=10)
                context = f"{driver[0]} {' '.join(args)}"
                if copy:
                    require(run.returncode == 0, f"{context}: {run.stderr}")
                    needed = needed_libraries(Elf(image.read_bytes()))
                    require(needed == ["libparent.so", "libleaf.so"], f"{context}: got {needed}")
                    status = subprocess.run([image], env={"LD_LIBRARY_PATH": str(work)}, timeout=5).returncode
                    require(status == 37, f"{context}: Linux returned {status}")
                else:
                    require(run.returncode > 0 and "leaf" in run.stderr and not image.exists(),
                            f"{context}: expected a rejection naming leaf, got {run.returncode}, {run.stderr!r}")
                count += 1
    return count


def operand_collisions(work, drivers):
    count = 0
    for driver in drivers:
        image = work / "collision.so"
        subprocess.run([*driver, "-shared", "-heap", "anchor.o", "-o", image], cwd=work, check=True)
        dynamic = subprocess.check_output(["readelf", "-d", image], text=True)
        require("(SONAME)" in dynamic and "[eap]" in dynamic, "-heap must provide the ELF soname eap")
        subprocess.run([*driver, "-r", "-output-def", "anchor.o", "-o", image], cwd=work, check=True)
        elf = Elf(image.read_bytes())
        require(any(s["name"] == "anchor" and s["shndx"] != 0 for s in elf.symbols(section(elf, ".symtab"))),
                "-output-def must leave anchor.o as an input")
        image.unlink()
        bad = subprocess.run([*driver, "-major-os-version", "anchor.o", "-o", image],
                             cwd=work, text=True, capture_output=True)
        require(bad.returncode > 0 and "ajor-os-version" in bad.stderr and not image.exists(), bad.stderr)
        count += 3
    # Bald's --why-extract takes a path. All phases must leave its -m
    # operand alone, including the GNU emulation prescan.
    subprocess.run([*drivers[0], "--why-extract", "-m", "-r", "anchor.o", "-o", work / "report.o"],
                   cwd=work, check=True)
    return count + 1


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linker", type=Path, help="use an existing bald-elf and skip Kani and the build")
    supplied = parser.parse_args().linker
    references = {name: shutil.which(name) for name in ("ld.bfd", "ld.lld")}
    require(all(references.values()), "ld.bfd and ld.lld must be on PATH")
    if supplied is None:
        verify_policy_harnesses(("input_scope_nested", "input_scope_empty", "input_scope_stack_step"),
                                ("deep growing push", "deep pop and spare capacity"))
        linker = build_linker()
    else:
        linker = supplied.resolve(strict=True)
    checked = 0
    with tempfile.TemporaryDirectory(prefix="bald-input-scopes-") as tmp:
        work = Path(tmp)
        fixtures(work, references["ld.bfd"])
        drivers = {}
        for name, reference in references.items():
            link = work / name
            link.symlink_to(linker)
            drivers[name] = ([link, "--no-incremental", "--no-fork", "--threads=1"], [reference])
        checked += operand_collisions(work, drivers["ld.bfd"])
        checked += copy_dependency_cases(work, references["ld.bfd"], drivers["ld.bfd"])
        for args, snapshots in cases():
            for driver in chain.from_iterable(drivers.values()):
                image = work / "image"
                image.unlink(missing_ok=True)
                # The ordinary entry object precedes all search-mode options, keeping output type fixed.
                command = [*driver, "--dynamic-linker", INTERPRETER, "-L.", "-o", image, "entry.o", "-lanchor", *args]
                run = subprocess.run(command, cwd=work, capture_output=True, text=True, env={"LC_ALL": "C"}, timeout=10)
                try:
                    if snapshots is None:
                        underflow = "--pop-state" in run.stderr or "no state pushed before popping" in run.stderr
                        require(run.returncode > 0 and underflow and not image.exists(), run.stderr)
                    else:
                        require(run.returncode == 0, run.stderr)
                        check_image(work, image, snapshots)
                except Exception as exc:
                    raise RuntimeError(f"{driver[0]} {' '.join(args)}: {exc}") from exc
                checked += 1
    print(f"Verified {checked} positional library links.")


if __name__ == "__main__":
    main()
