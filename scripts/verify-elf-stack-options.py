"""Check ELF stack option precedence against headers and diagnostics from real links."""
import argparse
from itertools import product
from pathlib import Path
import shutil
import subprocess
import tempfile

from elf_facts import Elf
from reference_lld import reference_lld_dir
from static_elf_verification import assemble, require


STACK = 0x6474E551
SWITCHES = ("execstack", "noexecstack", "nognustack", "execstack-if-needed", "stack-size=0", "stack-size=4096")
NOTES = ("plain", "exec", "missing")


def link(driver, work, switches, inputs, options=(), *, joined=False):
    output = work / "image"
    output.unlink(missing_ok=True)
    argv = [f"-z{switch}" for switch in switches] if joined else [arg for switch in switches for arg in ("-z", switch)]
    run = subprocess.run([driver, *options, *argv, "-o", output, *inputs], cwd=work, capture_output=True, text=True, timeout=15)
    require(run.returncode >= 0, f"linker crashed: {run.returncode}")
    require(output.exists() == (run.returncode == 0), f"status {run.returncode}, output exists={output.exists()}")
    headers = []
    if output.exists():
        elf = Elf(output.read_bytes())
        require((elf.machine, elf.type) == (62, 2), "expected an x86-64 executable")
        headers = [(seg["flags"], seg["memsz"]) for seg in elf.segments if seg["type"] == STACK]
    return run.returncode == 0, headers, run.stderr


def check(driver, work, mode, missing_implies_exec, switches, inputs, joined):
    lld = mode == "lld"
    controls = {"execstack", "noexecstack", "nognustack"} if lld else {"execstack", "noexecstack"}
    last = next((word for word in reversed(switches) if word in controls), None)
    size = next((int(word.split("=")[1]) for word in reversed(switches) if word.startswith("stack-size=")), 0)
    conditional = mode == "bald-gnu" and "execstack-if-needed" in switches
    notes = [name.split("-")[0] for name in inputs]
    has_exec = "exec" in notes
    has_note = any(note != "missing" for note in notes)
    missing = missing_implies_exec and "missing" in notes and not conditional
    explicit = last == "execstack" or (last == "noexecstack" and not conditional)
    present = last != "nognustack" if lld else explicit or has_note or size > 0
    executable = last == "execstack" if lld or explicit else has_exec or missing
    success = not lld or not has_exec or last == "execstack"
    expected_headers = [(7 if executable else 6, size)] if success and present else []
    options = () if lld else ("--warn-execstack-objects",)
    ok, headers, stderr = link(driver, work, switches, inputs, options, joined=joined)
    require((ok, headers) == (success, expected_headers),
            f"expected {(success, expected_headers)}, got {(ok, headers)}: {stderr}")

    # Match the originating input and CLI keyword, allowing driver-specific diagnostic prefixes.
    reasons = set()
    if lld and has_exec and not success:
        reasons.update(f"{name}: requires an executable stack, but -z execstack is not specified"
                       for note, name in zip(notes, inputs) if note == "exec")
    if not lld and present and executable and not explicit and not conditional:
        if has_exec:
            culprits = [name for note, name in zip(notes, inputs) if note == "exec"]
            who = ", ".join(culprits) if mode == "bald-gnu" else culprits[0]
            reasons.add(f"{who}: requires executable stack")
        else:
            name = next(name for name in reversed(inputs) if name.startswith("missing-"))
            reasons.add(f"{name}: missing .note.GNU-stack section implies executable stack")
    if not lld and "nognustack" in switches:
        reasons.add("-z nognustack ignored")
    if "execstack-if-needed" in switches and mode != "bald-gnu":
        reasons.add("unknown -z value: execstack-if-needed" if lld else "-z execstack-if-needed ignored")
    lines = [line for line in stderr.splitlines() if "deprecated" not in line]
    require(all(any(reason in line for reason in reasons) for line in lines)
            and all(any(reason in line for line in lines) for reason in reasons),
            f"expected diagnostics {sorted(reasons)}, got {stderr!r}")


def check_error_limits(driver, work):
    files = ("exec-entry.o", "plain-aux.o", "exec-aux.o")
    count = 0
    for keep, fatal, quiet, limit, reverse in product((False, True), (False, True), (False, True), (0, 1, 2), (False, True)):
        inputs = files[::-1] if reverse else files
        options = ["--threads=1", f"--error-limit={limit}"]
        options.extend(flag for on, flag in ((keep, "--noinhibit-exec"), (fatal, "--fatal-warnings"),
                                             (quiet, "--no-warnings")) if on)
        ok, headers, stderr = link(driver, work, (), inputs, options)
        expected = [name for name in inputs if name.startswith("exec-")]
        if keep and quiet:
            expected = []
        limited = bool(expected) and limit == 1 and (not keep or fatal)
        if limited:
            expected = expected[:1]
        diagnostics = [line for line in stderr.splitlines() if "requires an executable stack" in line]
        success = keep and (quiet or not fatal)
        require(ok == success and headers == ([(6, 0)] if success else []), f"{driver} {options}: {stderr}")
        require(len(diagnostics) == len(expected) and all(f"{name}:" in line for name, line in zip(expected, diagnostics))
                and ("too many errors emitted" in stderr) == limited, f"{driver} {options} {inputs}: {stderr}")
        count += 1
    return count


def check_partial_links(driver, work, mode, missing_implies_exec, selections, consumers):
    # A partial output conveys stack permissions by its section, and cannot carry a stack size.
    # Both reference consumers see only the partial output, without the original flags.
    histories = ((), ("execstack",), ("noexecstack",), ("stack-size=4096",), ("nognustack",),
                 ("execstack-if-needed",), ("execstack", "noexecstack"), ("noexecstack", "execstack"))
    partial = work / "partial.o"
    count = 0
    for switches, inputs in product(histories, selections):
        partial.unlink(missing_ok=True)
        words = [word for switch in switches for word in ("-z", switch)]
        run = subprocess.run([driver, "-r", *words, "-o", partial, *inputs], cwd=work,
                             capture_output=True, text=True, timeout=15)
        case = f"{driver} -r {switches} {inputs}"
        require(run.returncode == 0 and partial.is_file(), f"{case}: {run.stderr}")
        elf = Elf(partial.read_bytes())
        require((elf.machine, elf.type) == (62, 1) and not elf.segments, f"{case}: expected x86-64 ET_REL")
        notes = [(s["type"], s["flags"], s["size"]) for s in elf.sections if s["name"] == ".note.GNU-stack"]
        inputs_notes = [name.split("-")[0] for name in inputs]
        permission = next((s for s in reversed(switches) if s in ("execstack", "noexecstack")), None)
        if mode == "lld":
            present, executable = True, False
        else:
            first_missing = inputs_notes[0] == "missing"
            present = any(note != "missing" for note in inputs_notes) or (first_missing and permission is not None)
            implicit = (missing_implies_exec and "missing" in inputs_notes
                        and not (mode == "bald-gnu" and "execstack-if-needed" in switches))
            implied = implicit if permission is None else first_missing and permission == "execstack"
            executable = "exec" in inputs_notes or implied
        expected = [(1, 4 if executable else 0, 0)] if present else []
        require(notes == expected, f"{case}: expected stack notes {expected}, got {notes}")
        count += 1
        for consumer, lld in consumers:
            ok, headers, stderr = link(consumer, work, (), [partial.name])
            accepted = not (lld and present and executable)
            headers_expected = [(7 if present and executable else 6, 0)] if accepted and (lld or present) else []
            require((ok, headers) == (accepted, headers_expected), f"{case} -> {consumer}: {headers} {stderr}")
            if not accepted:
                require(f"{partial.name}: requires an executable stack" in stderr, f"{case} -> {consumer}: {stderr}")
            count += 1
    return count


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linker", type=Path, required=True)
    parser.add_argument("--gnu-ld", default="ld.bfd")
    args = parser.parse_args()
    linker = args.linker.resolve(strict=True)
    gnu = shutil.which(args.gnu_ld)
    require(gnu is not None, f"missing GNU linker {args.gnu_ld}")
    gnu = Path(gnu).absolute()
    histories = [(), *((s,) for s in SWITCHES), *product(SWITCHES, repeat=2),
                 ("execstack", "nognustack", "noexecstack"), ("nognustack", "noexecstack", "execstack"),
                 ("stack-size=4096", "noexecstack", "stack-size=0"), ("noexecstack", "execstack-if-needed", "execstack")]
    with tempfile.TemporaryDirectory() as temp:
        work = Path(temp)
        for note, directive in (("plain", '.section .note.GNU-stack,"",@progbits'),
                                ("exec", '.section .note.GNU-stack,"x",@progbits'), ("missing", "")):
            for role, text in (("entry", ".globl _start\n_start: ret"), ("aux", "nop")):
                (work / f"{note}-{role}.o").write_bytes(assemble(work, f".text\n{text}\n{directive}\n"))
        selections = [(f"{note}-entry.o",) for note in NOTES]
        selections.extend((f"{a}-entry.o", f"{b}-aux.o") for a, b in product(NOTES, repeat=2))
        for program in ("ld.bfd", "ld.lld", "bald"):
            (work / program).symlink_to(linker)

        # BFD's --enable-default-execstack build setting varies by distribution.
        ok, headers, _ = link(gnu, work, (), ("plain-entry.o", "missing-aux.o"))
        require(ok and headers in ([(6, 0)], [(7, 0)]), "unexpected GNU reference stack policy")
        reference_missing = headers == [(7, 0)]
        drivers = ((gnu, "gnu", reference_missing), (reference_lld_dir() / "ld.lld", "lld", False),
                   (work / "ld.bfd", "bald-gnu", True), (work / "ld.lld", "lld", False), (work / "bald", "lld", False))
        consumers = ((gnu, False), (reference_lld_dir() / "ld.lld", True))
        for driver, mode, missing in drivers:
            count = 0
            for switches, inputs in product(histories, selections):
                for joined in ((False, True) if switches else (False,)):
                    try:
                        check(driver, work, mode, missing, switches, inputs, joined)
                    except ValueError as error:
                        raise AssertionError(f"{driver} {switches} {inputs} joined={joined}: {error}") from error
                    count += 1
            if mode == "lld":
                count += check_error_limits(driver, work)
            partials = check_partial_links(driver, work, mode, missing, selections, consumers)
            print(f"{driver} passed {count} executable links and {partials} partial/consumer links "
                  f"(missing note implies exec: {missing})", flush=True)


if __name__ == "__main__":
    main()
