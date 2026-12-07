"""Shared pieces of the semantic PE fuzzers (fuzz-gc-semantic-pe.py,
fuzz-icf-semantic-pe.py): targets, the kernel32 stand-in, linking with the
pinned lld-link and bald as lld-link, reading the COFF symbol table
`/debug:symtab` writes, and running images under scripts/pe-emulate.py."""

import re
import subprocess
from dataclasses import dataclass
from pathlib import Path

from fuzz_probes import reference_lld
from script_support import load_script

emulator = load_script("pe-emulate.py", "pe_emulate")


@dataclass(frozen=True)
class Target:
    name: str
    triple: str
    machine: str

    def ret(self, value):
        """Return `value` from a leaf function."""
        if self.name == "x64":
            return f"movl ${value}, %eax\nretq\n"
        return f"mov w0, #{value}\nret\n"


TARGETS = {
    "x64": Target("x64", "x86_64-pc-windows-msvc", "x64"),
    "arm64": Target("arm64", "aarch64-pc-windows-msvc", "arm64"),
}
# Every program exits through this one import, which pe-emulate.py stubs.
ENTRY_PROLOGUE = "__declspec(dllimport) void __stdcall ExitProcess(unsigned);\n"


class Failure(Exception):
    """A step of the harness itself failed: not a finding about bald."""


def run(command, cwd, check=True):
    result = subprocess.run([str(part) for part in command], cwd=cwd, capture_output=True, text=True)
    if check and result.returncode:
        raise Failure(f"{Path(str(command[0])).name} failed: {result.stderr.strip()[:400]}")
    return result


def assemble(case, target, stem, source):
    (case / f"{stem}.s").write_text(source)
    run(["clang", f"--target={target.triple}", "-c", f"{stem}.s", "-o", f"{stem}.obj"], case)
    return f"{stem}.obj"


def compile_c(case, target, stem, source):
    (case / f"{stem}.c").write_text(source)
    run(["clang", f"--target={target.triple}", "-O1", "-fno-stack-protector", "-mno-stack-arg-probe",
         "-c", f"{stem}.c", "-o", f"{stem}.obj"], case)
    return f"{stem}.obj"


def kernel32(case, target):
    """An import library for the stand-in kernel32 the emulator binds."""
    (case / "kernel32.def").write_text("LIBRARY kernel32.dll\nEXPORTS\nExitProcess\n")
    run([reference_lld("lld-link"), f"/machine:{target.machine}", "/def:kernel32.def", "/dll", "/noentry",
         "/out:kernel32.dll"], case)
    return "kernel32.lib"


def archive(case, name, members):
    run([reference_lld("lld-link"), "/lib", f"/out:{name}", *members], case)
    return name


def link(case, linker, out, arguments, target):
    """Link with the pinned lld-link or with bald as lld-link; the image keeps
    a COFF symbol table so its symbols can be read back."""
    command = [reference_lld("lld-link")] if linker == "lld" else [linker, "-flavor", "link", "--no-fork"]
    return run([*command, f"/machine:{target.machine}", "/nodefaultlib", "/subsystem:console",
                "/entry:mainCRTStartup", "/debug:symtab", "/incremental:no", f"/out:{out}", *arguments],
               case, check=False)


# Symbols in sections: a weak external whose definition was discarded can
# stay in bald's table as an absolute 0 (type A), which lld-link leaves out.
SYMBOL = re.compile(r"^([0-9a-fA-F]+) [TtDdRrBb] (\S+)$")


def symbols(case, image, pattern):
    """{name: address} of the image's symbols in sections whose names match `pattern`."""
    listing = run(["llvm-nm", "--defined-only", image], case).stdout
    found = {}
    for line in listing.splitlines():
        match = SYMBOL.match(line.strip())
        if match and re.fullmatch(pattern, match.group(2)):
            found[match.group(2)] = int(match.group(1), 16)
    return found


def execute(case, image):
    """(exit code, fault) of the image under the emulator."""
    result = emulator.run(str(case / image), max_insns=2_000_000)
    fault = result.fault and " ".join(w for w in result.fault.split() if not w.startswith("0x"))
    return result.exit_code, fault
