"""Shared pieces of the semantic PE fuzzers (fuzz-*-pe.py): targets, the
kernel32 stand-in, linking with the pinned lld-link and bald as lld-link (or,
for MinGW, with GNU ld 2.44 and bald as ld), reading the COFF symbol table
`/debug:symtab` writes, and running images under scripts/pe-emulate.py."""

import os
import re
import subprocess
from dataclasses import dataclass
from pathlib import Path

from fuzz_probes import driver_dir, reference_lld
from script_support import load_script


@dataclass(frozen=True)
class Target:
    name: str
    triple: str
    machine: str
    mingw_triple: str = ""

    def ret(self, value):
        """Return `value` from a leaf function."""
        if self.name == "x64":
            return f"movl ${value}, %eax\nretq\n"
        return f"mov w0, #{value}\nret\n"


TARGETS = {
    "x64": Target("x64", "x86_64-pc-windows-msvc", "x64", "x86_64-w64-mingw32"),
    "arm64": Target("arm64", "aarch64-pc-windows-msvc", "arm64"),
}
# Every program exits through this one import, which pe-emulate.py stubs.
ENTRY_PROLOGUE = "__declspec(dllimport) void __stdcall ExitProcess(unsigned);\n"
# A program that reports what it saw writes it to standard output.
WRITE_PROLOGUE = ENTRY_PROLOGUE + """__declspec(dllimport) void *__stdcall GetStdHandle(unsigned);
__declspec(dllimport) int __stdcall WriteFile(void *, const void *, unsigned, unsigned *, void *);
static void put(const char *text, unsigned length) {
  unsigned written;
  WriteFile(GetStdHandle(-11), text, length, &written, 0);
}
static void put_number(int value) {
  char digits[12];
  unsigned at = sizeof digits;
  unsigned magnitude = value < 0 ? -value : value;
  do { digits[--at] = '0' + magnitude % 10; magnitude /= 10; } while (magnitude);
  if (value < 0) digits[--at] = '-';
  put(digits + at, sizeof digits - at);
  put(" ", 1);
}
"""
KERNEL32 = ("ExitProcess", "GetStdHandle", "WriteFile")


def mingw_ld():
    """GNU ld 2.44 for x86_64-w64-mingw32 (scripts/build-gnu-ld.sh), if built."""
    path = Path(os.environ.get("BALD_REFERENCE_MINGW_LD",
                               "/opt/bald-test/binutils-2.44-x86_64-w64-mingw32/bin/x86_64-w64-mingw32-ld"))
    return path if path.is_file() else None


emulator = None


class Failure(Exception):
    """A step of the harness itself failed: not a finding about bald."""


def run(command, cwd, check=True):
    result = subprocess.run([str(part) for part in command], cwd=cwd, capture_output=True, text=True)
    if check and result.returncode:
        raise Failure(f"{Path(str(command[0])).name} failed: {result.stderr.strip()[:400]}")
    return result


def assemble(case, target, stem, source, mingw=False):
    (case / f"{stem}.s").write_text(source)
    triple = target.mingw_triple if mingw else target.triple
    run(["clang", f"--target={triple}", "-c", f"{stem}.s", "-o", f"{stem}.obj"], case)
    return f"{stem}.obj"


def compile_c(case, target, stem, source, mingw=False):
    (case / f"{stem}.c").write_text(source)
    triple = target.mingw_triple if mingw else target.triple
    run(["clang", f"--target={triple}", "-O1", "-fno-stack-protector", "-mno-stack-arg-probe",
         "-fno-asynchronous-unwind-tables", "-c", f"{stem}.c", "-o", f"{stem}.obj"], case)
    return f"{stem}.obj"


def kernel32(case, target, exports=("ExitProcess",)):
    """An import library for the stand-in kernel32 the emulator binds."""
    (case / "kernel32.def").write_text("LIBRARY kernel32.dll\nEXPORTS\n" + "".join(f"{name}\n" for name in exports))
    run([reference_lld("lld-link"), f"/machine:{target.machine}", "/def:kernel32.def", "/dll", "/noentry",
         "/out:kernel32.dll"], case)
    return "kernel32.lib"


def archive(case, name, members, gnu=False):
    """An MSVC-format library (lld-link /lib) or, for MinGW links, a GNU one."""
    if gnu:
        run(["llvm-ar", "rcs", "--format=gnu", name, *members], case)
    else:
        run([reference_lld("lld-link"), "/lib", f"/out:{name}", *members], case)
    return name


def link_gnu(case, linker, out, arguments):
    """Link x64 MinGW with GNU ld 2.44 or with bald as ld; GNU ld keeps a COFF
    symbol table by default."""
    # `-flavor gnu` is ld.lld's personality, whose MinGW mode is lld-link's
    # (it walks an MSVC-format archive's index by name): name bald as GNU ld.
    if linker == "gnu":
        command = [mingw_ld()]
    else:
        driver_dir(case, linker, ["x86_64-w64-mingw32-ld"])
        command = [str(Path(case) / "x86_64-w64-mingw32-ld"), "--no-fork"]
    return run([*command, "-m", "i386pep", "-e", "mainCRTStartup", "--subsystem", "console", "-o", out, *arguments],
               case, check=False)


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


def execute(case, image, output=False, native=False):
    """(exit code, fault) of the image under the emulator, or run by Windows
    itself when `native`, and what it wrote when `output`."""
    if native:
        try:
            ran = subprocess.run([str(case / image)], cwd=case, capture_output=True, timeout=30)
        except subprocess.TimeoutExpired:
            return (None, "timed out", "") if output else (None, "timed out")
        code = ran.returncode & 0xFFFFFFFF
        # An NTSTATUS error code (an access violation is 0xC0000005) is a fault.
        fault = f"status {code:#x}" if code >= 0xC0000000 else None
        return (code, fault, ran.stdout.decode("latin-1")) if output else (code, fault)
    # Loaded on first use: only the fuzzers that run images need unicorn.
    global emulator
    if emulator is None:
        emulator = load_script("pe-emulate.py", "pe_emulate")
    result = emulator.run(str(case / image), max_insns=2_000_000)
    fault = result.fault and " ".join(w for w in result.fault.split() if not w.startswith("0x"))
    return (result.exit_code, fault, result.stdout) if output else (result.exit_code, fault)
