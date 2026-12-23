"""Libraries that stand in for Microsoft's, which may not be passed on.

The import libraries offer what Wine's DLLs export. The static part of the C
runtime is pe_link_real, whose files say what it lacks. Drivers and object files
ask for the libraries by Microsoft's names, and find them in a directory.
"""

from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import re
import subprocess

SOURCES = Path(__file__).resolve().parent / "pe_link_real"
WINE = Path("/usr/lib/x86_64-linux-gnu/wine/x86_64-windows")
# Each library with the DLLs behind it.
IMPORTS = {"kernel32": ["kernel32"], "ntdll": ["ntdll"], "userenv": ["userenv"], "ws2_32": ["ws2_32"], "dbghelp": ["dbghelp"],
           "advapi32": ["advapi32"], "user32": ["user32"], "shell32": ["shell32"], "bcrypt": ["bcrypt"],
           "synchronization": ["kernelbase"], "vcruntime": ["vcruntime140", "vcruntime140_1"], "ucrt": ["ucrtbase"]}
CLANG = ["clang++", "--target=x86_64-pc-windows-msvc", "-O1", "-ffreestanding", "-fno-builtin", "-fno-exceptions",
         "-Xclang", "-fno-threadsafe-statics", "-w", "-c"]


def run(*command):
    result = subprocess.run(list(map(str, command)), capture_output=True, text=True, errors="replace")
    if result.returncode:
        raise RuntimeError(f"{' '.join(map(str, command))}\nexited with {result.returncode}\n{result.stderr[-3000:]}")
    return result.stdout


def import_library(where, dll):
    """The import library of one of Wine's DLLs."""
    names = re.findall(r"^  Name: (\S+)$", run("llvm-readobj", "--coff-exports", WINE / f"{dll}.dll"), re.M)
    # Some DLLs export this, but the static part has to define it.
    names = [n for n in names if n != "_fltused"]
    definition, library = where / f"{dll}.def", where / f"{dll}.dll.lib"
    definition.write_text(f"LIBRARY {dll}.dll\nEXPORTS\n" + "".join(f'"{n}"\n' for n in names))
    run("llvm-dlltool", "-m", "i386:x86-64", "-d", definition, "-l", library)
    return library


def build(where):
    """Fill a new directory with libraries."""
    where.mkdir()
    parts = [where / f"{name}.obj" for name in ("crt", "console", "wide", "window")]
    with ThreadPoolExecutor() as pool:
        objects = [pool.submit(run, *CLANG, SOURCES / f"{p.stem}.cc", "-o", p) for p in parts]
        libraries = {name: [pool.submit(import_library, where, dll) for dll in dlls] for name, dlls in IMPORTS.items()}
        for job in objects:
            job.result()
        libraries = {name: [job.result() for job in jobs] for name, jobs in libraries.items()}
    # Either C runtime, static or not, is the static part with all of its DLLs.
    whole = [*parts, *libraries["vcruntime"], *libraries["ucrt"]]
    for name, members in {**libraries, "msvcrt": whole, "libcmt": whole, "oldnames": parts[:1], "msvcprt": parts[:1]}.items():
        run("llvm-ar", "qcsL", where / f"{name}.lib", *members)
