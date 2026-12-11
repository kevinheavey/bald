"""Check the winning ThinLTO module-list argument against the files the LLVM backend publishes."""
import argparse
from itertools import product
from pathlib import Path
import subprocess
import tempfile

from reference_lld import reference_lld_dir


def index_selection(work, linker, dialect):
    name = "ld.lld" if dialect == "mingw" else dialect
    wasm = name == "wasm-ld"
    coff = name == "lld-link"
    macho = name == "ld64.lld"
    module = "unit.obj" if coff or dialect == "mingw" else "unit.o"
    target, output, magic = {
        "ld.lld": ("x86_64-linux-gnu", "image.elf", b"\x7fELF"),
        "mingw": ("x86_64-w64-mingw32", "image.exe", b"MZ"),
        "wasm-ld": ("wasm32", "image.wasm", b"\0asm"),
        "lld-link": ("x86_64-pc-windows-msvc", "image.exe", b"MZ"),
        "ld64.lld": ("arm64-apple-macos11", "image.dylib", b"\xcf\xfa\xed\xfe"),
    }[dialect]
    # A generic CPU keeps an older clang's Apple CPU features, which the
    # pinned LLD's code generator may not recognise, out of its stderr.
    cpu = ["-mcpu=generic"] if macho else []
    subprocess.run(["clang", "--target=" + target, *cpu, "-flto=thin", "-x", "c", "-c", "-o", work / module, "-"],
                   input=b"void root(void) {}\n", check=True)
    inputs = [module]
    if wasm:
        # The universal driver treats raw bitcode alone as format-neutral.
        subprocess.run(["clang", "--target=wasm32", "-x", "c", "-c", "-o", work / "empty.o", "-"],
                       input=b"", check=True)
        inputs.append("empty.o")
    named = work / name
    named.symlink_to(linker)
    automatic = work / "bald"
    automatic.symlink_to(linker)
    ref = reference_lld_dir() / name
    first, second = "First.list", "Second.list"
    # None denotes a bare enable. An empty string denotes a joined, empty list.
    histories = [(), (None,), ("",), (first,), (first, None), (first, ""), (first, second),
                 (first, "", None), ("", second, None), (first, None, second, "")]
    count = 0
    # The MinGW driver ignores this GNU plugin operand. Appending it must
    # neither enable indexing nor redirect a list requested by a linker option.
    raw_options = (False, True) if dialect == "mingw" else (False,)
    remaps = (False, True) if dialect in ("mingw", "lld-link") else (False,)
    # The last replacement owns all three fields. Exercise both override
    # directions and distinguish an empty native directory from a nonempty one.
    prefixes = [(), ("",), (";",), (";native/",), (";native/", ""), ("", ";native/")] if wasm or macho else [()]
    for args, imports, prefix, raw, remap in product(histories, (False, True), prefixes, raw_options, remaps):
        names = [value for value in args if value is not None]
        winner = names[-1] if names else ""
        if not coff:
            flags = {
                "ld.lld": ["-m", "elf_x86_64", "-e", "root"],
                "mingw": ["-m", "i386pep", "-e", "root"],
                "wasm-ld": ["--no-entry", "--export=root"],
                "ld64.lld": ["-arch", "arm64", "-platform_version", "macos", "11", "11", "-dylib"],
            }[dialect]
            flags.extend(["-o", output])
            index = "--thinlto-index-only"
            flags.extend(index if value is None else index + "=" + value for value in args)
            base = "src/;indexes/" if macho else "old/;new/"
            flags.extend("--thinlto-prefix-replace=" + base + tail for tail in prefix)
            if imports:
                flags.append("--thinlto-emit-imports-files")
        else:
            flags = ["/entry:root", "/subsystem:console", "/nodefaultlib", "/out:" + output]
            index = "/ThinLTO-Index-Only"
            flags.extend(index if value is None else index + ":" + value for value in args)
            if imports:
                flags.append("/thinlto-emit-imports-files")

        if macho and prefix:
            flags.append("--thinlto-object-suffix-replace=.o;.native")
        if remap:
            if coff:
                flags.extend(["/thinlto-prefix-replace:src/;indexes/;native/",
                              "/thinlto-object-suffix-replace:.obj;.native"])
            else:
                flags.extend(["--thinlto-prefix-replace=src/;indexes/;native/",
                              "--thinlto-object-suffix-replace=" + Path(module).suffix + ";.native"])
        if raw:
            spelling = "-plugin-opt=" if remap else "--plugin-opt="
            operand = "thinlto-index-only"
            if imports:
                operand += "=Raw.list"
            elif len(args) % 2 == 0:
                operand += "="
            flags.append(spelling + operand)
        lists = (first, second, "Raw.list") if dialect == "mingw" else (first, second)
        for driver in (ref, named, automatic):
            with tempfile.TemporaryDirectory(dir=work) as directory:
                cwd = Path(directory)
                files = inputs
                if remap or (macho and prefix):
                    (cwd / "src").mkdir()
                    files = ["src/" + module]
                for source, path in zip(inputs, files, strict=True):
                    (cwd / path).hardlink_to(work / source)
                sentinel = b"previous output\n"
                for path in (output, *lists):
                    (cwd / path).write_bytes(sentinel)
                command = [driver] if driver == ref else [driver, "--no-fork"]
                result = subprocess.run([*command, *flags, *files], cwd=cwd, capture_output=True, timeout=30)
                native_dir = bool(prefix and prefix[-1] == ";native/")
                failure = native_dir and not winner
                context = (driver, flags, result.returncode, result.stderr)
                if result.returncode != int(failure) or result.stdout:
                    raise ValueError(context)
                if failure:
                    message = (b"--thinlto-prefix-replace=old_dir;new_dir;obj_dir must be used with --thinlto-index-only="
                               if driver == ref else b"ThinLTO native prefix requires --thinlto-index-only=FILE")
                    lines = result.stderr.splitlines()
                    if len(lines) != 1 or not lines[0].endswith(message):
                        raise ValueError(context)
                elif result.stderr:
                    raise ValueError(context)
                for path in lists:
                    if macho and prefix:
                        listed = ("native/" if native_dir else "indexes/") + "unit.native"
                    else:
                        listed = "native/unit.native" if remap else module
                    contents = (listed + "\n").encode() if not failure and winner == path else sentinel
                    if (cwd / path).read_bytes() != contents:
                        raise ValueError((*context, path, (cwd / path).read_bytes(), contents))
                image = (cwd / output).read_bytes()
                if args or failure:
                    if image != sentinel:
                        raise ValueError((*context, "replaced the image"))
                elif not image.startswith(magic):
                    raise ValueError((*context, "missing linked image"))
                stem = "indexes/unit.native" if remap or (macho and prefix) else module
                summary = cwd / (stem + ".thinlto.bc")
                # ld64.lld publishes summaries and imports on the way to this
                # diagnostic. Bald validates the prefix before starting LLVM.
                indexing = bool(args) and (not failure or (macho and driver == ref))
                summaries = set(cwd.rglob("*.thinlto.bc"))
                if summaries != ({summary} if indexing else set()):
                    raise ValueError((*context, summaries, summary))
                if indexing:
                    dump = subprocess.check_output(["llvm-bcanalyzer", "--dump", summary])
                    if b"<GLOBALVAL_SUMMARY_BLOCK " not in dump:
                        raise ValueError((*context, "missing LLVM summary"))
                imports_file = cwd / (stem + ".imports")
                imports_files = set(cwd.rglob("*.imports"))
                if imports_files != ({imports_file} if indexing and imports else set()):
                    raise ValueError((*context, imports_files, imports_file))
                if imports_files and imports_file.read_bytes():
                    raise ValueError((*context, "unexpected import in a single-module link"))
                count += 1
    return count


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linker", required=True, type=Path, help="universal Bald built with LLVM LTO")
    args = parser.parse_args()
    linker = args.linker.resolve(strict=True)
    with tempfile.TemporaryDirectory() as directory:
        for name in ("wasm-ld", "lld-link", "ld64.lld", "ld.lld", "mingw"):
            work = Path(directory) / name
            work.mkdir()
            print(f"{name}: {index_selection(work, linker, name)} ThinLTO links", flush=True)
