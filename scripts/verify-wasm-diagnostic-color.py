"""Compare WebAssembly diagnostic color selection with LLVM wasm-ld on pipes and Unix terminals."""
import argparse
import errno
from itertools import product
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

from reference_lld import EXE, reference_lld_dir


def terminal_stderr(command, work, env):
    master, slave = os.openpty()
    with os.fdopen(master, "rb", buffering=0) as reader:
        with os.fdopen(slave, "wb") as writer:
            # These fixtures emit at most a few short diagnostic lines on stderr.
            result = subprocess.run(command, cwd=work, env=env, stdout=subprocess.PIPE, stderr=writer, timeout=10)
        chunks = []
        while True:
            try:
                data = reader.read(4096)
            except OSError as error:
                if error.errno != errno.EIO:
                    raise
                break  # Linux reports EIO after the last slave descriptor closes.
            if not data:
                break
            chunks.append(data)
    return result, b"".join(chunks)


def outcome(driver, flags, obj, output, env=None, tty=False):
    output.unlink(missing_ok=True)
    command = [driver, *flags, "-o", output, obj]
    if tty:
        result, stderr = terminal_stderr(command, output.parent, env)
    else:
        result = subprocess.run(command, capture_output=True, cwd=output.parent, env=env, timeout=10)
        stderr = result.stderr
    if result.returncode not in (0, 1) or (result.returncode and not stderr):
        raise ValueError((command, result.returncode, stderr))
    invalid = b"unknown option: --color-diagnostics="
    values = [line.split(invalid, 1)[1] for line in stderr.splitlines() if invalid in line]
    return (result.returncode, bool(result.stdout), output.is_file(), values,
            b"\x1b[" in stderr, b"undefined symbol: missing" in stderr)


def compare(linker, reference, work):
    obj = work / "root.o"
    subprocess.run(["clang", "--target=wasm32", "-c", "-x", "c", "-", "-o", obj], check=True,
                   input=b"extern int missing(void); int root(void) { return missing(); }")
    settings = [(), ("--color-diagnostics",), ("-no-color-diagnostics",), ("--color-diagnostics=auto",),
                ("-color-diagnostics=bad",), ("--color-diagnostics=",), ("-o", "--color-diagnostics=bad"),
                ("--entry", "--color-diagnostics"), ("-ojoined", "--color-diagnostics=never")]
    phases = [("--help",), ("--version",), ("--no-entry", "--export=root", "--warn-unresolved-symbols")]
    count = 0
    for first, second, phase in product(settings, settings, phases):
        flags = (*first, *second, *phase)
        expected = outcome(reference, flags, obj, work / "reference.wasm")
        got = outcome(linker, flags, obj, work / "bald.wasm")
        if got != expected:
            raise ValueError((flags, expected, got))
        count += 1
    if os.name == "posix":
        # LLVM 23 added alacritty, ghostty and kitty as exact names.
        version = subprocess.check_output([reference, "--version"], text=True).split("LLD ")[1]
        terms = [None, "", "dumb", "DUMB", "tmux", "ansi", "ansi-more", "cygwin", "linux",
                 "screen", "screen-extra", "xterm-fake", "vt100-wide", "rxvt", "color", "dumb-256color",
                 "color-end", "XTERM", os.fsdecode(b"xterm-\xff"), os.fsdecode(b"\xffcolor")]
        if int(version.split(".")[0]) >= 23:
            terms.extend(["alacritty", "ghostty", "kitty"])
        warning = ("--no-entry", "--export=root", "--warn-unresolved-symbols")
        cases = [warning, ("--color-diagnostics=auto", *warning), ("--color-diagnostics=never", *warning),
                 ("--color-diagnostics=always", *warning), ("--bogus",), ("--color-diagnostics=bad",),
                 ("-o", "--no-color-diagnostics", "--bogus"),
                 ("--color-diagnostics=always", "--color-diagnostics=auto", "--bogus"),
                 ("--no-color-diagnostics", "--color-diagnostics=bad"),
                 ("--color-diagnostics=always", "--color-diagnostics=bad"),
                 ("--color-diagnostics", "-o", "--color-diagnostics=bad", "--bogus")]
        for term, tty, flags in product(terms, [False, True], cases):
            env = os.environ.copy()
            if term is None:
                env.pop("TERM", None)
            else:
                env["TERM"] = term
            expected = outcome(reference, flags, obj, work / "reference.wasm", env, tty)
            got = outcome(linker, flags, obj, work / "bald.wasm", env, tty)
            if got != expected:
                raise ValueError((term, tty, flags, expected, got))
            count += 1
    return count


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linker", required=True, type=Path, help="path to bald or bald-wasm")
    parser.add_argument("--reference", help="override the pinned wasm-ld")
    args = parser.parse_args()
    reference = shutil.which(args.reference) if args.reference else reference_lld_dir() / ("wasm-ld" + EXE)
    if reference is None:
        parser.error(f"cannot find reference linker {args.reference}")
    with tempfile.TemporaryDirectory() as directory:
        work = Path(directory)
        named = work / ("wasm-ld" + EXE)
        if os.name == "nt":
            shutil.copy2(args.linker, named)
        else:
            named.symlink_to(args.linker.resolve(strict=True))
        count = compare(named, Path(reference).absolute(), work)
    print(f"Verified {count} WebAssembly diagnostic color command lines on both linkers.")
