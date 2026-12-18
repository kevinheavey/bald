#!/usr/bin/env python3
"""Assembler wrapper for GCC LTO links under ld-capture.

GCC's LTO code generation runs the assembler during the link, and an
`.incbin` in inline assembly (Stockfish embeds its network file this way)
makes it read a file the linker's dependency file never names. ld-capture
puts this wrapper first on COMPILER_PATH (as /usr/lib/corpus/as-capture/as)
for links that load GCC's LTO plugin; it appends each file an `.incbin`
resolves to (cwd first, then -I directories, as the assembler searches) to
$CORPUS_INCBIN_LIST, then runs the real assembler on the same input.
"""
import os
import re
import subprocess
import sys

REAL = "/usr/x86_64-pc-linux-gnu/bin/as"
INCBIN = re.compile(rb'^\s*\.incbin\s+"([^"]+)"', re.M)
# Options whose value is the next argument.
WITH_VALUE = {"-o", "-I", "--MD", "-MF", "--defsym", "--debug-prefix-map", "-march", "-mtune"}


def main() -> int:
    args = sys.argv[1:]
    record = os.environ.get("CORPUS_INCBIN_LIST")
    if not record:
        os.execv(REAL, [REAL] + args)
    include, files, i = [], [], 0
    while i < len(args):
        a = args[i]
        if a in WITH_VALUE and i + 1 < len(args):
            if a == "-I":
                include.append(args[i + 1])
            i += 2
            continue
        if a.startswith("-I") and len(a) > 2:
            include.append(a[2:])
        elif a == "-" or not a.startswith("-"):
            files.append(a)
        i += 1
    use_stdin = not files or "-" in files
    data = sys.stdin.buffer.read() if use_stdin else b""
    texts = [data] if use_stdin else []
    for f in files:
        if f != "-":
            try:
                with open(f, "rb") as fh:
                    texts.append(fh.read())
            except OSError:
                pass
    found = []
    for text in texts:
        for name in INCBIN.findall(text):
            name = os.fsdecode(name)
            for d in ([""] if os.path.isabs(name) else ["", *include]):
                path = os.path.join(d, name)
                if os.path.isfile(path):
                    found.append(os.path.abspath(path))
                    break
    if found:
        with open(record, "a") as out:
            out.write("".join(p + "\n" for p in found))
    return subprocess.run([REAL] + args, input=data if use_stdin else None).returncode


if __name__ == "__main__":
    sys.exit(main())
