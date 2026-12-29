#!/usr/bin/env python3
"""Check what the theorem about valid modules assumes of object files, and that it is needed.

`Related` in WasmLinkClaim says that each index in a function has a relocation that names what stands there, and that nothing else has
one. `WasmLinkRelatedMain` decides it. It must hold for the objects of Clang, rustc and the installed libraries, and not if a
relocation is at another place.

Two modules then pass every stage of the claim about whole links except validity: one with an unused function that is not valid, and one
where a block names its type in a byte that engines read as something else, as LLD's --compress-relocations does.
"""

from concurrent.futures import ThreadPoolExecutor
import itertools
import os
from pathlib import Path
import re
import subprocess
import tempfile

from wasm_link_meaning import CLANG, LINKERS, leb, run, sections
from wasm_link_read import libraries

LEAN = Path(os.environ["LEAN_PATH"])
SOURCE = """
.globaltype base, i32
.tabletype __indirect_function_table, funcref
.functype callee (i32) -> (i32)
.globl f
.type f,@function
f:
  .functype f (i32) -> (i32)
  global.get base
  call callee
  i32.const 0
  call_indirect (i32) -> (i32)
  end_function
"""


def ask(command, *args):
    result = subprocess.run([LEAN / command, *map(str, args)], text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    return result.returncode, result.stdout


def number(n):
    out = []
    while n >= 128:
        out, n = [*out, n & 127 | 128], n >> 7
    return bytes([*out, n])


def grown(data, id_, change):
    """Change the contents of a section, which can grow."""
    out, p = [data[:8]], 8
    while p < len(data):
        size, start = leb(data, p + 1)
        contents = data[start:start + size]
        contents = change(contents) if data[p] == id_ else contents
        out.append(data[p:p + 1] + number(len(contents)) + contents)
        p = start + size
    return b"".join(out)


def check_libraries(pool):
    paths = [path for found in libraries().values() for path in found]
    files = functions = 0
    for path, (code, text) in zip(paths, pool.map(lambda p: ask("WasmLinkRelatedMain", p), paths)):
        assert code == 0, f"{path}: {text}"
        counts = re.match(r"(\d+) files, (\d+) functions, 0 not related$", text.strip())
        files, functions = files + int(counts[1]), functions + int(counts[2])
    print(f"libraries: {functions} functions in {files} files have a relocation for each index")


def check_damage(work):
    """Move each relocation of an object by a byte."""
    (work / "f.s").write_text(SOURCE)
    run(CLANG, "--target=wasm32", "-mreference-types", "-c", work / "f.s", "-o", work / "f.o")
    code, text = ask("WasmLinkRelatedMain", work / "f.o")
    assert code == 0, text
    data = (work / "f.o").read_bytes()
    name = data.index(b"\x0areloc.CODE") + 11
    count, p = leb(data, leb(data, name)[1])
    changed = 0
    for _ in range(count):
        kind, at = data[p], p
        offset, after = leb(data, p + 1)
        _, p = leb(data, after)
        for new in offset + 1, offset - 1:
            bad = bytearray(data)
            bad[at + 1] = new
            (work / "bad.o").write_bytes(bad)
            code, text = ask("WasmLinkRelatedMain", work / "bad.o")
            assert code != 0, f"accepted a relocation of type {kind} at {new} instead of {offset}: {text}"
            changed += 1
    assert count == 4, f"{count} relocations"
    print(f"{changed} misplaced relocations are found")


def reason(output, *args):
    return ask("WasmLinkClaimMain", output, *args)[1]


def check_unused(work):
    """A module is not right if a function that nothing uses is not valid."""
    (work / "g.s").write_text(".globl g\n.type g,@function\ng:\n.functype g () -> ()\nend_function\n")
    run(CLANG, "--target=wasm32", "-c", work / "g.s", "-o", work / "g.o")
    args = [work / "g.o", "--no-entry", "--export=g", "-s"]
    for name, linker in LINKERS.items():
        output = work / f"{name}.wasm"
        run(linker, *args, "-o", output)
        assert reason(output, *args) == "right\n", name
        data = output.read_bytes()
        for body, good in ((b"\x02\x00\x0b", True), (b"\x03\x00\x1a\x0b", False)):
            more = grown(grown(data, 3, lambda c: bytes([c[0] + 1]) + c[1:] + b"\x00"), 10, lambda c: bytes([c[0] + 1]) + c[1:] + body)
            (work / "more.wasm").write_bytes(more)
            text = reason(work / "more.wasm", *args)
            assert text == "right\n" if good else "not valid" in text, f"{name}: {text}"
    print("an unused function has to be valid")


def check_blocks(work):
    """Blocks with more than 64 types, whose numbers can be read as signed ones."""
    types = [c for n in range(1, 5) for c in itertools.product(("i32", "i64", "f32", "f64"), repeat=n)][:100]
    code = []
    for some in types:
        code += [f"{t}.const {'0.0' if t[0] == 'f' else '0'}" for t in some]
        code += [f"block ({', '.join(some)}) -> ()", *["drop"] * len(some), "end_block"]
    (work / "b.s").write_text(".globl b\n.type b,@function\nb:\n.functype b () -> ()\n" + "\n".join(code) + "\nend_function\n")
    run(CLANG, "--target=wasm32", "-mmultivalue", "-c", work / "b.s", "-o", work / "b.o")
    args = [work / "b.o", "--no-entry", "--export=b", "-s"]
    for name, linker in LINKERS.items():
        for flags in ((), ("--compress-relocations",)):
            output = work / f"{name}.wasm"
            run(linker, *args, *flags, "-o", output)
            text = reason(output, *args, *flags)
            if name == "lld" and flags:
                # wasm-ld 23 writes 64 as 0x40, which means no type. What the module preserves is wrong too, not only its validity.
                meaning = ask("WasmLinkMeaningReplay", output, *args, *flags)[1]
                assert "not valid" in text and "the type of a block reads as something else" in meaning, text + meaning
            else:
                assert text == "right\n", f"{name} {flags}: {text}"
    print("blocks with 100 types keep them, except with wasm-ld --compress-relocations")


def main():
    with tempfile.TemporaryDirectory() as directory, ThreadPoolExecutor(os.cpu_count()) as pool:
        work = Path(directory)
        check_damage(work)
        check_unused(work)
        check_blocks(work)
        check_libraries(pool)


if __name__ == "__main__":
    main()
