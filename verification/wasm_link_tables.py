#!/usr/bin/env python3
"""Test the Lean writers and readers of WebAssembly tables.

Modules from LLD and Bald are read into tables and written again. Node and
LLVM's obj2yaml have to find the same things in the result. One more module
is written from nothing. scripts/check-lean-formats.py runs this.
"""

from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

REPLAY = Path(os.environ["LEAN_PATH"], "WasmLinkTablesReplay")
LINKERS = {"lld": Path(os.environ["LLD_DIR"], "wasm-ld"), "bald": Path(os.environ["BALD_DIR"], "wasm-ld")}

SOURCE = """
__attribute__((import_module("env"), import_name("report"))) int report(int);
#define PUBLIC __attribute__((visibility("default")))
static int counts[4] = {1, 2, 3, 4};
static int zeros[100];
PUBLIC const char *text = "a string";
static int twice(int x) { return 2 * x; }
static int (*volatile chosen[2])(int) = {twice, report};
PUBLIC int run(int x) { return chosen[x & 1](x) + counts[x & 3] + zeros[x] + text[x]; }
"""
# Locals, a second signature and a thrown exception.
MORE = """
extern "C" __attribute__((visibility("default"))) long long more(long long a, double b) {
  long long sum = 0;
  for (int i = 0; i < b; i++) sum += a * i;
#ifdef __wasm_exception_handling__
  if (sum < 0) __builtin_wasm_throw(0, &sum);
#endif
  return sum;
}
"""
# The weak tag that libc++abi would define.
TAG = """
.globl __cpp_exception
.tagtype __cpp_exception i32
__cpp_exception:
"""
STATIC = ["--no-entry", "--export-dynamic"]
SHARED = ["-shared", "--experimental-pic"]
CASES = {
    "static": ([], STATIC),
    "stripped": ([], [*STATIC, "--strip-all"]),
    "table": ([], [*STATIC, "--export-table", "--growable-table", "--initial-memory=1048576", "--max-memory=2097152"]),
    "threads": (["-matomics", "-mbulk-memory"], [*STATIC, "--shared-memory", "--max-memory=1048576"]),
    "exceptions": (["-fwasm-exceptions"], STATIC),
    "memory64": (["--target=wasm64"], [*STATIC, "-mwasm64"]),
    "shared": (["-fPIC"], [*SHARED, "--soname=self.so", "--unresolved-symbols=import-dynamic"]),
}

# Print the imports, exports and custom sections of a module, and the
# results of its functions unless it needs a dynamic loader.
NODE = """
const m = new WebAssembly.Module(require('fs').readFileSync(process.argv[1]))
const found = {imports: WebAssembly.Module.imports(m), exports: WebAssembly.Module.exports(m)}
if (process.argv[2] == 'run') {
  const e = new WebAssembly.Instance(m, {env: {report: x => x + 1000}}).exports
  if (e.__wasm_call_ctors) e.__wasm_call_ctors()
  found.results = [0, 1, 2, 3].map(x => e.run(x)).concat(String(e.more(3n, 5)))
}
console.log(JSON.stringify(found))
"""
SAMPLE = """
const m = new WebAssembly.Module(require('fs').readFileSync(process.argv[1]))
const e = new WebAssembly.Instance(m, {env: {report: x => x, base: 7}}).exports
e.copy()
const text = (at, n) => Buffer.from(e.memory.buffer, at, n).toString()
console.log(JSON.stringify([e.add(100, 1), e.call(21), e.counter.value, String(e.least.value), e.hundred.value,
  e.function.value(4), e['copied base'].value, text(512, 3), text(1024, 5), e.table.length]))
"""


def run(*args):
    result = subprocess.run([str(a) for a in args], text=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    if result.returncode:
        raise AssertionError(f"{' '.join(map(str, args))[:300]}\n{result.stdout}{result.stderr}")
    return result.stdout


def node(script, *args):
    return json.loads(run("node", "-e", script, *args))


def loads_wide_tables():
    """Whether Node is at least the version that CI has. Older ones cannot
    load the 64-bit tables that LLD gives to wasm64."""
    return int(run("node", "--version")[1:].split(".")[0]) >= 24


def yaml(path):
    """LLVM's view. A count of data segments is only needed for passive
    ones, so the writer may leave it out."""
    return re.sub(r"  - Type: +DATACOUNT\n    Count: +\d+\n", "", run("obj2yaml", path))


def boundaries(data):
    """The length of each start of a module that ends between sections."""
    at, found = 8, {8}
    while at < len(data):
        at += 1
        size = shift = 0
        while True:
            byte = data[at]
            at += 1
            size |= (byte & 127) << shift
            shift += 7
            if byte < 128:
                break
        at += size
        found.add(at)
    assert at == len(data)
    return found


def check_module(module, mode):
    """Rewrite one linked module and compare it with the original. `mode` is
    what Node does with both: run them, load them, or nothing."""
    written = module.with_suffix(".again")
    run(REPLAY, "rewrite", module, written)
    before = node(NODE, module, mode) if mode else {}
    assert not mode or before == node(NODE, written, mode), module
    assert yaml(module) == yaml(written), module
    # Numbers are now as short as possible, so another round changes nothing.
    third = module.with_suffix(".third")
    run(REPLAY, "rewrite", written, third)
    assert written.read_bytes() == third.read_bytes(), module

    # Reading and writing could share a mistake, so compare what is read too.
    text, found = yaml(module), run(REPLAY, "describe", module).splitlines()
    exports = [f"export {n} {i}" for n, i in
               re.findall(r"      - Name: +(\S+)\n        Kind: +\w+\n        Index: +(\d+)", text)]
    assert exports == [line for line in found if line.startswith("export ")], module
    names = text.partition("    FunctionNames:\n")[2].partition("Names:\n")[0]
    names = [f"name {i} {n}" for i, n in re.findall(r"- Index: +(\d+)\n +Name: +'?([^'\n]*)", names)]
    assert names == [line for line in found if line.startswith("name ")], module
    signatures = text.partition("Type:            TYPE\n")[2].partition("\n  - Type:")[0]
    assert found[0] == f"types {signatures.count('- Index:')}", module

    # Nothing that stops within a section is a module.
    data = module.read_bytes()
    accepted = set(json.loads(run(REPLAY, "prefixes", module)))
    assert 8 in accepted and accepted <= boundaries(data), module
    return before


def check_case(root, name, mode):
    flags, link = CASES[name]
    objects = []
    for suffix, source in (("c", SOURCE), ("cpp", MORE)):
        path, output = root / f"{name}.{suffix}", root / f"{name}-{suffix}.o"
        path.write_text(source)
        only_cpp = ["-fwasm-exceptions"] if suffix == "c" else []
        run("clang", "--target=wasm32", "-O1", *[f for f in flags if f not in only_cpp], "-c", path, "-o", output)
        objects.append(output)
    if name == "exceptions":
        path = root / "tag.s"
        path.write_text(TAG)
        run("clang", "--target=wasm32", "-mexception-handling", "-c", path, "-o", root / "tag.o")
        objects.append(root / "tag.o")
    results = []
    for linker, program in LINKERS.items():
        module = root / f"{name}-{linker}.wasm"
        run(program, *link, *objects, "-o", module)
        results.append(check_module(module, mode))
        if name == "shared":
            facts = run(REPLAY, "describe", module)
            assert re.search(r"^memory \d+ align \d+ table \d+$", facts, re.MULTILINE), facts
    if mode == "run":
        assert results[0]["results"] == results[1]["results"], (name, results)


def check_sample(root):
    module = root / "sample.wasm"
    run(REPLAY, "sample", module)
    assert node(SAMPLE, module) == [36, 42, 42, "-9223372036854775808", 100, 8, 7, "abc", "hello", 140]
    again = root / "sample.again"
    run(REPLAY, "rewrite", module, again)
    assert module.read_bytes() == again.read_bytes()


def check_damage(root):
    for name, data in {"empty": b"", "magic": b"\0asn\1\0\0\0", "version": b"\0asm\2\0\0\0",
                       "unknown section": b"\0asm\1\0\0\0\x20\0", "repeated section": b"\0asm\1\0\0\0\1\1\0\1\1\0",
                       "order": b"\0asm\1\0\0\0\2\1\0\1\1\0", "number too long": b"\0asm\1\0\0\0\1\x80\x80\x80\x80\x80\0",
                       "left over": b"\0asm\1\0\0\0\1\2\0\0", "no body": b"\0asm\1\0\0\0\1\4\1\x60\0\0\3\2\1\0",
                       "huge count": b"\0asm\1\0\0\0\1\5\xff\xff\xff\xff\x0f"}.items():
        path = root / "damaged.wasm"
        path.write_bytes(data)
        result = subprocess.run([REPLAY, "describe", path], text=True, capture_output=True)
        assert result.returncode == 1 and "uncaught exception" in result.stderr, (name, result)


def main():
    with tempfile.TemporaryDirectory() as directory, ThreadPoolExecutor(4) as pool:
        root = Path(directory)
        modes = {**dict.fromkeys(CASES, "run"), "shared": "load"}
        if not loads_wide_tables():
            print("Node is older than 24, so the wasm64 modules are not run")
            modes["memory64"] = None
        jobs = [pool.submit(check_case, root, name, modes[name]) for name in CASES]
        jobs += [pool.submit(check_sample, root), pool.submit(check_damage, root)]
        for job in jobs:
            job.result()
    print(f"checked {len(CASES)} kinds of module from {len(LINKERS)} linkers")


if __name__ == "__main__":
    main()
