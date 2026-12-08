"""Check build-id option ordering, diagnostics and emitted identifiers against wasm-ld."""
import argparse
import hashlib
from itertools import product
from pathlib import Path
import re
import shutil
import subprocess
import tempfile


def uleb(data, offset):
    value = 0
    for shift in range(0, 35, 7):
        byte = data[offset]
        offset += 1
        value |= (byte & 127) << shift
        if byte < 128:
            return value, offset
    raise ValueError("invalid WebAssembly section length")


def identifier(data):
    if data[:8] != b"\0asm\x01\0\0\0":
        raise ValueError("invalid WebAssembly header")
    pos = 8
    found = None
    while pos < len(data):
        kind = data[pos]
        size, pos = uleb(data, pos + 1)
        end = pos + size
        if end > len(data):
            raise ValueError("section extends past end of module")
        if kind == 0:
            n, name = uleb(data, pos)
            if data[name:name + n] == b"build_id":
                count, start = uleb(data, name + n)
                if start + count != end or found is not None:
                    raise ValueError("malformed or duplicate build_id")
                found = (start, data[start:end])
        pos = end
    return found


def artifact(data, style):
    found = identifier(data)
    if style == "none":
        if found is not None:
            raise ValueError("unexpected build_id section")
        return
    if found is None:
        raise ValueError(f"missing build_id section for {style}")
    start, value = found
    if style.startswith("0x"):
        digits = style[2:]
        valid = value == bytes(int(digits[i:i + 2], 16) for i in range(0, len(digits), 2))
    elif style in ("sha1", "tree"):
        tree = data[:start] + b" " * len(value) + data[start + len(value):]
        chunk = 1024 * 1024
        hashes = b"".join(hashlib.sha1(tree[i:i + chunk]).digest() for i in range(0, len(tree), chunk))
        valid = value == hashlib.sha1(hashes).digest()
    elif style in ("fast", "uuid"):
        version = 5 if style == "fast" else 4
        valid = len(value) == 16 and value[8] >> 6 == 2 and value[6] >> 4 == version
    else:
        raise ValueError(f"unexpected successful style {style!r}")
    if not valid:
        raise ValueError(f"incorrect build_id for {style[:20]!r} ({len(value)} identifier bytes)")


def outcome(driver, args, style, obj, output):
    sentinel = b"existing output"
    output.write_bytes(sentinel)
    result = subprocess.run([driver, *args, "--no-entry", "-s", "--export=root", obj, "-o", output],
                            cwd=obj.parent, capture_output=True, text=True, timeout=10)
    if result.returncode not in (0, 1):
        raise ValueError((driver, args, result))
    lines = [re.sub(r"^.*?: error(?:\[[^]]+\])?: ", "", line) for line in result.stderr.splitlines()]
    data = output.read_bytes()
    if data != sentinel:
        if result.returncode or "--help" in args or "--version" in args:
            raise ValueError((args, "overwrote output"))
        artifact(data, style)
        if obj.name == "large.o" and len(data) <= 1024 * 1024:
            raise ValueError("SHA-1 fixture must span two chunks")
    return result.returncode, bool(result.stdout), lines, data != sentinel


def compare(linker, reference, work):
    def compile_obj(name, source):
        obj = work / name
        subprocess.run(["clang", "--target=wasm32", "-c", "-x", "c", "-", "-o", obj], input=source, text=True, check=True)
        return obj

    obj = compile_obj("root.o", "int root(void) { return 7; }")
    cases = []
    forms = [((), None), (("--build-id",), "fast"), (("-build-id=tree",), "tree"),
             (("--build-id=none",), "none"), (("--build-id=uuid",), "uuid"),
             (("--build-id=0xaBc",), "0xaBc"), (("--build-id=",), ""),
             (("--build-id=0x0z",), "0x0z"), (("--export-if-defined", "--build-id=bad"), None)]
    for (a, first), (b, last), phase in product(forms, forms, [(), ("--help",), ("--version",)]):
        selected = last if last is not None else first
        cases.append(((*a, *b, *phase), "none" if selected is None else selected, obj))
    for size in [0, 1, 116, 117, 118, 127]:
        style = "0x" + "a5" * size
        cases.append((("--build-id=" + style,), style, obj))
    for limit in [0, 1, 2, 3, 4]:
        cases.append((("--build-id=bad", "--max-memory=x", "--threads=0", "--shared", "--export-table",
                       f"--error-limit={limit}", "--version"), "bad", obj))
    large = compile_obj("large.o", "unsigned char a[1048580] = {[1048579] = 1}; int root(int i) { return a[i]; }")
    for style in ["sha1", "tree"]:
        cases.append((("--build-id=bad", "--build-id=" + style), style, large))
    for args, style, obj in cases:
        expected = outcome(reference, args, style, obj, work / "ref.wasm")
        got = outcome(linker, args, style, obj, work / "bald.wasm")
        if got != expected:
            raise ValueError((args, expected, got))
    # LLVM 22 and 23 copy long literal IDs over the second length byte.
    # Check these boundaries against the tool-conventions varuint32 format.
    long_ids = [128, 129, 255, 256, 16383, 16384]
    for size in long_ids:
        style = "0x" + "a5" * size
        result = outcome(linker, ("--build-id=" + style,), style, work / "root.o", work / "bald.wasm")
        if result != (0, False, [], True):
            raise ValueError((size, result))
    return len(cases), len(long_ids)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linker", type=Path, required=True)
    parser.add_argument("--reference", default="wasm-ld")
    args = parser.parse_args()
    reference = shutil.which(args.reference)
    if reference is None:
        parser.error(f"cannot find {args.reference}")
    with tempfile.TemporaryDirectory() as work:
        count, long_ids = compare(args.linker.resolve(strict=True), Path(reference).absolute(), Path(work))
    print(f"Verified {count} build-id command lines on both linkers and {long_ids} long IDs against the Wasm format.")
