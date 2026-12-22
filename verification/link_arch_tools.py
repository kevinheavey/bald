"""Assemble and inspect ELF64 images produced by the static instruction backends."""

from pathlib import Path
import struct
import subprocess

from link_reference_tools import at, require, run, symbol_table_header, symbols


def assemble(clang, target, name, source, *flags):
    path = name + ".o"
    run(clang, "--target=" + target + "-linux-gnu", *flags, "-c", "-x", "assembler",
        "-o", path, "-", source=source + "\n")
    return path


def distant(obj, alignment):
    """Force a separate, distant RX load without creating a large input file."""
    data = bytearray(Path(obj).read_bytes())
    _, rows = symbol_table_header(data)
    [text] = [p for p in rows
              if struct.unpack_from("<Q", data, p + 8)[0] == 6 and
              struct.unpack_from("<Q", data, p + 32)[0]]
    struct.pack_into("<Q", data, text + 48, alignment)
    name = "far-" + obj
    Path(name).write_bytes(data)
    return name


def execute(qemu, path, expected, *, cpu=None):
    processor = ["-cpu", cpu] if cpu else []
    result = subprocess.run([qemu, *processor, path], capture_output=True, timeout=10)
    require((result.returncode, result.stdout, result.stderr) == (expected, b"", b""), (path, result))


def reference(ref, name, machine, inputs):
    run(ref, "-o", name, *inputs)
    run(ref, "--check", name, *inputs)
    run(ref, "--audit", name, *inputs)
    image = Path(name).read_bytes()
    require(struct.unpack_from("<HH", image, 16) == (2, machine), name)
    addresses = {k: v[0] for k, v in symbols(name).items()}
    require(struct.unpack_from("<Q", image, 24)[0] == addresses["_start"], name)
    return image, addresses


def damage(ref, inputs, image, *addresses):
    for address in addresses:
        bad = bytearray(image)
        bad[at(image, address)] ^= 1
        Path("changed").write_bytes(bad)
        run(ref, "--check", "changed", *inputs, failure="does not satisfy")


def reject(ref, reason, *inputs):
    run(ref, "-o", "failed", *inputs, failure=reason)
    require(not Path("failed").exists(), "published failed link")


def compare(args, qemu, name, inputs, expected):
    if not qemu:
        return
    execute(qemu, name, expected)
    for tool, suffix in [(args.bald, ".bald"), (args.lld, ".lld")]:
        if tool:
            run(tool, "-static", "-o", name + suffix, *inputs)
            execute(qemu, name + suffix, expected)


def word_at(image, offset):
    return struct.unpack_from("<I", image, offset)[0]


def word(image, pc):
    return word_at(image, at(image, pc))


def signed(x, bits):
    return x - (1 << bits) if x & (1 << (bits - 1)) else x
