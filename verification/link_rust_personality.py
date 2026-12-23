"""Compare loaded Rust LSDA decisions with libstd's actual x86-64 personality."""

import argparse
from contextlib import chdir
from pathlib import Path
import subprocess
import tempfile

from link_libc import ARGS
from link_libc_rust import SOURCE, execute
from link_reference_tools import at, compare_linked, require, run, unwind_linked


HOST = Path(__file__).with_suffix(".c").resolve()


def probe(data, size, expected):
    # The C driver supplies an instruction PC and a return address at
    # two different load addresses. Both must give the same replies.
    p = subprocess.run(["./probe", str(size)], input=data, capture_output=True, timeout=10)
    actual = p.stdout.decode().splitlines()
    require(p.returncode == 0 and not p.stderr, (p.returncode, p.stderr))
    require(len(actual) == 4*size and len(expected) == size, (size, len(expected), len(actual)))
    for row, wanted in zip(actual, expected*4, strict=True):
        # At the handler frame the cleanup reply must still install
        # exactly the selected landing pad.
        _, search, normal, _ = wanted.split()
        if search == "found":
            wanted += " "+normal
        require(row == wanted, (data.hex(), row, wanted))


def synthetic(ref):
    tool = ref.with_name("SystemLinkUnwindMain")
    # Root at the last pair. A displacement of -3 links to the
    # preceding pair. Rust 1.100 treats a linked action as a catch.
    header = bytes.fromhex("ff ff 01 04 01 02")
    tables = [(header + bytes([0, 0]), "resume resume resume"),
              (header + bytes([4, 0]), "resume install-4 install-4")]
    for actions, kind in [
        ([1, 0], "found install-4 install-4"),
        ([127, 0], "found install-4 resume"),
        ([1, 0, 0, 125], "found install-4 install-4"),
        ([0, 0, 127, 125], "found install-4 install-4"),
        ([1, 0, 0, 0], "resume install-4 install-4"),
    ]:
        payload = bytes([1, 4, 1, 2, 4, len(actions)-1, *actions])
        if 1 in actions:
            payload += bytes(4)
        tables.append((bytes([0xff, 0x9b, len(payload)]) + payload + bytes(127 in actions), kind))
    path = Path("lsda")
    for data, kind in tables:
        path.write_bytes(data)
        marker, *rows = run(tool, "--lsda", path, "6").splitlines()
        require(marker == f"table 0 {len(data)} 6" and rows[1] == f"1 {kind}", (data, rows))
        probe(data, 6, rows)
    # Invalid bytes must fail in the reader before being sent to libstd.
    for bad in [tables[3][0][:-1], tables[4][0].replace(b"\x7d", b"\x7f"),
                tables[4][0].replace(b"\x7d", b"\x7c")]:
        path.write_bytes(bad)
        run(tool, "--lsda", path, "6", failure="undecodable Rust LSDA")


def compare(ref, bald, rustc, runtime):
    libdir = runtime.parent
    obj = Path("panic.o")
    run(rustc, "--edition=2024", "-Copt-level=2", "-Cprefer-dynamic", "-Cpanic=unwind",
        "-Crelocation-model=pie", "--emit=obj", "--cfg", "c_entry", "-Cforce-unwind-tables=n",
        SOURCE, "-o", obj)
    args = ["-rpath", libdir, *ARGS, "--rust-std", runtime, obj]
    out = Path("panic")
    run(ref, "-o", out, *args)
    execute(out, False)
    count = 0
    for flags in [["-fuse-ld=bfd"]] + ([["-B./bin/"]] if bald else []):
        run("gcc", *flags, "-pie", "-Wl,-rpath,"+str(libdir), "-o", "other", obj, runtime, "-lgcc_s")
        execute(Path("other"), False)
        compare_linked(ref, "other")
        count += decisions(Path("other").read_bytes(), unwind_linked(ref, "other", "--panics"))
    return count


def decisions(image, result):
    """Give each exception table of the file to the real personality routine."""
    rows = iter(result.splitlines())
    seen = set()
    count = 0
    for header in rows:
        marker, addr, length, size = header.split()
        require(marker == "table", header)
        pos = at(image, int(addr))
        data = image[pos:pos+int(length)]
        expected = [next(rows) for _ in range(int(size))]
        probe(data, int(size), expected)
        count += len(expected)
        for line in expected:
            _, search, normal, forced = line.split()
            if normal.startswith("install-"):
                seen.add((search, forced == "resume"))
    require({("resume", False), ("found", False), ("found", True)} <= seen, seen)
    return count


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("ref", type=Path)
    parser.add_argument("--bald", type=Path)
    args = parser.parse_args()
    ref = args.ref.resolve()
    bald = args.bald.resolve() if args.bald else None
    rustc = Path(run("rustc", "--print", "sysroot").strip()) / "bin" / "rustc"
    libdir = Path(run("rustc", "--print", "target-libdir").strip())
    [runtime] = libdir.glob("libstd-*.so")
    with tempfile.TemporaryDirectory() as root, chdir(root):
        if bald:
            Path("bin").mkdir()
            Path("bin/ld").symlink_to(bald)
        run("gcc", "-O2", "-Wall", "-Wextra", "-Werror", "-std=c11", HOST,
            "-Wl,-rpath,"+str(libdir), runtime, "-lgcc_s", "-o", "probe")
        synthetic(ref)
        count = compare(ref, bald, rustc, runtime)
    print(f"Compared Rust search, cleanup and forced unwinding at {count} offsets and seven test LSDAs")


if __name__ == "__main__":
    main()
