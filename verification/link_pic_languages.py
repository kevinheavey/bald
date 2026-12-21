"""Load compiler-generated GOT references, property notes and function pointers."""

import argparse
from contextlib import chdir
from pathlib import Path
import shutil
import struct
import tempfile

from link_pic import at_bias, damage, decode_relr, link, named_sections, no_labels, section
from link_reference_properties import FEATURE, annotated, damaged, inspect, program_rows
from link_reference_tools import assemble, at, require, run


def cpp():
    # With RTTI disabled the address point follows two zero words.
    # Keep a virtual call across the function boundary.
    run("g++", "-std=c++17", "-O2", "-c", "-fPIC", "-ffreestanding", "-fno-plt",
        "-fno-rtti", "-fno-exceptions", "-fno-devirtualize", "-fno-stack-protector",
        "-fcf-protection=none", "-x", "c++", "-", "-o", "dispatch.o", source="""
        extern "C" {
            extern int value;
            int add(int);
        }
        struct Operation { virtual int run(int) const = 0; };
        struct Bump : Operation {
            int run(int x) const override { return add(x) + 1; }
        };
        extern "C" { Bump instance; }
        extern "C" __attribute__((noinline)) int dispatch(const Operation &f, int x) {
            return f.run(x);
        }
        extern "C" int calculate() { return dispatch(instance, value); }
    """)


def rust():
    run("rustc", "--edition=2024", "--crate-type=lib", "--emit=obj", "-Copt-level=2",
        "-Cpanic=abort", "-Crelocation-model=pic", "-Cforce-unwind-tables=yes",
        "-o", "callback.o", "-", source="""
        #![no_std]
        unsafe extern "C" {
            static value: i32;
            fn add(x: i32) -> i32;
        }
        #[unsafe(no_mangle)]
        pub static callback: unsafe extern "C" fn(i32) -> i32 = add;
        #[unsafe(no_mangle)]
        pub extern "C" fn calculate() -> i32 {
            unsafe {
                let f = core::ptr::read_volatile(&raw const callback);
                f(core::ptr::read_volatile(&raw const value)).wrapping_add(1)
            }
        }
    """)


def exercise(ref, others, start, name):
    inputs = ["--gc-sections", start, name + ".o"]
    link(ref, name, ["--no-relax", *inputs], 42, others)
    for flag in ("--no-relax", "--relax"):
        opts = ["-static-pie", flag, *inputs]
        data, syms = link(ref, name + flag, opts, 42)
        if name == "dispatch":
            address_point = syms["_ZTV4Bump"][0] + 16
            fields = [(syms["instance"][0], address_point),
                      (address_point, syms["_ZNK4Bump3runEi"][0])]
        else:
            fields = [(syms["callback"][0], syms["add"][0])]
        sites = [p for p, _ in fields]
        for site, target in fields:
            require(struct.unpack_from("<Q", data, at(data, site))[0] == target,
                    (name, "incorrect pointer", site, target))
        if list(named_sections(data, ".got")):
            got, _, size = section(data, ".got")
            sites.extend(range(got, got + size, 8))
        elif flag == "--no-relax":
            raise AssertionError("expected indirect compiler references")
        require(decode_relr(data) == sorted(sites), (name, "wrong relative locations"))
        damage(ref, opts, data, *(at(data, p) for p, _ in fields))
        for bias in (-0x200000, 0x2000000000):
            at_bias(data, bias)


def properties(ref, others, compiler):
    # The entry requests IBT and SHSTK. The selected compiler object
    # contributes IBT alone. The unused archive member contributes neither.
    name = "features-" + compiler
    entry = annotated(name + "-entry", """
        .globl _start, value
        _start: endbr64
                call twice
                mov %eax,%edi
                mov $60,%eax
                syscall
        .data
        value: .long 21
    """, [(FEATURE, 3)])
    code = name + "-twice.o"
    run(compiler, "-c", "-O2", "-x", "c", "-fPIC", "-ffreestanding", "-fcf-protection=branch",
        "-fno-stack-protector", "-fno-asynchronous-unwind-tables", "-fno-unwind-tables",
        "-o", code, "-", source="extern int value; int twice(void) { return value+value; }")
    idle = assemble(name + "-idle", ".globl idle; idle: ret")
    archive = name + ".a"
    run("ar", "rcsT", archive, idle, code)
    inputs = ["--gc-sections", entry, archive]
    args = ["--no-relax", *inputs]
    link(ref, name, args, 42, others)
    inspect(Path(name), [(FEATURE, 1)])
    damaged(ref, Path(name), args)

    opts = ["-static-pie", *args]
    for flag in ["--no-relax", "--relax"]:
        out = name + flag
        options = ["-static-pie", flag, *inputs]
        data, _ = link(ref, out, options, 42)
        inspect(Path(out), [(FEATURE, 1)])
        _, pos, _ = section(data, ".note.gnu.property")
        start, = struct.unpack_from("<Q", data, 32)
        count, = struct.unpack_from("<H", data, 56)
        require(pos == start + 56*count, "property note overlaps the PIE program table")
        damage(ref, options, data, pos+24)
        at_bias(data, -0x200000)
        at_bias(data, 0x2000000000)
    for tool in others:
        out = Path(name + "-pie-" + Path(tool).name)
        run(tool, "-static", "-pie", "--no-dynamic-linker", "-z", "pack-relative-relocs",
            "-o", out, *args)
        inspect(out, [(FEATURE, 1)])
        run(ref, "--audit", out, *opts)
        data = out.read_bytes()
        ph, = program_rows(data, 0x6474e553)
        no_labels(ref, data, opts, [ph+16, section(data, ".note.gnu.property")[1]+24])

    # Selecting the same unprotected object as a regular file clears
    # the feature even though its only section is garbage collected.
    plain, _ = link(ref, name + "-plain", [*opts, idle], 42)
    inspect(Path(name + "-plain"), [])
    run(ref, "--repair", name + "--no-relax", "-o", name + "-updated", *opts, idle)
    require(Path(name + "-updated").read_bytes() == plain, "stale property after repair")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("ref", type=Path)
    parser.add_argument("--bald", type=Path)
    args = parser.parse_args()
    ref = args.ref.resolve()
    others = ["ld.bfd"] + ([args.bald.resolve()] if args.bald else [])
    with tempfile.TemporaryDirectory() as tmp, chdir(tmp):
        start = assemble("start", """
            .globl _start,value,add
            _start: call calculate; mov %eax,%edi; mov $60,%eax; syscall
            add: lea 1(%rdi),%eax; ret
            .data
            value: .long 40
        """)
        cpp()
        rust()
        for name in ["dispatch", "callback"]:
            exercise(ref, others, start, name)
        properties(ref, others, "gcc")
        if shutil.which("clang"):
            properties(ref, others, "clang")
    print("Static PIE compiler properties, C++ virtual dispatch and Rust function pointers passed")


if __name__ == "__main__":
    main()
