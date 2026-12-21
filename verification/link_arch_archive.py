"""Cross-object instruction relocations after archive search and extraction."""

from pathlib import Path
import shutil

from link_arch_tools import assemble, compare, damage, reference, reject
from link_reference_tools import require, run


def archives(args):
    for target, machine, flags, entry, jump, answer in [
        ("aarch64", 183, [], "bl relay\nmov x8,#93\nsvc #0", "b leaf", "mov w0,#42"),
        ("riscv64", 243, ["-march=rv64i", "-mabi=lp64"],
         "call relay\nli a7,93\necall", "tail leaf", "li a0,42"),
    ]:
        qemu = shutil.which("qemu-" + target)

        def obj(name, source):
            return assemble(args.clang, target, target + "-" + name, source, *flags)

        start = obj("entry", ".globl _start\n_start: " + entry)
        relay = obj("forwarding-function", ".globl relay\nrelay: " + jump)
        leaf = obj("lib", ".globl leaf\nleaf: " + answer + "\nret")
        extra = obj("extra", ".globl unused\nunused: ret")
        left, right, full, thin, whole, mixed = [
            target + "-" + s + ".a" for s in ["left", "right", "full", "thin", "whole", "mixed"]]
        run("ar", "rcs", left, extra, leaf)
        run("ar", "rcs", right, relay)
        run("ar", "rcs", full, extra, leaf, relay, start)
        run("ar", "rcsT", thin, extra, leaf, relay, start)
        run("ar", "rcS", whole, extra, leaf, relay, start)
        for name, inputs in [
            ("library", [start, full]),
            ("standalone", [full]),
            ("thin", [thin]),
            ("group", [start, "--start-group", left, right, "--end-group"]),
            ("whole", ["--whole-archive", whole, "--no-whole-archive"]),
            ("gc", ["--gc-sections", "--whole-archive", whole]),
        ]:
            path = target + "-" + name
            image, sym = reference(args.ref, path, machine, inputs)
            require(("unused" in sym) == (name == "whole"), "archive member selection")
            damage(args.ref, inputs, image, sym["relay"])
            compare(args, qemu, path, inputs, 42)

        routine = obj("custom", '.section .routine.fast,"ax"\n.globl relay\nrelay: ' + answer + "\nret")
        custom = target + "-custom.a"
        run("ar", "rcs", custom, routine)
        Path("code.ld").write_text("""SECTIONS {
          . = 0x440000;
          .code : { *(.text) . = ALIGN(64); *(.routine.*) }
        }""")
        args_ld = ["--gc-sections", "-T", "code.ld", start, custom]
        path = target + "-scripted"
        _, sym = reference(args.ref, path, machine, args_ld)
        require(sym["relay"] == 0x440040, "custom archive input lost its position")
        compare(args, qemu, path, args_ld, 42)

        reject(args.ref, "unresolved", "--archive-mode=gnu", start, left, right)
        reference(args.ref, target + "-gnu", machine,
                  ["--archive-mode=gnu", start, "--start-group", left, right, "--end-group"])
        for library in [full, thin]:
            bad = bytearray(Path(library).read_bytes())
            bad[75] ^= 1  # Last byte of the first big-endian member offset.
            Path("stale.a").write_bytes(bad)
            reject(args.ref, "archive index mismatch", start, "stale.a")
        other = assemble(args.clang, "x86_64", "foreign", ".globl skipped\nskipped: ret")
        run("ar", "rcs", mixed, leaf, relay, other)
        reject(args.ref, "unexpected ELF format or machine", start, mixed)
    print("Architecture archive, thin member, group, GC and index checks passed")
