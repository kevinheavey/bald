"""Cross-object instruction relocations after archive search and extraction."""

from pathlib import Path
import shutil

from link_arch_audit import stripped
from link_arch_tools import assemble, compare, damage, execute, reference, reject
from link_reference_tools import require, run


def scripted_archive(args, qemu, target, machine, start, custom):
    script = Path("code.ld")
    source = """SECTIONS {
      . = 0x440000;
      .code : { *(.text) . = ALIGN(64); *(.routine.*) }
    }"""
    script.write_text(source)
    inputs = ["--gc-sections", "-T", script, start, custom]
    name = target + "-scripted"
    _, sym = reference(args.ref, name, machine, inputs)
    require(sym["relay"] == 0x440040, "custom archive input lost its position")
    images = [name]
    for tool, suffix in [(args.bald, ".bald"), (args.lld, ".lld")]:
        if tool:
            run(tool, "-static", "-o", name + suffix, *inputs)
            images.append(name + suffix)

    checks = []
    for image in images:
        if qemu:
            execute(qemu, image, 42)
        bare = Path(image + ".stripped")
        bare.write_bytes(stripped(Path(image).read_bytes()))
        checks.extend([("--audit", image), ("--audit-stripped", bare)])
    for flag, image in checks:
        run(args.ref, flag, image, *inputs)

    # Keep every image intact. The first change moves only the archive
    # member, so validating the entry point alone would miss it.
    for changed in [source.replace("ALIGN(64)", "ALIGN(128)"),
                    source.replace("0x440000", "0x450000")]:
        script.write_text(changed)
        for flag, image in checks:
            run(args.ref, flag, image, *inputs, failure="load map")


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
            ("mixed-group", ["--start-group", left, start, right, "--end-group"]),
            ("mixed-whole", ["--start-group", left, "--whole-archive", right, "--no-whole-archive",
                             start, "--end-group"]),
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
        scripted_archive(args, qemu, target, machine, start, custom)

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
