"""Select on declarations and decode RELA payloads only upon extraction."""

from pathlib import Path
import struct

from link_reference_phdr import without_sections
from link_reference_sections import stripped
from link_reference_static import images
from link_reference_tools import assemble, at, named_sections, require, run, symbols


def check_lazy(ref, producers):
    start = assemble("lazy-start", """
        .global _start
        _start: call answer; mov %eax,%edi; mov $60,%eax; syscall
    """)
    good = assemble("lazy-good", ".global answer; answer: call helper; ret")
    helper = assemble("lazy-helper", ".global helper; helper: mov $42,%eax; ret")
    tail = assemble("lazy-tail", ".global last; last: ret")
    dormant = assemble("lazy-dormant", ".global unused; unused: call absent; ret")
    data = bytearray(Path(dormant).read_bytes())
    row, = named_sections(data, ".rela.text")
    pos, = struct.unpack_from("<Q", data, row+24)
    # Preserve all declarations, header extents and symbol indices.
    # Only the relocation type is outside the supported profile.
    struct.pack_into("<I", data, pos+8, 0x7fffffff)
    Path(dormant).write_bytes(data)
    for name, mode in (("ordinary", "rcs"), ("thin", "rcsT")):
        library = "lazy-" + name + ".a"
        run("ar", mode, library, dormant, helper, good)
        for case, inputs in [
            ("last", [start, library]),
            ("earlier", [start, "--start-group", library, "--end-group", tail]),
            ("gc", ["--gc-sections", start, library]),
        ]:
            for _, path in images(ref, producers, f"lazy-{name}-{case}", inputs, 42):
                table = symbols(path)
                require("unused" not in table and "absent" not in table, (name, case))
                require("answer" in table and "helper" in table, (name, case))
                if case != "earlier":
                    stripped(ref, path, inputs)
        for inputs in [
            ["-u", "unused", start, library],
            ["--gc-sections", start, "--whole-archive", library, "--no-whole-archive"],
            [start, dormant, library],
        ]:
            run(ref, "-o", "invalid-live", *inputs, failure="unsupported x86-64 relocation")
            require(not Path("invalid-live").exists(), "selected member escaped payload checks")

        # A stale entry for the unused member is still an error.
        index = bytearray(Path(library).read_bytes())
        size = int(index[56:66])
        index[index.index(b"unused\0", 68, 68+size)] ^= 1
        corrupt = Path("lazy-stale-" + name + ".a")
        corrupt.write_bytes(index)
        run(ref, "-o", "stale-index", start, corrupt, failure="index mismatch")
        require(not Path("stale-index").exists(), "stale archive index")
    print("Lazy relocation decoding, physical selection and complete archive index checks passed")
    check_gcc_archive(ref, producers)
    check_chain(ref, producers)


def check_gcc_archive(ref, producers):
    """Let GCC choose the division helper and supply its installed archive."""
    start = assemble("libgcc-start", """
        .globl _start
        _start: call quotient; mov %eax,%edi; mov $60,%eax; syscall
    """)
    run("gcc", "-O2", "-ffreestanding", "-fno-pie", "-ffunction-sections", "-fdata-sections",
        "-x", "c", "-c", "-o", "divide.o", "-", source="""
        typedef unsigned __int128 wide;
        static volatile wide numerator = ((wide)42 << 65) + 64;
        static volatile wide denominator = (wide)1 << 65;
        unsigned quotient(void) { return numerator / denominator; }
    """)
    library = Path(run("gcc", "-print-libgcc-file-name").strip()).resolve(strict=True)
    require("__udivti3" in run("nm", "-u", "divide.o"), "missing GCC division helper")
    inputs = ["--eh-frame-hdr", "--gc-sections", start, "divide.o", library]
    for _, path in images(ref, producers, "gcc-archive", inputs, 42):
        table = symbols(path)
        require("__udivti3" in table and "__modti3" not in table, "division helper selection")
        stripped(ref, path, inputs)
    print("Freestanding GCC 128-bit division with the installed libgcc archive passed")


def check_chain(ref, producers):
    # A missing name precedes all the resolvable requests. An early
    # extraction supplies a second name needed only at the end of the
    # chain. The archive's first provider for that name must stay lazy.
    start = assemble("chain-start", """
        .section .text.dropped,"ax",@progbits
        call no_provider
        .text
        .weak weak_hook
        .global _start
        _start:
            mov $weak_hook,%edi
            call step0
            add %eax,%edi
            mov $60,%eax
            syscall
    """)
    spare = assemble("chain-spare", """
        .globl extra, weak_hook
        extra: mov $3,%eax; ret
        weak_hook: ret
    """)
    steps = []
    for n in range(24):
        body = f"jmp step{n+1}" if n < 23 else "call extra; add $40,%eax; ret"
        if n == 7:
            body += "\n.globl extra\nextra: mov $2,%eax; ret"
        steps.append(assemble(f"chain-{n}", f".globl step{n}\nstep{n}: {body}"))
    run("ar", "rcs", "chain.a", spare, *reversed(steps))
    follow_chain(ref, producers, "archive-chain", ["--gc-sections", start, "chain.a"])
    got = assemble("chain-got", """
        .globl _start
        _start:
            mov step0@GOTPCREL(%rip),%r11
            call *%r11
            mov %eax,%edi
            mov $60,%eax
            syscall
    """)
    for mode, flags in (("slot", ["--no-relax"]), ("relax", [])):
        inputs = [*flags, "--gc-sections", got, "chain.a"]
        follow_chain(ref, producers, "archive-"+mode, inputs)


def follow_chain(ref, producers, case, inputs):
    for _, path in images(ref, producers, case, inputs, 42):
        table = symbols(path)
        require("extra" in table and "weak_hook" not in table, "spare member extracted")
        require(all(f"step{n}" in table for n in range(24)), "missing archive member")
        run(ref, "--audit-stripped", without_sections(path.read_bytes()), *inputs)
        # The final call points back into an already located member.
        # It cannot supply a new address, but its field still has to match.
        data = bytearray(path.read_bytes())
        pos = at(data, table["step23"][0])
        require(data[pos] == 0xe8, "expected a direct call")
        data[pos+1] ^= 1
        run(ref, "--audit-stripped", without_sections(data), *inputs, failure="uncaught exception")
