"""Compare incremental PLT calls with fresh Lean PIEs across caller and provider edits."""

import argparse
from contextlib import chdir
from pathlib import Path
import tempfile

from dyn_incremental import assemble, link
from link_dynamic import binding_flags, execute
from link_reference_tools import compare_file, require, run


def library(work, reference, delta):
    assemble(work, "math.o", f"""
.text
.globl inc,twice,unused
.type inc,@function
.type twice,@function
.type unused,@function
inc: lea {delta}(%rdi),%eax
ret
.size inc,.-inc
twice: lea (%rdi,%rdi),%eax
ret
.size twice,.-twice
unused: mov $-1,%eax
ret
.size unused,.-unused
.section .note.GNU-stack,"",@progbits
""")
    script = work / "math.map"
    script.write_text("MATH_1 { global: *; };\n")
    run(reference, "-o", work / "next.so", "-shared", "-soname", "libmath.so",
        f"--version-script={script}", work / "math.o")
    (work / "next.so").replace(work / "libmath.so")


def caller(work, seed, names):
    calls = "".join(f"call {name}@PLT\nmov %eax,%edi\n" for name in names)
    assemble(work, "main.o", f"""
.text
.globl _start
.type _start,@function
_start:
.cfi_startproc
mov ${seed},%edi
{calls}mov $60,%eax
syscall
call unused@PLT
.cfi_endproc
.size _start,.-_start
.section .note.GNU-stack,"",@progbits
""")


def history(work, reference):
    original = ("inc", "twice", "inc")
    redirected = ("twice", "inc", "twice")
    # The unreachable call after exit distinguishes eager binding from
    # a lazy slot. Switch modes twice without changing either input file.
    cases = [
        ("full", 3, original, 5, "lazy"),
        ("null", 3, original, 5, "lazy"),
        ("patch", 7, original, 5, "lazy"),
        ("replace", 7, redirected, 5, "lazy"),
        ("replace", 7, ("inc", "inc", "twice"), 5, "lazy"),
        ("replace", 7, ("inc",), 5, "lazy"),
        ("full", 7, ("twice", "twice"), 5, "lazy"),
        ("full", 7, original, 5, "lazy"),
        # Only code inside the library changes, which no clean link reads.
        ("null", 7, original, 8, "lazy"),
        ("null", 7, original, 5, "lazy"),
        ("patch", 3, original, 5, "lazy"),
        ("full", 3, original, 5, "now"),
        ("null", 3, original, 5, "now"),
        ("patch", 7, original, 5, "now"),
        ("replace", 7, redirected, 5, "now"),
        ("replace", 7, original, 5, "now"),
        ("full", 7, original, 5, "lazy"),
    ]
    previous = None
    for i, (expected, seed, names, delta, mode) in enumerate(cases):
        flags = ["-z", mode, "-pie", "--dynamic-linker", "/lib64/ld-linux-x86-64.so.2"]
        args = [*flags, work / "main.o", work / "libmath.so"]
        if previous is None or previous[2] != delta:
            library(work, reference, delta)
        if previous is None or previous[:2] != (seed, names):
            caller(work, seed, names)
        cold = f"{i}.cold"
        run(reference, "-o", work / cold, *args)
        compare_file(reference, work / cold, *args)
        if expected == "replace":
            # Only the relocation targets changed. A completely valid old
            # executable still has the wrong binding for the new caller.
            compare_file(reference, work / "warm", *args, failure="differs")
        route, log = link(work, True, ["libmath.so"], flags=flags)
        require(route == expected, f"PIE/{i}: expected {expected}, got {route}\n{log}")
        compare_file(reference, work / "warm", *args)
        value = seed
        for name in names:
            value = value + delta if name == "inc" else 2 * value
        with chdir(work):
            for image in ("warm", cold):
                bits, bits1 = binding_flags(image)
                now = mode == "now"
                require(bool(bits & 8) == now and bool(bits1 & 1) == now, (i, image, mode, bits, bits1))
                execute(image, value, trace=mode if names == original else None)
        previous = seed, names, delta
    print(f"Checked {len(cases)} warm/Lean PIE revisions and {6*len(cases)} executions")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reference", type=Path)
    parser.add_argument("--linker", required=True, type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as root:
        work = Path(root).resolve()
        (work / "ld.lld").symlink_to(args.linker.resolve(strict=True))
        history(work, args.reference.resolve(strict=True))


if __name__ == "__main__":
    main()
