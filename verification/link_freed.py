"""Prove the vacated byte windows of a real x86-64 replace-link with FreedExample."""
import argparse
import os
from pathlib import Path
import re
import subprocess
import tempfile

from link_history import History, assemble, require, static_image, symbols


def stored(elf, address, size, flags):
    # A memory-only tail could give us zeros without a write to the file.
    loads = [p for p in elf.segments if p["type"] == 1 and p["vaddr"] <= address
             and address + size <= p["vaddr"] + p["filesz"]]
    require(len(loads) == 1 and loads[0]["flags"] == flags, f"no file bytes at {address:#x}")
    start = loads[0]["offset"] + address - loads[0]["vaddr"]
    return elf.data[start:start + size]


def windows(elf, old):
    return stored(elf, old["func"] - 1, 3, 5) + stored(elf, old["first"] - 1, 6, 6)


def capture(work, linker):
    history = History(work, linker, None, prefix=("start.o",))
    # Keep an unwind table so that the moving path can run. A one-byte
    # function has no room for a jump. Neither neighbour belongs to it.
    assemble(work, "start", """
.text
.globl _start
_start:
.cfi_startproc
mov $60,%eax
xor %edi,%edi
syscall
.cfi_endproc
ret
.data
.byte 0x77
""")
    assemble(work, "end", """
.text
.globl guard
guard: ret
.data
.globl sentinel
sentinel: .byte 0x55
""")
    for size in (1, 256):
        assemble(work, "change", f"""
.text
.globl func
.type func,@function
func:
.fill {size-1},1,0x90
ret
.size func,.-func
.data
.globl first
first: .fill {size},1,0xa1
.section .data.second,"aw"
.globl second
second: .fill {size+2},1,0xb2
""")
        run = history.invoke(("change.o", "end.o"), True)
        require(run.returncode == 0, run.stderr)
        route = r"bald:\s+write:" if size == 1 else r"bald: replace-link:"
        require(re.search(route, run.stderr), run.stderr)
        subprocess.run([history.out], check=True, timeout=10)
        elf, _, _ = static_image(history.out, None)
        current = {name: s["value"] for name, s in symbols(elf).items()}
        require(stored(elf, current["func"], size, 5) == b"\x90" * (size - 1) + b"\xc3", "function")
        require(stored(elf, current["first"], size, 6) == b"\xa1" * size, "first section")
        require(stored(elf, current["second"], size + 2, 6) == b"\xb2" * (size + 2), "second section")
        if size == 1:
            old = current
            require(old["guard"] == old["func"] + 1 and old["second"] == old["first"] + 1
                    and old["sentinel"] == old["second"] + 3, "expected adjacent pieces")
            before = windows(elf, old)
        else:
            require(all(old[n] != current[n] for n in ("func", "first", "second")), "expected moves")
            require(all(old[n] == current[n] for n in ("guard", "sentinel")), "neighbours moved")
            return before, windows(elf, old)


def prove(root, before, actual):
    src = Path(__file__).resolve().parent
    env = dict(os.environ, LEAN_PATH=str(root))
    lean = ["lean", "-DwarningAsError=true"]
    for name in ("PatchedLink", "ReplacedLink", "Blit", "AnyOrder", "RightWrites", "FreedWrites", "FreedLoop", "FreedExample"):
        folder = src if name in ("PatchedLink", "ReplacedLink") else src / "aeneas"
        subprocess.run([*lean, "-o", root / f"{name}.olean", f"{name}.lean"], env=env, cwd=folder, check=True)

    # Lean sees the bytes from disk. A damaged sample must actually violate
    # Did, including a change on either side of either half-open window.
    proof = f"""import FreedExample
open FreedExample
example : before = {list(before)} := by decide
example : ReplacedLink.Did layout gone [] (before[·]?) (({list(actual)} : List UInt8)[·]?) :=
  (exact_windows _).mpr (by decide)
"""
    controls = [before, actual[:-1], actual + bytes(1)]
    for i in range(len(actual)):
        corrupt = bytearray(actual)
        corrupt[i] ^= 1
        controls.append(corrupt)
    for data in controls:
        proof += f"""example : ¬ReplacedLink.Did layout gone [] (before[·]?) (({list(data)} : List UInt8)[·]?) :=
  mt (exact_windows _).mp (by decide)
"""
    subprocess.run([*lean, "--stdin"], input=proof, text=True, env=env, check=True)
    print(f"Verified replace-link {before.hex()} -> {actual.hex()} and {len(controls)} negative controls")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linker", type=Path, required=True)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="freed-") as folder:
        root = Path(folder)
        prove(root, *capture(root / "work", args.linker.resolve()))


if __name__ == "__main__":
    main()
