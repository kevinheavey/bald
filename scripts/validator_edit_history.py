"""Check incremental routes and replay R_X86_64_64 edits on a retained static image."""

from collections import Counter
import os
from pathlib import Path
import re
import subprocess
import tempfile

from elf_facts import Elf
from static_elf_verification import assemble, require, section


# Return the low and high bytes of the displacement folded together. Even
# non-canonical results from extreme addends are integers, never dereferenced.
START = """
.text
.globl _start
_start:
    mov field(%rip), %rdi
    lea left(%rip), %rax
    sub %rax, %rdi
    mov %rdi, %rax
    shr $56, %rax
    xor %eax, %edi
    mov $60, %eax
    syscall
.section .rodata,"a",@progbits
.globl left,right
left:  .quad 0
right: .quad 0
"""

# The first retarget preserves the value. Subsequent edits must still use
# the new binding. Finish by revisiting the original input and image.
EDITS = [
    ("left", 0), ("left", 1), ("right", -7), ("right", 3), ("left", 3),
    ("left", (1 << 63) - 1), ("right", -(1 << 63)), ("left", -1),
    ("right", 0), ("left", 0),
]
OBJECTS = ["start.o", "field.o"]


def history_args(work):
    path = work / "history.tsv"
    return ["--history", path] if path.exists() else []


def remember(work, image, inputs):
    """Keep the exact operands and image after a successful stage.

    An incremental publication may patch the original inode in place.
    The validator rechecks every saved stage before relying on retired rows.
    The caller owns the temporary directory containing this history.
    """
    stage = Path(tempfile.mkdtemp(dir=work))
    (stage / "image").write_bytes(image)
    paths = [stage / "image"]
    for name, data in inputs:
        (stage / name).write_bytes(data)
        paths.append(stage / name)
    with (work / "history.tsv").open("a") as out:
        print(*(p.relative_to(work) for p in paths), sep="\t", file=out)


def link(work, command, env, route):
    run = subprocess.run(command, cwd=work, env=env, capture_output=True, text=True, timeout=30)
    observed = re.findall(r"^bald:\s+(startup|null-link|patch-link|replace-link):", run.stderr, re.M)
    expected = "startup" if route == "full" else f"{route}-link"
    require(run.returncode == 0 and observed == [expected], f"{work.name}: expected {expected}\n{run.stderr}")
    return run.stdout


def validate(work, validator, image, reason=None):
    result = subprocess.run([validator, "--reserved", image, *OBJECTS], cwd=work,
                            capture_output=True, text=True, timeout=30)
    if reason:
        ok = result.returncode == 1 and result.stderr.startswith("contradiction:") and reason in result.stderr
    else:
        ok = result.returncode == 0 and result.stdout.startswith("verified 3 contributions, 3 relocation fields,")
    require(ok, f"{image}: expected {reason or 'verified image'}, got {result.stdout}{result.stderr}")


def field_history(linker: Path, validator: Path, work: Path) -> Counter:
    # GNU mode with the binding proof enabled admits scalar route changes.
    driver = work / "ld.bfd"
    driver.symlink_to(linker)
    command = [driver, "-z", "rewrite-endbr", "--incremental", "--no-fork", "--stats",
               "--threads=1", "-static", "--build-id=none", "-e", "_start", *OBJECTS]
    counts = Counter()

    def build(image, route):
        # Keep identical reserved layouts. Disable caching for each fresh link.
        if image == "fresh":
            (work / image).unlink(missing_ok=True)
        env = dict(os.environ, BALD_CACHE="0" if image == "fresh" else str(work / "cache"))
        link(work, [*command, "-o", image], env, route)
        validate(work, validator, image)
        return (work / image).read_bytes()

    (work / "start.o").write_bytes(assemble(work, START))
    for step, (target, addend) in enumerate(EDITS):
        expr = f"{target}{addend:+d}"
        source = f".data\n.globl field,left,right\n.byte 0xa5\nfield: .quad {expr}\n.byte 0x5a\n"
        data = assemble(work, source)
        (work / "field.o").write_bytes(data)
        obj = Elf(data)
        (offset, kind, symbol, actual), = obj.relocations(section(obj, ".rela.data"))
        name = obj.symbols(section(obj, ".symtab"))[symbol]["name"]
        require((offset, kind, name, actual) == (1, 1, target, addend), f"expected .quad {expr} at byte 1")

        current = build("out", "patch" if step else "full")
        require(current == build("fresh", "full"), f"{expr}: incremental and fresh images differ")
        counts["field image pairs verified"] += 1
        if not step:
            initial = current
            elf = Elf(initial)
            at = section(elf, ".data")["offset"] + offset
            base = section(elf, ".rodata")["addr"]
            require(at % 8 == 1 and (initial[at - 1], initial[at + 8]) == (0xa5, 0x5a), "wrong field guards")

        delta = (addend + (8 if target == "right" else 0)) % (1 << 64)
        word = ((base + delta) % (1 << 64)).to_bytes(8, "little")
        require(current == initial[:at] + word + initial[at + 8:], f"{expr}: expected only the new absolute field")
        if step:
            counts["field patch"] += 1
            if previous == current:
                counts["field value preserved"] += 1
            else:
                stale = current[:at] + previous[at:at + 8] + current[at + 8:]
                (work / "stale").write_bytes(stale)
                validate(work, validator, "stale", "relocation type 1 at 0x1 ")
                counts["stale absolute field rejected"] += 1
        previous = current
        for image in ("out", "fresh"):
            status = subprocess.run([work / image], timeout=5).returncode
            require(status == ((delta ^ (delta >> 56)) & 255), f"{expr}: {image} exited {status}")

    require(build("out", "null") == initial, "repeated link changed the original image")
    counts["field null"] += 1
    for guard in (0, 9):
        damaged = bytearray(initial)
        damaged[at - 1 + guard] ^= 1
        (work / "damaged").write_bytes(damaged)
        validate(work, validator, "damaged", f"unrelocated byte at {guard:#x} ")
        counts["field neighbor rejected"] += 1
    return counts
