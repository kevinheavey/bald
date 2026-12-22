"""Replay multi-worker patches with relocated pointers inside large copies."""
import os
import re
from pathlib import Path
import struct
import subprocess

from lean_replay import lean_command
from link_parallel_commit import completions
from link_history import Elf, assemble, install, mapped, require, symbols
import link_patch_cache

COUNT = 32
SIDE = (1 << 16) + 1
LENGTH = 2 * SIDE + 8
# A two-input link defers its worker pool past the fast path. Give
# each contribution and each target a separate, live object.
INPUTS = ["entry.o", *(f"target{i}.o" for i in range(COUNT)), *(f"item{i}.o" for i in range(COUNT))]


def values(revision, i):
    return (1 + (i + 3*revision) % 113, 129 + (3*i + revision) % 117)


def generate(work, revision, extra=()):
    entry = []
    words = []
    for i in range(COUNT):
        lo, hi = values(revision, i)
        words.append((hi << 16) | (lo << 8) | (73 + i))
        entry.append(f"""
            lea item{i}(%rip),%r8
            call *{SIDE}(%r8)
            movzbl (%r8),%ecx
            shl $8,%ecx
            or %ecx,%eax
            movzbl {LENGTH-1}(%r8),%ecx
            shl $16,%ecx
            or %ecx,%eax
            push %rax
        """)
        if not (work / f"target{i}.o").exists():
            assemble(work, f"target{i}", f"""
                .text
                .globl target{i}
                .type target{i},@function
                target{i}:
                .cfi_startproc
                mov ${73+i},%eax
                ret
                .cfi_endproc
                .size target{i},.-target{i}
            """)
        assemble(work, f"item{i}", f"""
            .section .data.item{i},"aw",@progbits
            .globl item{i}
            item{i}:
            .fill {SIDE},1,{lo}
            .quad target{i}
            .fill {SIDE},1,{hi}
        """)
    for code, word in extra:
        entry.append(code)
        words.append(word)
    if not (work / "entry.o").exists():
        assemble(work, "entry", f"""
            .text
            .globl _start
            _start:
            {"".join(entry)}
            mov $1,%edi
            mov $1,%eax
            mov %rsp,%rsi
            mov ${8*len(words)},%edx
            syscall
            xor %edi,%edi
            mov $60,%eax
            syscall
        """)
    return struct.pack(f"<{len(words)}Q", *reversed(words))


def link(work, threads, *, fresh=False, inputs=INPUTS):
    mode = "--no-incremental" if fresh else "--incremental"
    name = "fresh" if fresh else "out"
    env = dict(os.environ, BALD_CACHE="0" if fresh else str(work / "cache"),
               BALD_INTERNAL_REPLACE_SPACING="0", DEBUGINFOD_URLS="")
    args = [work / "ld.lld", "--no-fork", f"--threads={threads}", "--stats", "-static",
            "--eh-frame-hdr", mode, "--build-id=none", "-e", "_start", "-o", name, *inputs]
    result = subprocess.run(args, cwd=work, env=env, capture_output=True, text=True, timeout=60)
    require(result.returncode == 0, result.stderr)
    return result.stderr


def audit(path, revision, expected):
    image = Elf(path.read_bytes())
    syms = symbols(image)
    for i in range(COUNT):
        lo, hi = values(revision, i)
        target = struct.pack("<Q", syms[f"target{i}"]["value"])
        section = mapped(image, syms[f"item{i}"]["value"], LENGTH, 6)
        require(section == bytes([lo])*SIDE + target + bytes([hi])*SIDE, f"stale item {i} in {path}")
    if not os.access(path, os.X_OK):
        path.chmod(0o700)
    result = subprocess.run([path], capture_output=True, timeout=10)
    require(result.returncode == 0 and result.stdout == expected, f"{path}: incorrect call results")


def inspect(work, before, revision):
    plan = (work / "obs-patch-plan").read_bytes()
    size, count = struct.unpack_from("<QQ", plan)
    require(size == len(before) and count == COUNT, "wrong window extent or count")
    elf = Elf(before)
    syms = symbols(elf)
    inputs = {}
    for i in range(COUNT):
        addr = syms[f"item{i}"]["value"]
        load, = (p for p in elf.segments if p["type"] == 1 and p["vaddr"] <= addr
                 and addr + LENGTH <= p["vaddr"] + p["filesz"])
        lo, hi = values(revision, i)
        at = load["offset"] + addr - load["vaddr"]
        target = struct.pack("<Q", syms[f"target{i}"]["value"])
        require(before[at+SIDE:at+SIDE+8] == target, "unrelocated predecessor")
        inputs[at] = bytes([lo])*SIDE + bytes(8) + bytes([hi])*SIDE
    pos = 16
    for _ in range(count):
        at, length, protected = struct.unpack_from("<QQQ", plan, pos)
        pos += 24
        require(length == LENGTH and protected == 1 and at in inputs, "wrong window shape")
        require(plan[pos:pos+length] == inputs.pop(at), "wrong raw section data")
        pos += length
        require(struct.unpack_from("<QQ", plan, pos) == (SIDE, SIDE+8), "wrong relocation window")
        pos += 16
    require(pos == len(plan) and not inputs, "incomplete plan")
    return plan


def replay(work, plan, failure=None, *, branch=()):
    result = subprocess.run([*lean_command("LinkParallelReplay"), work / "previous",
                             work / "obs-patch-before", plan, work / "out", *branch],
                            capture_output=True, text=True, timeout=120)
    if failure is None:
        require(result.returncode == 0, result.stderr)
    else:
        require(result.returncode > 0 and failure in result.stderr, f"expected {failure}: {result}")


def controls(work, plan, previous, forecast):
    damaged = work / "damaged"
    replay(work, work / "obs-patch-plan", "different parallel decision", branch=("4", "false"))
    # This byte is under the protected pointer. It cannot change the
    # output, but the predicted raw operation must still reject it.
    hidden = bytearray(plan)
    hidden[16+24+SIDE] ^= 1
    damaged.write_bytes(hidden)
    replay(work, damaged)
    replay(work, damaged, "different window queue", branch=("4", "true", forecast))
    overlap = bytearray(plan)
    # Two destination slices now alias, even though each fits the file.
    struct.pack_into("<Q", overlap, 16 + 24 + LENGTH + 16, struct.unpack_from("<Q", plan, 16)[0])
    damaged.write_bytes(overlap)
    replay(work, damaged, "unsafe window schedule")
    # A valid but incomplete hole would overwrite the relocated operand.
    shifted = bytearray(plan)
    struct.pack_into("<Q", shifted, 16 + 24 + LENGTH, SIDE + 3)
    damaged.write_bytes(shifted)
    replay(work, damaged, "parallel publication differs")
    # Even an untouched header byte must come from the last publication.
    try:
        changed = bytearray(previous)
        changed[1] ^= 1
        (work / "previous").write_bytes(changed)
        replay(work, work / "obs-patch-plan", "wrong in-place predecessor")
        (work / "obs-patch-before").write_bytes(changed)
        replay(work, work / "obs-patch-plan", "parallel publication differs")
    finally:
        (work / "previous").write_bytes(previous)
        (work / "obs-patch-before").write_bytes(previous)


def predict(root):
    before = root / "ordinary-1"
    old = before / "out"
    for name in ("ordinary-4", "observed-1", "observed-4"):
        require(old.read_bytes() == (root / name / "out").read_bytes(), "different predecessors")
        for file in INPUTS:
            require((before / file).read_bytes() == (root / name / file).read_bytes(),
                    ("different original object", name, file))
    cache = link_patch_cache.prepare(root, before, INPUTS)
    subprocess.run([*lean_command("LinkPatchBulk"), *cache, old, before, root, root / "predicted",
                    root / "forecast", *INPUTS], check=True, timeout=900)
    return cache


def step(root, threads, linker, observer, revision, expected, first):
    ordinary, observed = (root / f"{kind}-{threads}" for kind in ("ordinary", "observed"))
    for work, program in ((ordinary, linker), (observed, observer)):
        if first:
            work.mkdir()
            (work / "ld.lld").symlink_to(program)
        for name in INPUTS:
            install(work / name, (root / name).read_bytes())
    link(ordinary, threads, fresh=True)
    audit(ordinary / "fresh", revision, expected)
    if not first:
        previous = (ordinary / "out").read_bytes()
        require((observed / "out").read_bytes() == previous, "different predecessors")
        (observed / "previous").write_bytes(previous)
    for path in observed.glob("obs-patch-*"):
        path.unlink()
    for work in (ordinary, observed):
        log = link(work, threads)
        want = r"bald:\s+write:" if first else r"bald: patch-link:"
        require(re.search(want, log), log)
        audit(work / "out", revision, expected)
    require((observed / "out").read_bytes() == (ordinary / "out").read_bytes(),
            "observer changed the incremental executable")
    records = [s for s in log.splitlines() if s.startswith("BALD_WINDOWS ")]
    want = f"BALD_WINDOWS {str(threads > 1).lower()} true {COUNT}"
    require(records == ([] if first else [want]), f"unexpected window branch: {records}")
    if not first:
        plan = inspect(observed, previous, revision)
        require((root / "predicted").read_bytes() == (ordinary / "out").read_bytes(),
                "different predicted patch")
        replay(observed, observed / "obs-patch-plan",
               branch=(str(threads), records[0].split()[1], root / "forecast"))
        if threads > 1 and revision == 1:
            controls(observed, plan, previous, root / "forecast")


def parallel(root, linker, observer):
    root.mkdir()
    for index, revision in enumerate((0, 1, 0)):
        expected = generate(root, revision)
        if index:
            cache = predict(root)
        for threads in (1, 4):
            step(root, threads, linker, observer, revision, expected, index == 0)
            if index:
                for kind in ("ordinary", "observed"):
                    changed = link_patch_cache.compare(cache, root / f"{kind}-{threads}")
                    require(changed == COUNT, "wrong number of updated section blobs")
        path = root / f"reference-{index}"
        subprocess.run([*lean_command("LinkReferenceMain"), "-o", path, *INPUTS],
                       cwd=root, check=True)
        audit(path, revision, expected)
        if index == 0:
            seed = root / "seed"
            seed.mkdir()
            for name in ["out", *INPUTS]:
                install(seed / name, (root / "ordinary-1" / name).read_bytes())
        elif index == 1:
            completions(root, linker, observer, INPUTS)
    print(f"Predicted serial and parallel edits and undo across {COUNT} copies, "
          f"{2*SIDE*COUNT} copied bytes per edit, six rejected controls", flush=True)
