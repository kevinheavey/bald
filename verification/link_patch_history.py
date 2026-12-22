"""Change instructions on both sides of relocated operands, then undo them."""
from pathlib import Path
import struct
import subprocess

from link_patch_forecast import step
from lean_replay import lean_command
from link_history import Elf, History, Trace, caller, provider, require, section


def toggle(work, n):
    # Use the other x86-64 mov direction and swap the register fields.
    # Keep the executable behavior, sizes, relocations and their offsets.
    path = work / f"caller{n}.o"
    raw = bytearray(path.read_bytes())
    start = section(Elf(raw), ".text")["offset"]
    for off, old, new in ((5, "4889c1", "488bc8"), (14, "4889c3", "488bd8")):
        pos = start + off
        require(raw[pos:pos+3] == bytes.fromhex(old), "unexpected caller instruction")
        raw[pos:pos+3] = bytes.fromhex(new)
    path.write_bytes(raw)


def exercise(h):
    w = h.work
    provider(w, "left", "weak", 7)
    provider(w, "right", None, 9)
    h.step("caller seed", 7, weak=True, routes=("full",))
    counts = []
    for i in range(2):
        toggle(w, i)
        counts.append(step(h, f"edit caller {i}", 7, weak=True, routes=("patch",)))
    provider(w, "left", "weak", 11)
    counts.append(step(h, "change provider", 11, weak=True, routes=("patch",)))
    for i in range(2):
        caller(w, i, "target")
        counts.append(step(h, f"restore caller {i}", 11, weak=True, routes=("patch",)))
    for i in range(2):
        toggle(w, i)
    provider(w, "left", "weak", 13)
    counts.append(step(h, "both callers and provider", 13, weak=True, routes=("patch",)))
    for i in range(2):
        caller(w, i, "target")
    provider(w, "left", "weak", 11)
    counts.append(step(h, "restore all three", 11, weak=True, routes=("patch",)))
    require(all(counts), "missed a changed caller or provider")
    require(not step(h, "unchanged after restore", 11, weak=True, routes=("null",)), "missed null hit")
    return sum(counts)


def controls(links):
    first = None
    for i in (1, 2, 4, 5):
        snap = Path(links[i].split()[3])
        path = snap / "obs-patch-plan"
        plan = path.read_bytes()
        size, count, base, length, windows = struct.unpack_from("<QQQQQ", plan)
        prior = Path(links[i-1].split()[1]).read_bytes()
        after = (snap / "out").read_bytes()
        require(len(prior) == len(after) == size and count == 1 and windows == 3,
                "expected three protected relocations in one window patch")
        require(len(plan) == 40 + length + 16*windows, "truncated caller patch")
        intervals = list(struct.iter_unpack("<QQ", plan[40+length:]))
        require(intervals == [(1, 5), (10, 14), (20, 24)], "wrong caller protection")
        for start, stop in intervals:
            prev = prior[base+start:base+stop]
            require(prev == after[base+start:base+stop] and prev != plan[40+start:40+stop],
                    "expected genuinely relocated fields retained across instruction edits")
        if first is None:
            first = path, plan, 40 + length
    path, plan, offset = first
    try:
        for begin, end, reason in ((5, 1, "invalid protected windows"),
                                   (2, 5, "observed bytes do not implement current source"),
                                   (1, 7, "observed bytes do not implement current source")):
            damaged = bytearray(plan)
            struct.pack_into("<QQ", damaged, offset, begin, end)
            path.write_bytes(damaged)
            run = subprocess.run(lean_command("LinkObservedReplay"), text=True, capture_output=True,
                                 input="\n".join(links[:2]) + "\n")
            require(run.returncode > 0 and reason in run.stderr and
                    "published bytes differ" not in run.stderr, f"window {begin}..{end}: {run}")
    finally:
        path.write_bytes(plan)
    print("Checked 12 protected fields and rejected three altered windows before publication comparison.",
          flush=True)


def windows(root, linker, observed, compare):
    ordinary = Trace(root / "caller-images")
    exercise(History(root / "caller-reference", linker, ordinary))
    baseline = root / "caller-manifest"
    baseline.write_text("\n".join(ordinary.links) + "\n")
    count = exercise(observed)
    print(f"Predicted {count} hashed caller and provider writes and one null hit, rejected ten cache controls.", flush=True)
    compare(observed.trace.links, baseline)
    controls(observed.trace.links)
    return observed.trace.links
