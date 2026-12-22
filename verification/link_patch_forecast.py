"""Predict edits independently and cross-check the cache before either Bald invocation."""
from pathlib import Path
import struct
import subprocess

from lean_replay import lean_command
from link_history import Elf, require, section, symbols
import link_patch_cache


def expand(plan, limit):
    """Expand validated windows independently of the Lean selector."""
    size, count = struct.unpack_from("<QQ", plan)
    require(size == limit, "unexpected pre-store size")
    pos = 16
    for _ in range(count):
        base, n, holes = struct.unpack_from("<3Q", plan, pos)
        pos += 24
        source = plan[pos:pos+n]
        require(len(source) == n and base+n <= size, "bad source or destination")
        pos += n
        cursor = 0
        for _ in range(holes):
            start, end = struct.unpack_from("<QQ", plan, pos)
            pos += 16
            require(cursor <= start <= end <= n, "bad protected interval")
            if cursor < start:
                yield base+cursor, source[cursor:start]
            cursor = end
        if cursor < n:
            yield base+cursor, source[cursor:]
    require(pos == len(plan), "extra bytes in predicted plan")


def forecast(h, args, previous, before, *, cache=(), failure=None):
    result = h.work / "predicted"
    result.unlink(missing_ok=True)
    mode = "hashed" if h.incremental_layout else "output"
    cmd = [*lean_command("LinkPatchForecast"), *cache, mode, previous, before, h.work, result, *h.prefix, *args]
    run = subprocess.run(cmd, capture_output=True, text=True, timeout=60)
    if failure:
        require(run.returncode > 0 and failure in run.stderr and not result.exists(),
                f"expected refusal for {failure}, got {run}")
        return
    require(run.returncode == 0, run.stderr)
    writes = []
    for row in run.stdout.splitlines():
        pos, *data = map(int, row.split())
        require(data, "empty predicted write")
        writes.append((pos, bytes(data)))
    return result.read_bytes(), writes


def step(h, label, value, args=("left.o", "right.o"), **kwargs):
    before = Path(h.trace.links[-1].split()[3])
    previous = h.out.read_bytes()
    require(previous == (before / "out").read_bytes(), "prediction has the wrong predecessor")
    cache = link_patch_cache.prepare(h.work, before, [*h.prefix, *args])
    first = len(h.trace.links) == 1
    if first:
        def reject(options, reason):
            forecast(h, args, h.out, before, cache=options, failure=reason)

        link_patch_cache.controls(cache, h.work, reject)
    predicted, writes = forecast(h, args, h.out, before, cache=cache)
    h.step(label, value, args, **kwargs)
    require(h.out.read_bytes() == predicted, f"{label}: prediction differs from actual output")
    changed = link_patch_cache.compare(cache, h.work)
    if first:
        link_patch_cache.wrong_successor(cache, h.work)
    require(bool(changed) == bool(h.incremental_layout and writes), f"{label}: unexpected hash refresh")
    snapshot = Path(h.trace.links[-1].split()[3])
    if (snapshot / "observed").exists():
        if h.trace.links[-1].split()[0] == "null":
            require(not writes and previous == predicted, "nonempty plan for a null edit")
        else:
            have = list(expand((snapshot / "obs-patch-plan").read_bytes(), len(previous)))
            require(writes == have, f"{label}: predicted stores differ from validated stores")
    return len(writes)


def controls(h, args):
    """Exercise the refusal path before the first edit to the data object."""
    before = Path(h.trace.links[-1].split()[3])
    failure = "incompatible retained relocation or literal"
    forecast(h, args, h.out, h.work, failure=failure)
    elf = Elf(h.out.read_bytes())
    addr = symbols(elf)["many"]["value"]
    seg, = (p for p in elf.segments if p["type"] == 1
            and p["vaddr"] <= addr < p["vaddr"] + p["filesz"])
    damaged = h.work / "damaged"
    at = seg["offset"] + addr - seg["vaddr"]
    # The first relocation follows one literal byte. The object body
    # is intact, but its previously relocated value is now stale.
    raw = bytearray(h.out.read_bytes())
    raw[at+1] ^= 1
    damaged.write_bytes(raw)
    forecast(h, args, damaged, before, failure=failure)
    # The output comparison could repair this byte, but the old ELF
    # would no longer represent the supplied old input.
    raw = bytearray(h.out.read_bytes())
    raw[at] ^= 1
    damaged.write_bytes(raw)
    forecast(h, args, damaged, before, failure="observed bytes or load map")
    # Change the input byte protected by that same relocation.
    obj = h.work / "regions.o"
    original = obj.read_bytes()
    try:
        raw = bytearray(original)
        start = section(Elf(raw), ".data.many")["offset"]
        raw[start+1] ^= 1
        obj.write_bytes(raw)
        forecast(h, args, h.out, before, failure="changed relocation window")
    finally:
        obj.write_bytes(original)
