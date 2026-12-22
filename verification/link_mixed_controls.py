"""Damage the shape or order of a mixed commit without changing its executable."""
import struct

from link_history import require
from link_parallel_commit import replay


def reject(root, work, trial, threads, prior):
    def changed(file, data, message):
        path = work / file
        original = path.read_bytes()
        require(original != data, f"vacuous control for {file}")
        try:
            path.write_bytes(data)
            replay(root, work, trial, threads, prior, message, grouped=True)
        finally:
            path.write_bytes(original)

    labels = (work / "obs-patch-groups").read_text().splitlines()
    index, = (i for i, label in enumerate(labels) if label.startswith("g "))
    kind, base, end, count = labels[index].split()
    require(kind == "g" and count == "2", labels)

    def regroup(replacement, reason="different grouped operations"):
        damaged = labels[:index] + replacement + labels[index+1:]
        changed("obs-patch-groups", ("\n".join(damaged) + "\n").encode(), reason)

    regroup([f"w {base} {end} 2"])
    regroup([f"g {base} {int(end) + 1} 2"])
    regroup([f"g {base} {end} 1"], "invalid operation grouping")
    regroup([f"g {base} {end} 1", f"g {base} {end} 1"])

    # The two disjoint stores commute but the issued vector has a
    # definite order. Reversing just these runs must be caught.
    plan = (work / "obs-patch-plan").read_bytes()

    def advance(pos):
        size, holes = struct.unpack_from("<QQ", plan, pos + 8)
        return pos + 24 + size + 16 * holes

    pos = 16
    for _ in range(index):
        pos = advance(pos)
    middle = advance(pos)
    last = advance(middle)
    changed("obs-patch-plan", plan[:pos] + plan[middle:last] + plan[pos:middle] + plan[last:],
            "different grouped operations")

    dirty = (work / "obs-patch-dirty").read_bytes()
    at = 2 * index * 16
    changed("obs-patch-dirty", dirty[:at] + dirty[at+16:at+32] + dirty[at:at+16] + dirty[at+32:],
            "wrong dirty intervals")
    changed("obs-patch-dirty", dirty[:at+48] + dirty[at+64:], "wrong dirty intervals")
    rows = (work / "events").read_bytes()
    changed("events", rows.replace(b"WINDOWS false false", b"WINDOWS true false"),
            "wrong patch completion path")
    changed("events", rows.replace(f"PATCH {len(labels)+1}".encode(), f"PATCH {len(labels)}".encode()),
            "wrong patch completion path")
    print("Rejected nine incorrect mixed plans, dirty vectors and commit paths", flush=True)
