"""Execute fresh and retained layouts next to cold and incremental Bald."""
import argparse
from functools import partial
from pathlib import Path
import subprocess
import tempfile

from lean_replay import lean_command
from link_retained_bss import wide
from link_history import (
    Elf, History, Trace, assemble, audit, caller, config, entry, mapped, provider, require, selection, symbols,
)


class Cases(History):
    def step(self, label, value, *args, routes=(), move=False, **options):
        super().step(label, value, *args, routes=routes, move=move, **options)
        self.trace.cases[len(self.trace.links) - 1] = value, options


def generate(root, linker):
    trace = Trace(root / "trace")
    trace.cases = {}
    trace.anchors = {}
    h = Cases(root / "native", linker, trace)
    caller(h.work, 0, "target", frame=True)
    emit = partial(provider, frame=False)
    emit(h.work, "left", "weak", 3)
    emit(h.work, "right", None, 7, 16)
    h.step("seed", 3, weak=True)
    h.step("unchanged", 3, weak=True, routes=("null",))
    emit(h.work, "left", "weak", 5, 20)
    h.step("grow inside reservation", 5, weak=True)
    emit(h.work, "left", "weak", 11, 160)
    h.step("outgrow reservation", 11, weak=True, routes=("replace",))
    emit(h.work, "right", "strong", 23, 16)
    h.step("promotion", 23, routes=("replace",))
    emit(h.work, "left", "strong", 11, 160)
    h.reject("duplicate", "duplicate symbol: target")
    emit(h.work, "left", None, 11, 160)
    emit(h.work, "right", None, 7, 16)
    h.reject("removed", "undefined symbol: target")
    emit(h.work, "left", "weak", 11, 160)
    emit(h.work, "right", "strong", 23, 16)
    h.step("restored after rejections", 23)
    emit(h.work, "left", "weak", 29, 10)
    h.step("shrink losing body", 23)
    h.step("collect losing body", 23, ("left.o", "right.o", "--gc-sections"), gc=True)
    h.step("retain after collection", 23, ("left.o", "right.o", "--gc-sections"), gc=True)
    h.step("restore collected body", 23)
    selection(h, emit=emit)
    config(h, emit=emit)
    anchors(h)
    return trace


def anchors(h):
    # Keep a reference to an empty contribution alongside a nonempty
    # zero-fill contribution. Change the empty target's alignment and kind.
    entry(h.work)
    caller(h.work, 0, "target")
    assemble(h.work, "reader", """
        .globl target
        .type target,@function
        target:
            lea endpoint(%rip),%rax
            and $15,%eax
            add spare(%rip),%eax
            add $41,%eax
            ret
        .size target,.-target
        .section .bss.spare,"aw",@nobits
        .globl spare
        spare: .zero 16
    """)
    for kind, alignment in (("data", 16), ("data", 32), ("bss", 64), ("bss", 64)):
        assemble(h.work, "empty", f"""
            .section .{kind}
            .balign {alignment}
            .globl endpoint
            endpoint:
        """)
        h.step("empty target", 41, ("reader.o", "empty.o"))
        h.trace.anchors[len(h.trace.links) - 1] = alignment


def replay(dest, lines, *args, reject=None):
    dest.mkdir()
    cmd = [*lean_command("LinkRetainedReplay"), dest, *args]
    result = subprocess.run(cmd, text=True, input="\n".join(lines) + "\n", capture_output=True)
    if reject is not None:
        require(result.returncode > 0 and reject in result.stderr, result)
        return
    require(result.returncode == 0, result.stderr)
    rows = [s.split() for s in result.stdout.splitlines()]
    require(len(rows) == len(lines), "missing replay result")
    return rows


def compare(dest, trace):
    rows = replay(dest, trace.links)
    addresses = {}
    for i, row in enumerate(rows):
        kept, ref = (dest / f"{i}.{suffix}" for suffix in ("retained", "fresh"))
        if i not in trace.cases:
            require(row == ["rejected"] and not kept.exists() and not ref.exists(),
                    "unexpected publication after a failed link")
            continue
        value, options = trace.cases[i]
        for image in (kept, ref):
            image.chmod(0o700)
            audit(image, value, **options)
            if i in trace.anchors:
                sym = symbols(Elf(image.read_bytes()))["endpoint"]
                require(sym["size"] == 0 and sym["value"] % trace.anchors[i] == 0,
                        "empty section was padded or misaligned")
        if row[0] == "canonical":
            require(kept.read_bytes() == ref.read_bytes(), "broken canonical fallback")
        addresses[i] = [{k: v["value"] for k, v in symbols(Elf(f.read_bytes())).items()}
                        for f in (kept, ref)]
    return rows, addresses


def check_movement(dest, rows, addresses):
    def retained(n):
        return addresses[n][0]

    seed = retained(0)
    for n in (1, 2, 3, 4, 7):
        require(rows[n][0] == "reserved" and int(rows[n][1]) >= 7 and int(rows[n][2]) > 0,
                f"lost reservations on edit {n}")
        for name in ("_start", "probe0", "probe1", "ptr0", "ptr1", "rel0", "rel1", "body_right"):
            require(seed[name] == retained(n)[name], f"{name} moved on edit {n}")
    require(addresses[2][1]["body_right"] != addresses[0][1]["body_right"],
            "the fresh placement did not change")
    require(retained(2)["target"] == seed["target"] and
            retained(3)["target"] > seed["body_right"] and
            retained(4)["target"] == seed["body_right"], "stale winner or slot")
    moved = Elf((dest / "3.retained").read_bytes())
    require(mapped(moved, seed["target"], 32, 5) == bytes(32), "retired body survived in a gap")
    require(rows[3][4] == "true", "no native forwarding entry")
    require(rows[1][3] == rows[7][3] == "0", "repeat or recovery issued stores")
    require((dest / "4.retained").read_bytes() == (dest / "7.retained").read_bytes(),
            "failure changed the previous layout")
    require(rows[9][0] == "canonical" and rows[10][0] == "reserved",
            "GC should invalidate reservations, then allow reuse")


def controls(root, trace, dest):
    good = (dest / "0.retained").read_bytes()
    for i, base in enumerate([good, good[:31], b"?" * len(good)]):
        path = root / f"seed-{i}"
        path.write_bytes(base)
        folder = root / f"resume-{i}"
        rows = replay(folder, trace.links[:2], "--baseline", path)
        require((rows[0][3] == "0") == (i == 0) and rows[1][3] == "0", "incorrect baseline reuse")
        require((folder / "0.retained").read_bytes() == good, "stale seed bytes leaked")

    # Replace only the near jump opcode. All source objects and
    # the cold reference remain unchanged.
    line = trace.links[3].split()
    data = bytearray(Path(line[1]).read_bytes())
    _, metadata = trace.layout[6].split(" | ")
    offset = int(metadata.split()[1])
    require(offset and data[offset] == 0xe9, "missing forwarding jump")
    data[offset] ^= 1
    path = root / "bad-jump"
    path.write_bytes(data)
    line[1] = str(path)
    replay(root / "damaged", [" ".join(line)], reject="invalid physical fields")

    bad = trace.links[5].split()
    bad[2] = trace.links[0].split()[1]
    replay(root / "wrong-after", [trace.links[4], " ".join(bad)], reject="failed edit changed")
    bad[1] = bad[2]
    replay(root / "wrong-before", [trace.links[4], " ".join(bad)], reject="does not follow")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linker", required=True, type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as work:
        root = Path(work).resolve()
        trace = generate(root, args.linker.resolve(strict=True))
        dest = root / "results"
        rows, addresses = compare(dest, trace)
        check_movement(dest, rows, addresses)
        controls(root, trace, dest)
        wide(root / "wide", args.linker.resolve(strict=True), replay)
        reserved = sum(r[0] == "reserved" for r in rows)
        moved = sum(int(rows[i][2]) > 0 for i in addresses)
        print(f"Executed {len(addresses)} fresh and repaired pairs, {reserved} with reservations, "
              f"{moved} with different addresses. Rejected {len(rows) - len(addresses)} edits.")


if __name__ == "__main__":
    main()
