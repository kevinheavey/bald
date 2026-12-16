"""Keep a reader unchanged as its table outgrows three successive placements."""
from pathlib import Path
import subprocess

from link_history import History, Trace, assemble, mapped, require, static_image, symbols
import link_rounds


def exercise(history, observed):
    objects = ["entry.o", "caller0.o", "caller1.o", "left.o", "right.o"]
    assemble(history.work, "left", """
.text
.globl target
.type target,@function
target:
.cfi_startproc
mov table(%rip), %rax
ret
.cfi_endproc
.size target,.-target
""")
    before = None
    reservations = []
    rounds = 0
    for size in (16, 64, 256, 1024):
        assemble(history.work, "right", f"""
.data
.globl table
.type table,@object
table:
.quad {size}
.zero {size - 8}
.size table,.-table
""")
        prior = history.out.stat().st_size if before is not None else None
        history.step("growing table", size, routes=("full",) if prior is None else ("replace",))
        elf, _, _ = static_image(history.out, None)
        syms = symbols(elf)
        current = syms["table"]["value"]
        reader = syms["target"]["value"]
        load = mapped(elf, reader, 7, 5)
        require(load[:3] == bytes.fromhex("48 8b 05") and
                reader + 7 + int.from_bytes(load[3:], "little", signed=True) == current,
                "reader does not load the committed table")
        require(current != before, "expected a changed data address")
        if observed and prior is not None:
            # The table is the only nonempty unpinned section in this fixture.
            calls = [row.split() for row in history.observations if row.startswith("BALD_ROOM ")]
            nonempty = [fields for fields in calls if fields[1] != "0"]
            require(nonempty and all(fields[1] == str(size) for fields in nonempty)
                    and nonempty[-1][8] == str(current),
                    "last table reservation disagrees with committed symbol")
            snap = Path(history.trace.links[-1].split()[3])
            # Keep the ordering between the two allocation attempts and adoption.
            events = [row.strip() for row in history.observations
                      if row.startswith("BALD_ROUND ") or
                      (row.startswith("BALD_ROOM ") and row.split()[1] != "0")]
            (snap / "reservations").write_text("\n".join(events) + "\n")
            reservations.append(" ".join(nonempty[-1]))
            rounds += link_rounds.check(history.work, history.observations, objects,
                                        ["right.o"], prior_size=prior, moved=["table"])
        before = current
    if observed:
        paths = [link.split()[1] for link in history.trace.links[1:]]
        require(len(paths) == len(reservations) == 3, "incomplete table history")
        replay = Path(__file__).with_name("LinkRoomsReplay.lean")
        subprocess.run(["lean", "-DwarningAsError=true", "--run", replay, *paths],
                       input="\n".join(reservations) + "\n", text=True, check=True)
        # Predict every reservation, including the ones preceding a retry.
        subprocess.run(["lean", "-DwarningAsError=true", "--run", replay.with_name("LinkGrowthReplay.lean")],
                       input="\n".join(history.trace.links) + "\n", text=True, check=True)
        # Check the observed final whole set against every changed physical field.
        subprocess.run(["lean", "-DwarningAsError=true", "--run", replay.with_name("LinkClosureReplay.lean"),
                        "observed"], input="\n".join(history.trace.links) + "\n", text=True, check=True)
        require(rounds == 3, "missing adoption rounds on table growth")
        print(f"Replayed {rounds} in-flight movement rounds across three table moves", flush=True)


def moving(root, linker, observed, compare):
    ordinary = Trace(root / "table-images")
    exercise(History(root / "table-reference", linker, ordinary), False)
    baseline = root / "table-manifest"
    baseline.write_text("\n".join(ordinary.links) + "\n")
    exercise(observed, True)
    compare(observed.trace.links, baseline)
    return observed.trace.links
