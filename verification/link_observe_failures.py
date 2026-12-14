"""Observe a late dependency write failure in the invocation that rolls back."""

from contextlib import nullcontext
from pathlib import Path
import tempfile

from link_history import History, provider, require
from link_transaction import keys


INPUTS = ["entry.o", "caller0.o", "caller1.o", "left.o"]


def expected(route, argv):
    paths = " ".join(INPUTS)
    rows = ["argv " + " ".join(argv), f"config {int(route == 'full')} - - {paths}"]
    if route == "full":
        rows.extend(["plan full", "mode none", "fast none"])
        rows.extend("unit object " + name for name in INPUTS)
        rows.extend(["prepare ok", "selected 0 1 2 3", "finish ok", "link ok"])
    else:
        if route == "replace":
            rows.extend(["plan full", "replace ok"])
        else:
            rows.extend([f"plan {route}", "mode ok"])
        rows.extend(["fast ok", "link ok", "cached"])
    rows.extend(["dependencies " + paths, "reports ok", "dependency err", "complete err",
                 "rollback ok", "abandon cold" if route == "full" else "abandon fast"])
    return rows


def observe(work, observer, route, busy=False):
    h = History(work, observer, None)
    args = ["left.o", "--dependency-file=dep.d"]
    provider(work, "left", "strong", 5)
    seed = h.invoke(args, True)
    require(seed.returncode == 0, seed.stderr)
    initial = keys(work)
    require(all(initial), "seed missing cache keys")
    old = h.out.read_bytes()
    for i in range(len(INPUTS)):
        (work / f"obs-unit-{i}").unlink()

    # Same producer choices as link_transaction.trial. This pass compares
    # the actual backend, side-report, publication and recovery handoffs.
    provider(work, "left", "strong", 5 if route == "null" else 9, 256 if route == "replace" else 0)
    if route == "full":
        args.append("--gc-sections")
    dep = work / "dep.d"
    dep.unlink()
    dep.mkdir()
    with h.out.open("rb") if busy else nullcontext():
        failed = h.invoke(args, True)
    require(failed.returncode > 0 and "writing --dependency-file dep.d" in failed.stderr, failed.stderr)
    rows = [line.removeprefix("BALD_OBS ") for line in failed.stderr.splitlines() if line.startswith("BALD_OBS ")]
    require(rows == expected(route, failed.args[1:]), f"unexpected {route} recovery:\n{failed.stderr}")
    if route == "full":
        for i, name in enumerate(INPUTS):
            require((work / f"obs-unit-{i}").read_bytes() == (work / name).read_bytes(), "wrong full input")
    else:
        require(not any(work.glob("obs-unit-*")), "expanded a fast success")
    if busy or route == "null":
        require(h.out.read_bytes() == old, f"{route} changed predecessor")
    else:
        require(not h.out.exists(), f"{route} failed to remove reused output")
    require(keys(work) == (initial if route == "full" else (0, 0)), f"{route} wrong command keys")


def check_failures(observer):
    with tempfile.TemporaryDirectory(prefix="observed-rollback-") as directory:
        root = Path(directory)
        for route in ("full", "null", "patch", "replace"):
            observe(root / route, observer, route)
        observe(root / "busy", observer, "full", busy=True)
    print("Matched five observed dependency failures through rollback and cache abandonment", flush=True)
