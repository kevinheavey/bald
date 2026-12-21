"""Run native proposals and deliberately bad proposals through one verified fallback."""

from pathlib import Path
import shutil
import struct
import subprocess

from lean_replay import lean_command
from link_history import require


def replay(out, steps, *options):
    out.mkdir()
    commands = []
    for row in steps:
        route, path, _, folder, *args = row.split()
        # Withhold both post-link snapshots on a fast command. Only an
        # expansion actually consumes the proposed completed file.
        proposal = path if route == "full" else "-"
        commands.append(" ".join((route, proposal, "-", folder, *args)))
    p = subprocess.run([*lean_command("LinkGuardReplay"), out, *options],
                       input="\n".join(commands) + "\n", text=True, capture_output=True, timeout=180)
    require(p.returncode == 0, p.stderr)
    reports = p.stdout.splitlines()
    last = None
    for i, (row, report) in enumerate(zip(steps, reports, strict=True)):
        route, path, _, folder, *_ = row.split()
        published = out / str(i)
        if route == "rejected":
            require(report.startswith("refused ") and not published.exists(), report)
            continue
        if report == "native":
            wanted = last if route == "null" else Path(path).read_bytes()
            require(published.read_bytes() == wanted, (i, "wrong native publication"))
        else:
            require(report.startswith("sparse "), (i, report))
        last = published.read_bytes()
        published.chmod(0o700)
        result = subprocess.run([published], capture_output=True, timeout=5)
        expected = (Path(folder) / "expected").read_bytes()
        require((result.returncode, result.stdout, result.stderr) == (0, expected, b""), (i, result))
    return reports


def damaged(row, root, filename=None, change=None):
    fields = row.split()
    root.mkdir()
    folder = Path(fields[3])
    for name in ["expected", *(x for x in fields[4:] if x.endswith((".o", ".a", ".ld")))]:
        shutil.copyfile(folder / name, root / name)
    if filename is None:
        fields[0] = "null"
    else:
        for path in folder.glob("obs-*-*"):
            if path.name.startswith(("obs-patch-", "obs-stores-")):
                data = path.read_bytes()
                (root / path.name).write_bytes(change(data) if path.name == filename else data)
        require((root / filename).is_file(), filename)
    fields[3] = str(root)
    return " ".join(fields)


def guarded(root, links):
    # The observed history already owns a "stale" working directory.
    root = root / "guarded"
    root.mkdir()
    reports = replay(root / "guard-intact", links)
    require(all(report == "native" or report.startswith("refused ") for report in reports), reports)
    initial, repeat, patch, promote = links[:4]
    refuse = links[6]
    require([s.split()[0] for s in (initial, repeat, patch, promote, refuse)] ==
            ["full", "null", "patch", "replace", "rejected"], "changed repair exercise")

    # A well-formed, empty patch leaves the old function body in place.
    # A following real replacement must use the sparse result as its
    # predecessor, even after a refusal, so its old snapshot is stale.
    empty = damaged(patch, root / "empty", "obs-patch-plan",
                    lambda data: data[:8] + struct.pack("<Q", 0))
    short = damaged(patch, root / "short", "obs-patch-plan", lambda data: data[:7])
    broken = damaged(promote, root / "broken", "obs-stores-queue", lambda data: data[:16])
    stale = damaged(patch, root / "stale")
    seed = root / "seed"
    seed.write_bytes(b"invalid predecessor")
    # The first repeat recovers from the broken seed. After a refusal
    # the same null request must reuse that fallback byte for byte.
    invalid = "invalid native layout or contents"
    cases = [
        (repeat, invalid), (refuse, reports[6]), (repeat, "native"),
        (initial, "native"), (repeat, "native"), (empty, invalid),
        (refuse, reports[6]), (promote, "wrong replacement predecessor"),
        (initial, "native"), (short, "incorrect patch extent"),
        (initial, "native"), (patch, "native"), (broken, "wrong mapped extent"),
        # A false null must recover. The very same request is now a true null.
        (initial, "native"), (stale, invalid), (stale, "native"),
        (initial, "native"), (patch, "native"), (promote, "native"),
    ]
    trial = replay(root / "guard-recovery", [row for row, _ in cases], "--baseline", seed)
    for (_, expected), report in zip(cases, trial, strict=True):
        if expected == "native" or expected.startswith("refused "):
            require(report == expected, (expected, report))
        else:
            require(report.startswith("sparse ") and report.endswith(expected), (expected, report))
    print(f"Executed {reports.count('native')} native proposals and {len(cases)-2} recovery images, "
          "including six sparse fallbacks and a zero-write retry after refusal")
