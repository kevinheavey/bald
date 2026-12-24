"""Check a mixed tree of accepted native proposals and sparse dynamic repairs."""
from contextlib import chdir
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

from link_dynamic_capture import soname
from link_reference_tools import require, run


def proposal(root, row, stale):
    _, _, tag, route, path, *runtime = row.split()
    snap = Path(path)
    work = root / snap.name
    (work / "inputs").mkdir(parents=True)
    # No saved provider DSOs. Resolve every one from a previous output.
    for src in (snap / "inputs").iterdir():
        if not src.name.endswith(".so"):
            os.link(src, work / "inputs" / src.name)
    os.link(snap / "observed", work / "observed")
    if route == "full":
        os.link(snap / "warm", work / "warm")
    if stale:
        require(route == "patch", row)
    for src in snap.glob("obs-*"):
        if not src.name.startswith(("obs-patch-", "obs-stores-")):
            continue
        if stale and src.name == "obs-patch-plan":
            # Keep the real mapping length and old file but skip all writes.
            (work / src.name).write_bytes(src.read_bytes()[:8] + bytes(8))
        else:
            os.link(src, work / src.name)
    return " ".join([tag, route, str(work), *runtime])


def check(p, tool, root, records, stale, reasons):
    images = root / "images"
    images.mkdir()
    commands = [proposal(root, row, i in stale) for i, row in enumerate(records)]
    result = subprocess.run([tool, images],
                            input="\n".join(commands)+"\n", capture_output=True, text=True, timeout=300)
    require(result.returncode == 0, result.stderr)
    active = root / "installed"
    active.mkdir()
    recovered = set()
    with chdir(active):
        for i, (row, report) in enumerate(zip(records, result.stdout.splitlines(), strict=True)):
            snap = Path(row.split()[4])
            image = images / str(i)
            route, key, *detail = report.split()
            if snap not in p.destinations:
                require(route == "refused" and not image.exists(), (i, report))
                continue
            dst = p.destinations[snap]
            require(int(key) == dst, (i, report))
            out = Path(soname(dst) if dst else "app")
            if i in reasons:
                require(route == "sparse" and " ".join(detail[1:]) == reasons[i], (i, report))
                # A fresh link in this tree must use the *installed* providers,
                # which can differ from both original versions of a library.
                for src in (snap / "inputs").iterdir():
                    if src.suffix in (".o", ".map") or src.name.startswith("ld-linux"):
                        shutil.copyfile(src, src.name)
                run(*p.commands[snap])
                Path("new").replace("fresh")
                require(image.read_bytes() == Path("fresh").read_bytes(), (i, "stale fallback"))
                recovered.add(i)
            else:
                expected = out if row.split()[3] == "null" else snap / "warm"
                require(route == "native" and image.read_bytes() == expected.read_bytes(), (i, report))
            image.replace(out)
            if not dst:
                out.chmod(0o755)
            p.actions[snap](out.name)
    require(recovered == reasons.keys(), (recovered, reasons))


def history(p, tool, family):
    with tempfile.TemporaryDirectory(dir=p.root) as temp:
        check(p, tool, Path(temp), p.records, set(), {})
    # Follow each recovery with a real consumer. Exercise stale unused
    # data, a store through overlapping names, the full 64-bit return value
    # and an edited TLS initializer.
    length, stale, reasons = {
        "ordinary": (14, {5, 12}, {5: "main.o:(.text): changed caller instructions",
                                    6: "wrong replacement predecessor",
                                    12: "main.o:(.text): changed caller instructions"}),
        "scalars": (8, {4}, {4: "main.o:(.data): changed contents", 6: "wrong in-place predecessor"}),
        "mutable": (14, {4, 12}, {4: "main.o:(.text): changed caller instructions",
                                   6: "wrong in-place predecessor",
                                   8: "wrong in-place predecessor",
                                   12: "main.o:(.data): changed contents"}),
        "tls": (9, {4}, {4: "main.o:(.tdata): changed contents"}),
    }[family]
    with tempfile.TemporaryDirectory(dir=p.root) as temp:
        check(p, tool, Path(temp), p.records[:length], stale, reasons)
    print(f"Replayed {len(p.records)} {family} proposals and {length} recovery steps, "
          f"including {len(reasons)} sparse repairs")
