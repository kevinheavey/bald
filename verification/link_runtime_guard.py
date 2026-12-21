"""Verify complete production proposals before publishing a file and its two cache artifacts."""
from pathlib import Path
import shutil
import struct
import subprocess

from lean_replay import lean_command
from link_dynamic import sections
from link_reference_tools import require


def replay(root, rows):
    root.mkdir()
    commands = []
    for row in rows:
        route, image, _, folder, *args = row.split()
        # No post-link file on a fast route, and no reference files on any route.
        commands.append(" ".join([route, image if route == "full" else "-", "-", folder, *args]))
    p = subprocess.run([*lean_command("LinkGuardRuntimeReplay"), root], input="\n".join(commands) + "\n",
                       capture_output=True, text=True, timeout=max(60, 5 * len(rows)))
    require(not p.returncode, p.stderr)
    results = p.stdout.splitlines()
    for i, (row, report) in enumerate(zip(rows, results, strict=True)):
        route, image, _, folder, *_ = row.split()
        dest = root / str(i)
        if route == "rejected":
            require(report == "refused unresolved symbol or duplicate definition" and
                    not dest.exists(), report)
        elif report.startswith("native "):
            require(report == "native " + route, report)
            require((dest / "out").read_bytes() == Path(image).read_bytes(), (i, "wrong publication"))
            for name in ["cache", "replace"]:
                require((dest / name).read_bytes() == (Path(folder) / name).read_bytes(), (i, name))
        else:
            require(report.startswith("sparse ") and [p.name for p in dest.iterdir()] == ["out"], report)
    return results


def damage(root, row, name, change):
    route, image, ref, folder, *args = row.split()
    src = Path(folder)
    dest = root / name
    shutil.copytree(src, dest)
    path = dest / name
    path.write_bytes(change(path.read_bytes()))
    return " ".join([route, image, ref, str(dest), *args])


def bad_index(row):
    # Append a valid one-byte store over the first search key, leaving the
    # code, individual frame records and every other store undisturbed.
    image = Path(row.split()[1]).read_bytes()
    pos, size = sections(image)[".eh_frame_hdr"]
    require(size >= 20, "expected a nonempty unwind index")
    key = pos + 12

    def corrupt(data):
        mode, length, n = struct.unpack_from("<QQQ", data)
        header = struct.pack("<QQQ", mode, length, n+1)
        return header + data[24:] + struct.pack("<QQB", key, 1, image[key] ^ 1)

    return corrupt


def check(root, links):
    root.mkdir(exist_ok=True)
    intact = replay(root / "intact", links)
    require(not any(p.startswith("sparse ") for p in intact), intact)
    initial, same, patch, promote = links[:4]
    reject = links[6]
    oracle = root / "oracle"
    oracle.mkdir()
    subprocess.run([*lean_command("LinkReplay"), "--emit-dir", oracle], check=True,
                   input="\n".join(links[:4]) + "\n", text=True, capture_output=True, timeout=60)
    index = damage(root, promote, "obs-stores-queue", bad_index(promote))
    absent = damage(root, same, "observed", lambda data: data[:-1])
    event = damage(root, initial, "obs-unit-0", lambda data: data[:-1])
    notes = damage(root, initial, "dependencies", lambda _: b"")
    cache = damage(root, patch, "cache", lambda data: data[:16])
    side = damage(root, promote, "replace", lambda _: b"")
    # Give each intended recovery its own fresh image and diagnostic.
    # A missing observation after a refusal and a null hit with a stale
    # cache must both recover without a single byte store.
    cases = [
        (initial,), (patch,), (index, 3, "invalid unwind search key"), (reject,),
        (event, 0, "inconsistent invocation, units, selection or call sequence"), (reject,),
        (absent, 1, "no native proposal"), (same, 1, "invalid placement cache"),
        (initial,), (same,), (cache, 2, "invalid placement cache"),
        (promote, 3, "wrong replacement predecessor"),
        (initial,), (patch,), (side, 3, "missing committed replacement state"),
        (notes, 0, "missing cache dependency"), (initial,), (patch,), (promote,),
    ]
    dest = root / "recover"
    reports = replay(dest, [case[0] for case in cases])
    for i, (case, report) in enumerate(zip(cases, reports, strict=True)):
        if len(case) == 1:
            require(not report.startswith("sparse "), (i, report))
            continue
        _, original, reason = case
        mode, stores, why = report.split(" ", 2)
        require(mode == "sparse" and why == reason and (int(stores) == 0) == (original == 1),
                (i, report))
        file = dest / str(i) / "out"
        require(file.read_bytes() == (oracle / str(original)).read_bytes(), (i, report))
    print(f"Verified {len(links)} runtime commands and eight sparse recoveries, two without stores.")
