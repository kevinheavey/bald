"""Check live unwind programs and retired records across real cross links."""
from contextlib import chdir
import os
from pathlib import Path
import re
import shutil
import struct
from types import SimpleNamespace

from lean_replay import lean_command
from link_arch import cross_clang
from link_arch_frames import frame_section, language_inputs
from link_arch_tools import execute
from link_history import History, install
from link_reference_tools import at, named_sections, require, run, symbols
from link_repair_cli import History as Repair


def inputs(clang, target):
    names, rust = language_inputs(SimpleNamespace(clang=clang), target)
    flags = [clang, "--target=" + target + "-linux-gnu", "-O2", "-ffreestanding", "-fPIC",
             "-ffunction-sections", "-funwind-tables", "-c"]
    if not rust:
        # Keep two live FDEs even on hosts without the Rust cross target.
        run(*flags, "-x", "c", "-o", "transform.o", "-", source="""
            extern int source(int);
            int transform(int v) { return source(v) + 3; }
            int unused(void) { return 100; }
        """)
    run(*flags, "-fno-exceptions", "-fno-rtti", "-x", "c++", "-o", "changed.o", "-", source="""
        extern "C" int transform(int);
        extern "C" int cxx(int v) { return transform(v) + 5; }
        extern "C" int dead() { return 123; }
    """)
    return names, rust


def invoke(h, args, warm, failure):
    if not warm:
        (h.work / "fresh").unlink(missing_ok=True)
    p = h.invoke(args, warm)
    if failure:
        require(p.returncode > 0 and "undefined symbol: transform" in p.stderr, p.stderr)
        return "rejected"
    require(p.returncode == 0, p.stderr)
    fast = re.search(r"bald: (null|patch|replace)-link:", p.stderr)
    require(fast or re.search(r"bald:\s+write:", p.stderr), p.stderr)
    return fast[1] if fast else "full"


def histories(root, plain, probe, clang, target):
    qemu = shutil.which("qemu-" + target)
    ref = lean_command("LinkReferenceMain")
    h = Repair(*ref)
    (start, caller, provider), rust = inputs(clang, target)
    normal = [start, caller, provider]
    swapped = [start, provider, caller]
    original = Path(caller).read_bytes()
    changed = Path("changed.o").read_bytes()
    route = "replace" if target == "aarch64" else "patch"
    cases = [
        (original, True, normal, "full"),
        (original, True, normal, "null"),
        (changed, True, normal, route),
        (changed, True, normal, "null"),
        (changed, True, [start, caller], "rejected"),
        (changed, True, normal, "null"),
        (changed, True, swapped, "full"),
        (changed, False, swapped, "full"),
        (changed, True, swapped, "full"),
        (original, True, normal, "full"),
    ]
    edits = []
    for i, (body, gc, files, expected) in enumerate(cases):
        snap = root / str(i)
        snap.mkdir()
        Path(caller).write_bytes(body)
        for name in files:
            for dest in [plain.work, probe.work, snap]:
                install(dest / name, Path(name).read_bytes())
        mode = "--gc-sections" if gc else "--no-gc-sections"
        args = [mode, *files]
        failed = expected == "rejected"
        old = plain.out.read_bytes() if i else None
        cold = invoke(plain, args, False, failed)
        warm = invoke(plain, args, True, failed)
        observed = invoke(probe, args, True, failed)
        require(cold == ("rejected" if failed else "full") and warm == observed == expected,
                (target, i, cold, warm, observed))
        require(plain.out.read_bytes() == probe.out.read_bytes(), (target, i, "different probe"))
        if failed or warm == "null":
            require(plain.out.read_bytes() == old, (i, "did not preserve predecessor"))
        (snap / "command").write_text(" ".join([warm, *args]))
        shutil.copyfile(probe.out, snap / "app")
        for pattern in ("obs-stores-*", "obs-patch-*"):
            for path in probe.work.glob(pattern):
                path.rename(snap / path.name)
        if failed:
            h.reject(args, "unresolved symbol")
        else:
            sparse = h.edit(args, same=warm == "null")
            shutil.copyfile(sparse, snap / "sparse")
            fresh = plain.work / "fresh"
            run(*ref, "--audit", fresh, *args)
            if qemu:
                for path in [fresh, plain.out, probe.out, sparse]:
                    execute(qemu, path, 42 if body == original else 46)
        edits.append(snap)
    run(*lean_command("LinkHistoryFrameReplay"), *edits)
    controls(edits, target)
    print(target, "C++ and Rust" if rust else "C++ and C",
          "frame edits, refusal, retry and damaged stores passed")


def rows(data):
    addr, start, size = frame_section(data)
    offset = 0
    while offset+4 < size:
        p = start + offset
        length, back, delta, span = struct.unpack_from("<IIiI", data, p)
        require(16 <= length <= size-offset-8, "bad frame length")
        if back:
            yield addr+offset+8+delta, span, p
        offset += length+4
    require(offset+4 == size, "missing frame terminator")


def controls(edits, target):
    first, _, fast, _, refused = edits[:5]
    replay = lean_command("LinkHistoryFrameReplay")
    replacement = target == "aarch64"
    plan = fast / ("obs-stores-queue" if replacement else "obs-patch-plan")
    program = plan.read_bytes()
    file = fast / "app"
    data = file.read_bytes()
    pc = symbols(file)["cxx"][0]
    records = list(rows(data))
    [fde] = [p for start, size, p in records if start == pc and size]
    [hdr] = named_sections(data, ".eh_frame_hdr")
    header = struct.unpack_from("<Q", data, hdr+24)[0]

    def store(off, reason, value=None):
        # Add one well-formed operation. The captured file stays intact.
        # Require the candidate check to fail before comparing snapshots.
        queue = bytearray(program)
        count = 16 if replacement else 8
        n = struct.unpack_from("<Q", queue, count)[0]
        struct.pack_into("<Q", queue, count, n+1)
        queue.extend(struct.pack("<QQ", off, 1))
        if not replacement:
            queue.extend(bytes(8))  # No protected ranges on this write.
        queue.append(data[off] ^ 1 if value is None else value)
        plan.write_bytes(queue)
        run(*replay, first, fast, failure=reason)
        plan.write_bytes(program)

    store(at(data, pc), "different loaded text")
    store(header+12, "invalid unwind search key")
    store(header+16, "invalid FDE pointer")
    store(fde+4, "frame backlink misses CIE", data[fde+4]-1)
    store(fde+12, "frame misses native function", data[fde+12]-1)
    store(fde+17, "different live unwind program")
    if replacement:
        [retired] = [p for _, size, p in records if not size]
        store(retired+12, "unwind index misses live frames")

    # Skip the edit on which this real null hit depends.
    run(*replay, first, edits[3], failure="different loaded text")
    prior = fast / ("obs-stores-before" if replacement else "obs-patch-before")
    old = prior.read_bytes()
    prior.write_bytes(bytes([old[0] ^ 1]) + old[1:])
    why = "wrong replacement predecessor" if replacement else "wrong in-place predecessor"
    run(*replay, first, fast, failure=why)
    prior.write_bytes(old)

    for path, reason in [(file, "different frame publication"),
                         (fast / "sparse", "different sparse frame link"),
                         (refused / "app", "frame failure lost previous output")]:
        saved = path.read_bytes()
        broken = bytearray(saved)
        # The comparison of the repaired file covers what a loader reads.
        broken[at(saved, symbols(path)["cxx"][0])] ^= 1
        path.write_bytes(broken)
        if path.parent == refused:
            run(*replay, first, fast, refused, failure=reason)
        else:
            run(*replay, first, fast, failure=reason)
        path.write_bytes(saved)


def frame_history(root, linker, observer):
    clang = os.getenv("CLANG") or shutil.which("clang-22") or cross_clang()
    for target in ("aarch64", "riscv64"):
        work = root / ("frames-" + target)
        work.mkdir()
        plain = History(work / "plain", linker, None, prefix=())
        probe = History(work / "probe", observer, None, prefix=())
        with chdir(work):
            histories(work, plain, probe, clang, target)
