"""Replay RV64 patches with shrinking CALL and ALIGN fields."""
from contextlib import chdir
import os
from pathlib import Path
import re
import shutil
import struct
import subprocess

from lean_replay import lean_command
from link_arch import cross_clang
from link_arch_tools import assemble, execute
from link_history import install
from link_reference_tools import at, require, run, symbols


INPUTS = ("regions.o", "main.o")
EDITS = (
    (42, 0, "helper", "full"),
    (43, 0, "helper", "patch"),
    (43, 1, "helper", "patch"),  # Changed object, no output stores.
    (43, 1, "helper", "null"),
    (44, 2, "helper", "patch"),
    (44, 2, "other", "full"),    # A protected call has a different target.
    (43, 2, "other", "patch"),
    (42, 0, "helper", "full"),
)
MAIN = """
.globl helper
helper: slli a0,a0,1
 ret
.globl other
other: addi a0,a0,3
 ret
.globl _start
_start: li a0,5
 call value
 li a7,93
 ecall
"""


def regions(value, excluded, target):
    return f"""
.section .text.value,"ax"
.globl value
.type value,@function
value:
 addi sp,sp,-16
 sd ra,8(sp)
 li a0,{value}
 call {target}
 li a1,{value}
 .balign 32
 li a2,{value}
 call helper
 addi a0,a0,{value}
 ld ra,8(sp)
 addi sp,sp,16
 ret
.size value,.-value
.section .test,"e"
.byte {excluded}
"""


def invoke(work, warm):
    output = "out" if warm else "cold"
    env = dict(os.environ, BALD_CACHE=str(work / "cache") if warm else "0",
               BALD_INTERNAL_REPLACE_SPACING="0", DEBUGINFOD_URLS="")
    flags = [] if warm else ["--no-incremental"]
    if not warm:
        (work / output).unlink(missing_ok=True)
    command = [work / "ld.lld", "--no-fork", "--stats", "--threads=1", "-static",
               "--build-id=none", *flags, "-e", "_start", "-o", output, *INPUTS]
    p = subprocess.run(command, cwd=work, env=env, capture_output=True, text=True, timeout=30)
    require(p.returncode == 0, (command, p.stderr))
    fast = re.search(r"bald: (null|patch|replace)-link:", p.stderr)
    route = fast[1] if fast else "full"
    require(fast or re.search(r"bald:\s+write:", p.stderr), p.stderr)
    return route, (work / output).read_bytes()


def capture(work, snap, route, skipped):
    records = list((work / "observe-relax").iterdir())
    patch = route == "patch"
    require(len(records) == int(patch), (route, records))
    for name in ("obs-patch-before", "obs-patch-plan"):
        path = work / name
        require(path.is_file() == patch, (name, route))
        if patch:
            path.rename(snap / name)
    if not patch:
        return
    records[0].rename(snap / "comparison")
    raw = (snap / "comparison").read_bytes()
    _, _, base, length, extent, windows, count, verdict = struct.unpack_from("<8Q", raw)
    require((windows, count, verdict) == (3, 3, int(not skipped)), (route, raw))
    cuts = list(struct.iter_unpack("<QQ", raw[64+length+extent+16*windows:]))
    first, padding, last = cuts
    require(first[1] == last[1] == 4 and padding[1] > 0, cuts)
    require(length - sum(n for _, n in cuts) == extent, cuts)
    app = snap / "app"
    require(at(app.read_bytes(), symbols(app)["value"][0]) == base, "wrong section mapping")
    plan = (snap / "obs-patch-plan").read_bytes()
    require(struct.unpack_from("<Q", plan, 8)[0] == (0 if skipped else 4), "wrong operation count")


def exercise(root, isa, clang, linker, observer, qemu):
    root.mkdir()
    plain, probe = root / "plain", root / "probe"
    for work, binary in ((plain, linker), (probe, observer)):
        work.mkdir()
        (work / "ld.lld").symlink_to(binary)
    (probe / "observe-relax").mkdir()
    ref = lean_command("LinkReferenceMain")
    args = ("-march=" + isa, "-mabi=lp64")
    edits = []
    with chdir(root):
        assemble(clang, "riscv64", "main", MAIN, *args)
        for i, (n, k, target, route) in enumerate(EDITS):
            snap = root / str(i)
            snap.mkdir()
            assemble(clang, "riscv64", "regions", regions(n, k, target), *args)
            for name in INPUTS:
                for dest in (plain, probe, snap):
                    install(dest / name, Path(name).read_bytes())
            cold, reference = invoke(plain, False)
            warm, repaired = invoke(plain, True)
            observed, result = invoke(probe, True)
            require((cold, warm, observed) == ("full", route, route), (isa, i, cold, warm, observed))
            require(reference == repaired == result, (isa, i, "native bytes differ"))
            (snap / "route").write_text(route)
            (snap / "app").write_bytes(result)
            capture(probe, snap, route, skipped=i == 2)
            run(*ref, "-o", snap / "fresh", *INPUTS)
            run(*ref, "--audit", snap / "app", *INPUTS)
            if qemu:
                expected = 5*n if target == "helper" else 3*n + 6
                for path in (plain / "cold", plain / "out", probe / "out", snap / "fresh"):
                    execute(qemu, path, expected)
            edits.append(snap)
    run(*lean_command("LinkHistoryArchReplay"), *edits)
    return edits


def controls(edits):
    replay = lean_command("LinkHistoryArchReplay")
    first, patch, skipped, hit, changed, retargeted = edits[:6]
    raw = (patch / "comparison").read_bytes()
    _, _, _, n, extent, windows, _, _ = struct.unpack_from("<8Q", raw)
    entries = 64 + n + extent
    plan = (patch / "obs-patch-plan").read_bytes()
    second = 16 + 24 + struct.unpack_from("<Q", plan, 24)[0]

    def reject(seq, name, offset, reason):
        path = seq[-1] / name
        original = path.read_bytes()
        bad = bytearray(original)
        bad[offset] ^= 1
        path.write_bytes(bad)
        try:
            run(*replay, *seq, failure=reason)
        finally:
            path.write_bytes(original)

    pair = [first, patch]
    reject(pair, "obs-patch-before", 0, "wrong relaxed predecessor")
    reject(pair, "comparison", 64, "wrong relaxed input bytes")
    reject(pair, "comparison", 64+n, "wrong prior output bytes")
    reject(pair, "comparison", entries, "wrong relaxed relocation windows")
    reject(pair, "comparison", entries+16*windows+8, "wrong relaxation choices")
    reject(pair, "comparison", 56, "wrong relaxed comparison")
    reject(pair, "obs-patch-plan", second, "wrong relaxed copy plan")
    reject(pair, "app", 0, "relaxed publication differs from candidate")
    reject(pair, "fresh", 0, "different fresh link")
    reject([*pair, skipped], "comparison", 56, "wrong relaxed comparison")
    run(*replay, hit, failure="cache hit without predecessor")
    run(*replay, first, hit, failure="do not implement target relocations")

    # The linker had to fall back when the first call changed target.
    # Pretend it instead replayed the previous repair. Its gap inputs,
    # old bytes, cuts, actual stores and published file all agree, but
    # the new object and fresh link require the other helper.
    stale = changed.parent / "stale"
    shutil.copytree(changed, stale)
    for name in ("regions.o", "fresh"):
        shutil.copyfile(retargeted / name, stale / name)
    run(*replay, *edits[:4], stale, failure="do not implement target relocations")


def relaxed(root, linker, observer):
    clang = os.getenv("CLANG") or shutil.which("clang-22") or cross_clang()
    qemu = shutil.which("qemu-riscv64")
    for isa in ("rv64i", "rv64imac"):
        edits = exercise(root / isa, isa, clang, linker, observer, qemu)
        controls(edits)
    executed = ", 64 QEMU executions" if qemu else ""
    print(f"RV64 relaxation: 16 links, 8 patch plans (2 empty), 2 null hits, 26 controls{executed}",
          flush=True)
