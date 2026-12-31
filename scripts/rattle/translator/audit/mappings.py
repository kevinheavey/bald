"""Check the production mapped binary-object path against native syscall traces."""
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from measure import digest, observed
from native_release import build as release
from bridge import inventory, prepare, verify
from verified import ROOT, WORKSPACE

CASE = ROOT / "audit/mappings"


PACKAGES = ["bald-input-binary-object", "bald-bumpalloc", "bald-input-page-discard"]
OBJECT = "bald_input_binary_object"
HOST_DEPS = [OBJECT, "bald_bumpalloc", "bald_input_storage", "bald_arena_counter", "memmap2", "libc", "tempfile"]


def checked(tmp, original):
    # This is a deliberate change to a copy of the native implementation.
    # Compile both variants against exactly the same dependency artifacts.
    args, selected, objects = original
    unit = selected[OBJECT]
    src = Path(unit["target"]["src_path"]).parent
    copy = tmp / "src"
    shutil.copytree(src, copy)
    if (unit["features"] or digest(copy / "mapping.rs") !=
            "efb4bcbb349cc3366e7edf9c909863ac6e5540297c959b20a0943d1bf6e51533"):
        raise ValueError("review changed mapping implementation")
    subprocess.run(["patch", "--batch", "--forward", "-p1", "--fuzz=0",
                    "-i", CASE / "check-protect.patch"], check=True, cwd=copy)
    library = tmp / f"lib{OBJECT}.rlib"
    cmd = args[:args.index("--extern")]
    for key in ["bald_input_storage", "bald_elf_abi", "bald_elf_types", "bytemuck", "bald_memory_advice", "libc"]:
        path, = [p for p, item in objects.items() if item["target"]["name"] == key]
        cmd += ["--extern", f"{key}={path}"]
    subprocess.run([*cmd, "--crate-name", OBJECT, "--crate-type=rlib", copy / "lib.rs", "-o", library], check=True)
    old, = [p for p, item in objects.items() if item["target"]["name"] == OBJECT]
    replacement = dict(unit, target=dict(unit["target"], src_path=str(copy / "lib.rs")), filenames=[str(library)])
    linked = dict(objects)
    del linked[old]
    linked[library] = replacement
    modified = args.copy()
    modified[args.index(f"{OBJECT}={old}")] = f"{OBJECT}={library}"
    return modified, dict(selected, **{OBJECT: replacement}), linked


def build(root, case, inputs):
    (root / "src").mkdir()
    header = prepare(case, root, inputs)
    (root / "src/main.rt").write_text(header + (case / "main.rt").read_text())
    return verify(root, "mapping_client")


def trace(root, exe, args=(), inject=()):
    path = root / "calls"
    cmd = ["strace", "-qq", "-o", path, "-e", "trace=mmap,mremap,mprotect,madvise,munmap"]
    if inject:
        op, index = inject
        cmd.extend(["-e", f"inject={op}:error=ENOMEM:when={index}"])
    p = subprocess.run([*cmd, exe, *args], cwd=root, text=True, capture_output=True, timeout=30)
    if p.returncode:
        raise ValueError((p.returncode, p.stdout, p.stderr, path.read_text()[-1600:]))
    raw = path.read_text().splitlines()
    calls = [re.sub(r"\s+= ", " = ", line) for line in raw]
    allocs = [tuple(map(int, line.split()[1:])) for line in p.stderr.splitlines() if line.startswith("allocations ")]
    if not allocs or any(a != f or a < 1 for a, _, f in allocs):
        raise RuntimeError("unbalanced native allocations " + repr(allocs))
    return p, calls, allocs


def require(calls, *events):
    # Check in order. Linux often reuses an address after munmap.
    pos = 0
    seen = []
    for event in events:
        if isinstance(event, str):
            pos = calls.index(event, pos) + 1
        else:
            pos = next(i for i in range(pos, len(calls)) if event.fullmatch(calls[i])) + 1
        seen.append(pos - 1)
    return seen


def layout(obj):
    source, base, scratch, total, length, offset = obj
    rounded = (total + 4095) & ~4095
    alias = base + offset
    if total != length + offset or offset != 4096 or (source | scratch | base) % 4096:
        raise ValueError(obj)
    return [
        re.compile(rf"mmap\(NULL, {length}, PROT_READ, MAP_SHARED, \d+, 0\) = {source:#x}"),
        f"mmap(NULL, {rounded}, PROT_NONE, MAP_PRIVATE|MAP_ANONYMOUS|MAP_NORESERVE, -1, 0) = {base:#x}",
        f"mremap({source:#x}, 0, {rounded-offset}, MREMAP_MAYMOVE|MREMAP_FIXED, {alias:#x}) = {alias:#x}",
        f"mmap({base:#x}, {offset}, PROT_READ|PROT_WRITE, MAP_PRIVATE|MAP_FIXED|MAP_ANONYMOUS, -1, 0) = {base:#x}",
        f"mprotect({base:#x}, {offset}, PROT_READ) = 0",
        f"madvise({alias:#x}, {length}, MADV_DONTNEED) = 0",
        f"munmap({scratch:#x}, 2097152) = 0",
        f"munmap({base:#x}, {rounded}) = 0",
        f"munmap({source:#x}, {length}) = 0",
    ]


def views(p):
    owners = [tuple(int(n, 0) for n in line.split()[1:]) for line in p.stderr.splitlines() if line.startswith("owner ")]
    observers = [tuple(map(int, line.split()[1:])) for line in p.stdout.splitlines() if line.startswith("view ")]
    if observers != [owner for owner in owners for _ in range(2)]:
        raise ValueError("the native owner and Rattle views differ")
    return owners


def validate(root, exe, strict):
    p, calls, allocs = trace(root, exe)
    owners = views(p)
    if (len(allocs) != 10 or [o[4] for o in owners] != [4097, 1, 4095, 4096, 2097189]
            or p.stdout.splitlines()[-5:] != [
                "error 0 0 22", "error 0 16777217 22", "error 1 4097 95", "error 2 4097 95", "error 3 1 2"]):
        raise ValueError((p, allocs))
    events = [event for obj in owners for event in layout(obj)]
    order = require(calls, *events)
    remaps = [c for c in calls if c.startswith("mremap(")]
    if len(remaps) != 6 or "EINVAL" not in remaps[-1] or sum("MADV_DONTNEED" in c for c in calls) != 5:
        raise ValueError("unexpected remap or advice")
    if not any(c.startswith("mmap(NULL, 68719476736, PROT_READ|PROT_WRITE, MAP_PRIVATE|MAP_ANONYMOUS|MAP_NORESERVE") for c in calls):
        raise ValueError("the production magazine reservation did not run")
    print("5 zero-copy mapped objects, 5 rejected inputs, host allocation/reallocation/free counts", allocs[-1])
    baseline, info = observed([exe], cwd=root)
    if baseline.returncode or len(views_text(baseline)) != 5:
        raise RuntimeError(baseline)
    print("mapping workload without strace", info, flush=True)
    for index, args in [(1, 1), (2, 1), (3, 1), (4, 1 if strict else 3), (5, 2)]:
        op = calls[order[index]].split("(", 1)[0]
        ordinal = sum(c.startswith(op + "(") for c in calls[:order[index]+1])
        observed_run, failed, _ = trace(root, exe, ["arg"] * args, (op, ordinal))
        fault, = [line for line in failed if "INJECTED" in line]
        if not fault.startswith(op + "(") or "ENOMEM" not in fault:
            raise ValueError(fault)
        if args == 1:
            check_rollback(observed_run, failed, index, fault)
        else:
            owner, = views(observed_run)
            changes = layout(owner)
            if not fault.startswith(changes[index].split(" = ")[0] + " = -1 ENOMEM"):
                raise ValueError(f"unexpected failure {fault}")
            changes[index] = fault
            require(failed, *changes)
        print("injected", fault, "outcome", ["", "rolled back", "errno propagated", "upstream accepted"][args])
    return calls, order


def views_text(p):
    return [row for row in p.stderr.splitlines() if row.startswith(b"owner ")]


def check_rollback(p, calls, index, fault):
    if p.stdout.strip() != "error 0 4097 95" or views(p):
        raise ValueError(p)
    source, = [m[1] for row in calls if (m := re.fullmatch(r"mmap\(NULL, 4097, PROT_READ, MAP_SHARED, \d+, 0\) = (0x\w+)", row))]
    reservation, = [row for row in calls if row.startswith("mmap(NULL, 12288, PROT_NONE, MAP_PRIVATE|MAP_ANONYMOUS|MAP_NORESERVE,")]
    if index == 1:
        if fault != reservation or any(line.startswith("mremap(") for line in calls):
            raise ValueError(calls[-8:])
        require(calls, reservation, f"munmap({source}, 4097) = 0")
    else:
        base = int(reservation.split(" = ")[1], 16)
        if not fault.startswith(layout((int(source, 16), base, 0, 8193, 4097, 4096))[index].split(" = ")[0] + " = -1 ENOMEM"):
            raise ValueError(fault)
        require(calls, reservation, fault, f"munmap({base:#x}, 12288) = 0", f"munmap({source}, 4097) = 0")


def experiment():
    original = release(PACKAGES, HOST_DEPS)
    with tempfile.TemporaryDirectory() as tmp:
        scratch = Path(tmp)
        corrected = checked(scratch, original)
        review = scratch / "review"
        shutil.copytree(CASE, review)
        pinned = CASE / "checked.json"
        if pinned.is_file():
            shutil.copyfile(pinned, review / "review.json")
        print("native mapping with checked mprotect", inventory(corrected[2]), flush=True)
        for strict, case, inputs in [(False, CASE, original), (True, review, corrected)]:
            with tempfile.TemporaryDirectory(prefix="mapping_", dir=WORKSPACE) as folder:
                root = Path(folder)
                validate(root, build(root, case, inputs), strict)


if __name__ == "__main__":
    experiment()
