"""Check both views by address. Exercise real and injected kernel failures."""
from memmap_trace import PAGE, Calls, run
from measure import measure

SIZES = (1, PAGE - 1, PAGE, PAGE + 1, 2 * PAGE + 19, 2**21 - 1, 2**21, 2**21 + 23)
FAULTS = {1: "EFAULT", 2: "ENOMEM", 3: "EAGAIN", 4: "ENOMEM", 5: "EACCES"}


def check(lines, path, fd, length, offset, *, private=False, fault=0, rounds=0):
    """The order of unmaps distinguishes an early return from a live alias."""
    flags = "MAP_PRIVATE" if private else "MAP_SHARED"
    first = f"mmap(NULL, {length + PAGE}, PROT_READ, {flags}, {fd}<{path}>, 0)"
    calls = Calls(lines, first)
    source = calls.address(first)
    release = f"munmap({source:#x}, {length})"
    extent = (length + PAGE - 1) // PAGE * PAGE
    total = offset + extent
    reserve = f"mmap(NULL, {total}, PROT_NONE, MAP_PRIVATE|MAP_ANONYMOUS|MAP_NORESERVE, -1, 0)"
    bad = rf"-1 {FAULTS.get(fault)} \([^()]*\) \(INJECTED\)"
    shrink = f"mremap({source:#x}, {length + PAGE}, {length}, 0)"
    if fault == 1:
        calls.call(shrink, bad)
        calls.call(f"munmap({source:#x}, {length + PAGE})")
        return calls.done()
    calls.call(shrink, hex(source))
    if fault == 2:
        calls.call(reserve, bad)
        calls.call(release)
        return calls.done()
    for _ in range(rounds or 1):
        base = calls.address(reserve)
        if base < source + extent and source < base + total:
            raise ValueError("overlapping source and reservation")
        target = base + offset
        alias = f"mremap({source:#x}, 0, {extent}, MREMAP_MAYMOVE|MREMAP_FIXED, {target:#x})"
        header = (f"mmap({base:#x}, {offset}, PROT_READ|PROT_WRITE, "
                  "MAP_PRIVATE|MAP_FIXED|MAP_ANONYMOUS, -1, 0)")
        remap = r"-1 EINVAL \([^()]*\)" if private else hex(target)
        calls.call(alias, bad if fault == 3 else remap)
        # The production code tries both calls before checking either result.
        calls.call(header, bad if fault == 4 else hex(base))
        unmap = f"munmap({base:#x}, {total})"
        if private or fault in (3, 4):
            calls.call(unmap)
            calls.call(release)
            return calls.done()
        calls.call(f"mprotect({base:#x}, {offset}, PROT_READ)", bad if fault == 5 else "0")
        if not rounds:
            calls.call(release)
        calls.call(unmap)
    if rounds:
        calls.call(release)
    return calls.done()


def exercise(folder, programs, runtime):
    path = folder / "blob"
    original = bytes((i * 31 + 13) % 251 for i in range(max(SIZES) + PAGE))
    path.write_bytes(original)
    with path.open("rb") as f:
        fd = f.fileno()

        def test(program, length, offset, *, private=False, fault=0, inject=None, rounds=0):
            # A failed mprotect is ignored by the production function. Verify
            # the observed success as well as the actual protection failure.
            mode = "private" if private else "fail" if fault in (2, 3, 4) else "shared"
            if fault == 1:
                mode = "resize_error"
            args = ["measure" if rounds else mode, str(fd), str(length), str(offset), str(rounds)]
            trace = run(folder, program, runtime, args, inject=inject,
                        expected=f"{rounds}\n".encode() if rounds else b"ok\n", fds=(fd,))
            return check(trace, path, fd, length, offset, private=private, fault=fault, rounds=rounds)

        for name, program in programs.items():
            counts = {"shared": 0, "private": 0, "faults": 0}
            for length in SIZES:
                for offset in (PAGE, 3 * PAGE):
                    sites = test(program, length, offset)
                    counts["shared"] += len(sites)
                    counts["private"] += len(test(program, length, offset, private=True))
                    if length in (1, 2**21 + 23):
                        for i, error in FAULTS.items():
                            counts["faults"] += len(test(program, length, offset,
                                                         fault=i, inject=sites[i].format(error)))
            timed = test(program, max(SIZES), PAGE, rounds=17)
            if len(timed) != 3 + 5 * 17 or path.read_bytes() != original:
                raise ValueError("changed input or missing timed iterations")
            print(name, "checked 16 shared, 16 private, 20 injected and 17 timed aliases. Syscalls",
                  counts, "and", len(timed), "with timing arguments", flush=True)

        rounds = 15000
        measure(programs, f"{rounds}\n".encode(),
                args=["measure", str(fd), str(max(SIZES)), str(PAGE), str(rounds)], fds=(fd,))
        if path.read_bytes() != original:
            raise ValueError("changed input during timing")
