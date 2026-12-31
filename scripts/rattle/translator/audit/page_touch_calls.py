"""Linux observations for the two real page-population loops."""
import errno
import os
from pathlib import Path
import re
import subprocess
import tempfile

PAGE = 4096
CHUNK = 256 << 10
FRESH = 2 << 20
BLOCK = 32 << 20


def data_ranges(fd, length):
    """On tmpfs, read the allocated ranges *before* touching the file data."""
    if os.fstat(fd).st_size != length:
        raise ValueError("wrong final file size")
    ranges = []
    at = 0
    while at < length:
        try:
            start = os.lseek(fd, at, os.SEEK_DATA)
        except OSError as exc:
            if exc.errno != errno.ENXIO:
                raise
            break
        end = os.lseek(fd, start, os.SEEK_HOLE)
        if not at <= start < end <= length:
            raise ValueError("invalid data range")
        ranges.append((start, end))
        at = end
    return ranges


def prepare(fd, length, case):
    os.ftruncate(fd, length)
    contents = bytearray(length)
    before = []
    after = [(0, length)]
    if case == "cancel":
        after = []
    if case == "reused":
        # Two full holes, a partially filled chunk, one stored zero chunk
        # and a nonzero partial tail. Both nonzero chunks need advice.
        if length != CHUNK * 4 + 17:
            raise ValueError("unexpected reused size")
        dirty = CHUNK + 3 * PAGE
        contents[dirty + 17] = 0x9b
        contents[-1] = 0x3e
        before = [(dirty, dirty + PAGE), (3 * CHUNK, length)]
        after = [(CHUNK, 2 * CHUNK), (3 * CHUNK, length)]
        for start, end in before:
            if os.pwrite(fd, contents[start:end], start) != end - start:
                raise ValueError("short write of test data")
    if data_ranges(fd, length) != before:
        raise ValueError("need a tmpfs with accurate SEEK_DATA and SEEK_HOLE")
    return contents, after


def calls(lines, case, amount, base):
    """Match target VMAs by the returned address. Ignore unrelated runtime maps."""
    hints = []
    for line in lines:
        if "MADV_POPULATE_WRITE" in line:
            match = re.fullmatch(r"madvise\((0x[0-9a-f]+), (\d+), MADV_POPULATE_WRITE\)\s+= 0", line)
            if not match:
                raise ValueError(f"failed page advice {line}")
            hints.append((int(match[1], 16) - base, int(match[2])))
    requested = [(CHUNK, CHUNK), (4 * CHUNK, 17)] if case == "reused" else []
    if sorted(hints) != requested:
        raise ValueError(f"changed population advice {case} {hints}")
    if case == "arena":
        mapping = rf"mmap\(NULL, {BLOCK + FRESH}, PROT_READ\|PROT_WRITE, MAP_PRIVATE\|MAP_ANONYMOUS, -1, 0\)\s+= 0x[0-9a-f]+"
        if sum(bool(re.fullmatch(mapping, line)) for line in lines) != amount:
            raise ValueError("missing arena mapping")
        return requested
    if base <= 0 or base % PAGE:
        raise ValueError("invalid file mapping address")
    span = amount + (16 * PAGE if case == "grow" else 0)
    mapping = rf"mmap\(NULL, {span}, PROT_READ\|PROT_WRITE, MAP_SHARED, \d+, 0\)\s+= {base:#x}"
    if sum(bool(re.fullmatch(mapping, line)) for line in lines) != 1:
        raise ValueError("missing writable shared file mapping")
    remaps = [line for line in lines if line.startswith(f"mremap({base:#x}, ")]
    shrink = rf"mremap\({base:#x}, {span}, {amount}, 0\)\s+= {base:#x}"
    if len(remaps) != int(case == "grow") or any(not re.fullmatch(shrink, line) for line in remaps):
        raise ValueError(f"unexpected remap {remaps}")
    if sum(bool(re.fullmatch(rf"munmap\({base:#x}, {amount}\)\s+= 0", line)) for line in lines) != 1:
        raise ValueError("file mapping was not released")
    return requested


def check(binary, case, workers, amount):
    with tempfile.TemporaryDirectory(dir="/dev/shm") as directory:
        root = Path(directory)
        with (root / "subject").open("x+b", buffering=0) as subject:
            fd = subject.fileno()
            if case != "arena":
                contents, expected = prepare(fd, amount, case)
            command = ["strace", "-ff", "-qq", "-o", "memory", "-e", "trace=mmap,madvise,mremap,munmap",
                       binary, case, str(workers), str(amount)]
            run = subprocess.run(command, cwd=root, text=True, capture_output=True, timeout=40, check=False)
            fields = run.stdout.split()
            if (run.returncode or run.stderr or len(fields) != 4
                    or fields[:3] != [case, str(workers), str(amount)]):
                raise ValueError(f"unexpected {case} worker result {run}")
            lines = [line for p in root.glob("memory.*") for line in p.read_text().splitlines()]
            if case == "arena":
                resident = int(fields[3])
                if resident != amount * (BLOCK // PAGE):
                    raise ValueError("wrong number of private resident pages")
                calls(lines, case, amount, 0)
                return dict(case=case, workers=workers, blocks=amount, private_pages=resident)
            hints = calls(lines, case, amount, int(fields[3], 16))
            seen = data_ranges(fd, amount)
            if seen != expected or os.pread(fd, amount, 0) != contents:
                raise ValueError(f"unexpected pages or file data for {case} {seen} vs {expected}")
            return dict(case=case, workers=workers, length=amount, allocated=seen, advice=hints)


def exercise(binary):
    if os.sysconf("SC_PAGE_SIZE") != PAGE or any(os.getenv(k) for k in ["LD_PRELOAD", "LD_AUDIT"]):
        raise ValueError("need a clean loader and 4 KiB pages")
    sizes = [("arena", 1), ("arena", 2), ("fresh", 1), ("fresh", PAGE), ("fresh", PAGE + 1),
             ("fresh", FRESH * 3 + 7), ("defer", FRESH + 31), ("grow", FRESH + 1337),
             ("cancel", FRESH + 1), ("reused", CHUNK * 4 + 17)]
    return [check(binary, case, workers, amount) for workers in (1, 4) for case, amount in sizes]
