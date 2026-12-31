"""Check the calls, returned addresses and cleanup of memmap2 on 4 KiB Linux."""
from collections import Counter
import errno
import re
import subprocess

PAGE = 4096
FIRST = 3 * PAGE + 71
BIG = 9 * PAGE + 57
SMALL = PAGE + 9
OFFSET = 2 * PAGE + 833
LENGTHS = (0, 1, 2, PAGE - 834, PAGE - 833, PAGE - 832, PAGE - 1, PAGE, PAGE + 1, 8865, 5 * PAGE + 17)
TRACE = "mmap,mremap,mprotect,munmap,madvise,msync,mlock,munlock"
RW = "PROT_READ|PROT_WRITE"
ANON = f"{RW}, MAP_PRIVATE|MAP_ANONYMOUS, -1, 0"


def run(folder, program, runtime, args=(), *, inject=None, expected=b"ok\n", fds=()):
    log = folder / "trace"
    options = ["strace", "-yy", "-qq", "-e", "trace=" + TRACE, "-o", log]
    if inject:
        options.extend(["-e", "inject=" + inject])
    result = subprocess.run([*options, program, *args], capture_output=True, pass_fds=fds, timeout=30)
    text = log.read_text()
    if (result.returncode or result.stdout != expected or result.stderr or f"<{runtime}>" not in text
            or text.count("(INJECTED)") != int(inject is not None)):
        raise ValueError((result, inject, text[-1150:]))
    return text.splitlines()


class Calls:
    """The exact syscall sequence from a unique first request to process exit."""
    def __init__(self, lines, first):
        self.counts = Counter()
        self.sites = []
        starts = [i for i, line in enumerate(lines) if line.startswith(first)]
        self.index, = starts
        self.lines = lines
        self.counts.update(line.partition("(")[0] for line in lines[:self.index])

    def call(self, request, result="0"):
        line = self.lines[self.index]
        self.index += 1
        name = request.partition("(")[0]
        self.counts[name] += 1
        self.sites.append(f"{name}:error={{}}:when={self.counts[name]}")
        match = re.fullmatch(re.escape(request) + r"\s+= (" + result + ")", line)
        if not match:
            raise ValueError((line, request, result))
        return match[1]

    def address(self, request):
        value = int(self.call(request, "0x[0-9a-f]+"), 16)
        if not value or value % PAGE:
            raise ValueError(f"invalid mapped address {value:#x}")
        return value

    def done(self):
        if self.index != len(self.lines):
            raise ValueError(self.lines[self.index:])
        return self.sites


def check_anon(lines, failure=-1, code=None, split=False):
    first = f"mmap(NULL, {FIRST}, {ANON})"
    calls = Calls(lines, first)
    bad = rf"-1 {code} \([^()]*\)" + ("" if split else r" \(INJECTED\)")
    if failure == 0:
        calls.call(first, bad)
        return calls.done()
    base = calls.address(first)
    size = FIRST
    steps = [
        f"msync({base + PAGE:#x}, 184, MS_SYNC)",
        f"msync({base:#x}, {PAGE + 13}, MS_ASYNC)",
        f"madvise({base + 2 * PAGE:#x}, 48, MADV_RANDOM)",
    ]
    if not split:
        steps.append(f"madvise({base + 2 * PAGE:#x}, 48, MADV_NORMAL)")
    steps.extend([
        f"mlock({base:#x}, {FIRST})",
        f"munlock({base:#x}, {FIRST})",
        f"mprotect({base:#x}, {FIRST}, PROT_READ)",
        f"mprotect({base:#x}, {FIRST}, {RW})",
        f"mremap({base:#x}, {FIRST}, {BIG}, MREMAP_MAYMOVE)",
    ])
    for i, step in enumerate(steps, 1):
        if i == failure:
            calls.call(step, bad)
            break
        if step.startswith("mremap"):
            base = calls.address(step)
            size = BIG
        else:
            calls.call(step)
    else:
        shrink = f"mremap({base:#x}, {BIG}, {SMALL}, 0)"
        if failure == len(steps) + 1:
            calls.call(shrink, bad)
        else:
            calls.call(shrink, hex(base))
            size = SMALL
    calls.call(f"munmap({base:#x}, {size})")
    if failure == -1:
        empty = calls.address(f"mmap(NULL, 1, {ANON})")
        calls.call(f"munmap({empty:#x}, 1)")
    return calls.done()


def check_file(lines, fd, file, length):
    # The user's unaligned offset stays inside the first page, even
    # when the user-visible length is zero. Sizes here include that gap.
    delta = OFFSET % PAGE
    size = length + delta
    file_at = f"{fd}<{file}>, {OFFSET - delta:#x}"
    first = f"mmap(NULL, {size}, PROT_READ, MAP_SHARED, {file_at})"
    calls = Calls(lines, first)
    old = calls.address(first)
    new = calls.address(f"mremap({old:#x}, {size}, {BIG + delta}, MREMAP_MAYMOVE)")
    calls.call(f"mremap({new:#x}, {BIG + delta}, {SMALL + delta}, 0)", hex(new))
    calls.call(f"munmap({new:#x}, {SMALL + delta})")
    if length:
        for flag in ["MAP_PRIVATE", "MAP_SHARED"]:
            base = calls.address(f"mmap(NULL, {size}, {RW}, {flag}, {file_at})")
            skip = 0 if flag == "MAP_PRIVATE" else ((size - 1) // PAGE) * PAGE
            calls.call(f"msync({base + skip:#x}, {size - skip}, MS_SYNC)")
            calls.call(f"munmap({base:#x}, {size})")
    return calls.done()


def exercise(folder, name, program, runtime):
    sites = check_anon(run(folder, program, runtime))
    # Inject a different error at each recoverable call, using the
    # per-executable ordinal observed above. Validate every returned code
    # and, after failure, release of precisely the last valid mapping.
    codes = ["ENOMEM", "EIO", "EBADF", "EAGAIN", "EACCES", "EPERM", "EBUSY",
             "ENOSPC", "EINTR", "EFAULT", "EINVAL"]
    for i, code in enumerate(codes):
        injection = sites[i].format(code)
        trace = run(folder, program, runtime, inject=injection, expected=f"error {getattr(errno, code)}\n".encode())
        check_anon(trace, i, code)
    split = run(folder, program, runtime, ["split"], expected=b"error 14\n")
    check_anon(split, 8, "EFAULT", split=True)
    original = bytes((i * 31 + 13) % 251 for i in range(16 * PAGE))
    path = folder / "mapped-file"
    file_calls = 0
    for length in LENGTHS:
        path.write_bytes(original)
        before = bytearray(original)
        with path.open("r+b") as f:
            fd = f.fileno()
            args = ["file", str(fd), str(length)]
            trace = run(folder, program, runtime, args, expected=f"{length}\n".encode(), fds=(fd,))
            file_calls += len(check_file(trace, fd, path, length))
        if length:
            before[OFFSET + length - 1] ^= 127
        if path.read_bytes() != before:
            raise ValueError(f"{name} wrong shared or copy-on-write bytes at length {length}")
    for _ in range(3):
        worker = subprocess.run([program, "threads"], capture_output=True, timeout=30)
        if worker.returncode or worker.stderr or worker.stdout != b"16384\n":
            raise ValueError(worker)
    trace = run(folder, program, runtime, ["measure", "17"], expected=b"17\n")
    check_loop(trace, 17)
    print(name, "checked", len(sites), "anonymous operations,", len(codes), "injections, split VMA,",
          file_calls, "file operations, 49152 thread-local reads and 17 loop bodies", flush=True)


def check_loop(lines, rounds):
    # The uninstrumented timing uses the same loop. Ensure that each
    # iteration actually grew and shrank the original mapping.
    first = f"mmap(NULL, {FIRST}, {ANON})"
    index = next(i for i, line in enumerate(lines) if line.startswith(first))
    if len(lines) - index != rounds * 4:
        raise ValueError("unexpected operations during resize loop")
    for i in range(index, len(lines), 4):
        calls = Calls(lines[i:i+4], first)
        base = calls.address(first)
        grown = calls.address(f"mremap({base:#x}, {FIRST}, {BIG}, MREMAP_MAYMOVE)")
        calls.call(f"mremap({grown:#x}, {BIG}, {SMALL}, 0)", hex(grown))
        calls.call(f"munmap({grown:#x}, {SMALL})")
        calls.done()
