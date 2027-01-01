"""Check the exact buffer retained on success, prefix-preserving error and input end."""
from collections import Counter
from dataclasses import dataclass
from hashlib import sha256
from random import Random
from struct import pack, Struct
import re
import subprocess

from miniz_trace import observe
import ruzstd_cases
from ruzstd_release import execute
import zstd_fallback_cases

REPLY = Struct("<B5Q")
LATE = {f"late-{cut}": 393216 for cut in (1, 4, 5, 19)}
LATE["direct-unfinished"] = 1966080


@dataclass(frozen=True)
class Case:
    name: str
    initial: int
    spare: int
    limit: int
    wire: bytes
    retained: bytes
    success: bool
    rest: int | None = None

    def request(self):
        if self.initial == self.limit == 0:
            raise ValueError("read bound must not underflow")
        return pack("<4Q", self.initial, self.initial + self.spare,
                    self.initial + self.limit - 1, len(self.wire)) + self.wire

    def consume(self, record):
        status, count, left, capacity, n, message = REPLY.unpack_from(record)
        begin = REPLY.size
        begin_data = begin + message
        end = begin_data + n
        error = bytes(record[begin:begin_data])
        data = record[begin_data:end]
        if (status != self.success or left > len(self.wire) or end > len(record)
                or (self.rest is not None and left != self.rest)
                or capacity < max(self.initial + self.spare, n)
                or (count, data) != (len(self.retained) if status else 0, b"y" * self.initial + self.retained)
                or (error and not error.startswith((b"init: ", b"zstd: "))) or bool(error) == self.success):
            raise ValueError((self.name, status, count, left, capacity, n, error[:72]))
        return record[end:]


def examples():
    # Preserve the cursor into the *next* frame on a complete first frame.
    rng = Random(14970)
    suffix = ruzstd_cases.frame(b"after")
    for n in (0, 1, 7, 8, 9, 31, 32, 33, 64, 8191, 8192, 8193, 131071, 131072, 131073, 262161):
        raw = rng.randbytes(n)
        wire = ruzstd_cases.frame(raw) + suffix
        for initial, spare in ((0, 0), (1, 0), (8, 1), (99, 31), (23, 32), (19, 33), (16, 8191),
                               (0, 8192), (23, 8193), (7, 65536)):
            for limit in sorted({max(0, n - 1), n, n + 1, 0, 1, 32, 1 << 32}):
                if initial or limit:
                    yield Case(f"retain-{n}-{initial}-{spare}-{limit}", initial, spare, limit, wire, raw[:limit],
                               True, len(suffix) if limit > n else None)
    for case in zstd_fallback_cases.samples():
        if case.name in LATE.keys() | {"invalid-block", "dictionary", "magic-2", "late-131073"}:
            yield Case(case.name, 0, 0, case.size + 1, case.wire, case.prefix, False)


def compare(programs):
    totals = Counter()
    digest = sha256()
    batch = []
    size = 0

    def flush():
        nonlocal size
        if not batch:
            return
        query = b"".join(case.request() for case in batch)
        expected = None
        for name, path in programs.items():
            for _ in range(2):
                result = execute(path, query)
                if expected is None:
                    expected = result
                    continue
                if result != expected:
                    a = memoryview(result)
                    for case in batch:
                        a = case.consume(a)
                    raise ValueError((name, "cursor or capacity differs", [c.name for c in batch][:3]))
        a = memoryview(expected)
        for case in batch:
            a = case.consume(a)
            totals["ok" if case.success else "error"] += 1
            totals["retained"] += len(case.retained)
        if a:
            raise ValueError("unclaimed reply")
        digest.update(expected)
        batch.clear()
        size = 0

    for case in examples():
        batch.append(case)
        size += len(case.wire)
        if size > 4 << 20 or not case.success:
            flush()
    flush()
    if totals["ok"] != 1008 or totals["error"] != 9:
        raise ValueError(("review the release read corpus", totals))
    return totals, digest.hexdigest()


def regression(work, cargo, baseline, app, gdb):
    # An unedited Rattle control returns the same diagnostic and cursor
    # yet has committed more bytes to the caller's vector. This includes
    # the single large frame that also exercises the reader's direct gate.
    symbol = "ruzstd::decoding::streaming_decoder::impl-Read-for-StreamingDecoder-READ-DEC::read#"
    names = subprocess.check_output(["nm", app], text=True)
    read, = re.findall(re.escape(symbol) + "[a-f0-9]+", names)
    if " T reader::decode\n" not in names:
        raise ValueError("missing reader")
    remaining = LATE.copy()
    for case in examples():
        if case.name not in LATE:
            continue
        query = case.request()
        expected = execute(cargo, query)
        if case.consume(memoryview(expected)):
            raise ValueError("extra reference data")
        raw = execute(baseline, query)
        at = REPLY.size + REPLY.unpack_from(expected)[5]
        before = remaining.pop(case.name)
        status, count, rest, _, length, n = REPLY.unpack_from(raw)
        if ((status, count, rest, length, n) != (0, 0, 0, before, at - REPLY.size)
                or raw[REPLY.size:at] != expected[REPLY.size:at]
                or len(raw) != at + length or not raw[at:].startswith(expected[at:]) or len(raw) <= len(expected)):
            raise ValueError((case.name, "recheck stock read schedule"))
        attempts = []
        if gdb:
            hits, observed = observe(work, app, gdb, query, {"read": (read, ["$rdx"])})
            if observed != expected or any(not s.startswith("read ") for s in hits):
                raise ValueError(("unexpected debugger response", case.name))
            attempts = [int(s.split()[1]) for s in hits]
            # The incompletely supplied block fails before producing
            # another byte. All prior reads of this one frame were full.
            wanted = [32]
            produced = 32
            while produced < len(case.retained):
                wanted.append(produced)
                produced *= 2
            wanted.append(min(produced, case.limit - produced))
            if attempts != wanted or produced != len(case.retained):
                raise ValueError((case.name, "wrong read offers", attempts, wanted))
        print(case.name, "bytes before", before, "after", len(case.retained), "requests", attempts, flush=True)
    if remaining:
        raise ValueError(("missing regressions", remaining))
