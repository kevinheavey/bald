"""Observe both the SIMD search in the pool and the checked traversal of its layout."""
from collections import Counter
import json

from adler_assembly import SYMBOL, groups
from miniz_trace import observe
from shard_cases import SHARD
import shard_trace
from zlib_split_cases import observations, request


def trace(work, gdb, guest, strict, case, observed, pieces):
    n = len(pieces)
    search = "memchr::memmem::searcher::searcher_kind_"
    scans = {search + "avx2": n - 1, search + "sse2": 0}
    for query, calls in [
        (observations(case), {"parcodec::observe": 1, "parcodec::sharded_zlib": 0, "parcodec::deflate_piece": 0}),
        (case, {"parcodec::observe": 0, "parcodec::sharded_zlib": 1, "parcodec::deflate_piece": n,
                "zlib_rs::adler32::avx2::adler32_avx2": n, "zlib_rs::adler32::adler32_combine": n}),
    ]:
        shard_trace.observe(work, gdb, "rattle_unproved", guest, query, {**scans, **calls})

    targets = {
        "plan": ("zparts::plan", []),
        "piece": ("combine::deflate_piece", ["$rsi", "$rcx", "$r8"]),
        "adler": ("adler::packed::adler32_avx2_help", ["(unsigned long)$rsi & 31", "$rdx"]),
        "packed": (SYMBOL, ["$rcx"]),
        "finish": ("combine::finish", []),
    }
    data = request(3, case.size, case.wire, observed, case.threads)
    hits, result = observe(work, strict, gdb, data, targets)
    if result != (b"\0" if case.code else b"\1" + case.plain):
        raise ValueError(("strict traversal response", case.name))
    events = iter(hits)

    def expect(event):
        got = next(events, None)
        if got != event:
            raise ValueError((case.name, event, got))

    expect("plan")
    for i, compressed in enumerate(pieces):
        size = min(SHARD, case.size - i * SHARD)
        expect(f"piece {len(compressed)} {size} {int(i + 1 == n)}")
        key, address, length = next(events, "").split()
        if key != "adler" or int(length) != size or not 0 <= int(address) <= 31:
            raise ValueError(("checksum span", case.name, i))
        for width in groups(size, int(address)):
            expect(f"packed {width}")
    expect("finish")
    expect(None)
    print(json.dumps(dict(strict=case.name, hits=Counter(h.split()[0] for h in hits))), flush=True)
