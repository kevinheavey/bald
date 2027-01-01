"""Compare the same decoder on original and checked x86-64 paths without instrumenting either."""
import miniz_trace
from zlib_lld_cases import MINIZ
import zlib_member_cases as bfd


TRACE = {
    "large-4294967297-0-0": 0,
    "large-4294967296-0-0": 1,
    "pad-4096-511-4096-0": 4,
    "pad-4096-512-4096-0": 0,
    "pad-4096-512-4095-0": 3,
    "pad-4096-512-4096-1": 3,
    "grow-262144-exact": 10,
    "grow-262144-under": 10,
    "grow-262144-early": 10,
    "grow-4194317-exact": 11,
}
DECODE = "miniz_oxide::inflate::core::decompress_with_limit"


def steps(hits, case, decoders, checked):
    expected = ["inflate"]
    if not checked:
        if bfd.NATIVE in decoders:
            expected.append("native")
        if bfd.FAST in decoders:
            expected += ["fast", "inflate_uninit"]
    repeat = TRACE[case.name]
    if repeat:
        expected.append("bounded")
    if hits[:len(expected)] != expected or len(hits) != len(expected) + repeat:
        raise ValueError((case.name, "different dispatch", hits, expected))
    calls = []
    n, limit = len(case.wire), case.size
    previous, pos, length, end = n, 0, min(limit, 2 * n), None
    for item in hits[len(expected):]:
        name, *fields = item.split()
        at, left, size, start, maximum, flags = map(int, fields)
        if end is None:
            end = at + n
        if (name != "call" or at + left != end or left > previous or
                (size, start, maximum, flags) != (length, pos, (1 << 64) - 1, 5)):
            raise ValueError((case.name, "different miniz slice", item))
        previous, pos, length = left, length, min(limit, length * 2)
        calls.append((left, size, start))
    return calls


def trace(work, gdb, guest, app, case, public, query, answer, calls, path):
    # Entry registers for the compressed suffix pointer and length,
    # mutable output length and cursor. The last arguments on the
    # stack are the limit in core and the two inflate flags.
    inner = (DECODE, ["$rsi", "$rdx", "$r8", "$r9", "*(long*)($rsp+8)", "*(long*)($rsp+16)"])
    raw, observed = miniz_trace.observe(work, guest, gdb, case.request(), {
        "inflate": ("parcodec::inflate", []),
        "native": ("libdeflate_sys::libdeflate_zlib_decompress::adapter", []),
        "fast": ("parcodec::fast_zlib_member", []),
        "inflate_uninit": ("zlib_rs::stable::impl-Inflate::decompress_uninit", []),
        "bounded": ("miniz_oxide::inflate::decompress_to_vec_inner", []),
        "call": inner,
    }, pool_case=case)
    strict, got = miniz_trace.observe(work, app, gdb, query, {
        "inflate": ("dispatch::inflate", []),
        "bounded": ("miniz_oxide::inflate::bounded::decompress_to_vec_inner", []),
        "call": inner,
    })
    decoders = [call.kind for call in calls]
    a = steps(raw, case, decoders, False)
    b = steps(strict, case, decoders, True)
    if public != observed or got != answer or a != b or bool(a) != (path == MINIZ):
        raise ValueError((case.name, "different miniz growth", a, b))
    print(case.name, "matching calls", a, flush=True)
