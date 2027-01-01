"""Check the actual zstd-sys stream parameters and buffer positions at the adapter."""
import miniz_trace


TRACE = {
    "window-104-524289-14", "window-105-131072-15", "stream-padded-15", "stream-padded-cut-14",
    "gate-131072-16383-14", "gate-131072-16384-14", "skip-0-14", "checksum-31-14",
    "bulk-4194305-14", "bulk-checksum-4194305-14", "large-4294967297-14", "under-131072-15",
    "checked-4096-14",
}


def calls(log, route, size, n):
    if route == 1:
        return [f"bulk {size} {n}"]
    if route == 2:
        inputs = [f"stream {x.capacity} {x.written} {n} {x.start}" for x in log]
        return ["create", "init", "set 100 23", *inputs, "free"]
    return []


def targets():
    # Linux x86-64 C ABI, ZSTD_inBuffer and ZSTD_outBuffer have a
    # pointer, size_t size and size_t pos in that order.
    regs = [f"*(long*)($r{r}+{n})" for r in ("si", "dx") for n in (8, 16)]
    return {
        "create": ("zstd_sys::ZSTD_createDCtx::adapter", []),
        "init": ("zstd_sys::ZSTD_initDStream::adapter", []),
        "set": ("zstd_sys::ZSTD_DCtx_setParameter::adapter", ["$esi", "$edx"]),
        "bulk": ("zstd_sys::ZSTD_decompress::adapter", ["$rsi", "$rcx"]),
        "stream": ("zstd_sys::ZSTD_decompressStream::adapter", regs),
        "free": ("zstd_sys::ZSTD_freeDCtx::adapter", []),
    }


def trace(work, guest, gdb, case, log, route):
    hits, _ = miniz_trace.observe(work, guest, gdb, case.request(), targets(), pool_case=case)
    expected = calls(log, route, case.size, len(case.wire))
    if hits != expected:
        raise ValueError((case.name, "native C buffer or parameter", hits, expected))
    print(case.name, hits, flush=True)
