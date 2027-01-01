"""Observe the original reader's adapters and the checked Rattle retries."""
import re
import subprocess

from miniz_trace import observe
import ruzstd_strict
import zstd_native_cases as native
import zstd_native_trace
import zstd_replay as replay


TRACE = {
    "huge-4294967296", "huge-4294967297", "no-frame-1", "at-bound", "past-bound", "past-skip",
    "after-bound", "all-skips", "invalid-block", "skip-cut-15", "sum-31", "late-1",
    "window-104-524289", "window-105-524289", "gate-4194304--1", "gate-4194304-0",
    "direct-native", "direct-checksum", "direct-second", "direct-small", "direct-large",
    "direct-unfinished", "direct-broken-skip", "direct-junk",
    "weights-4096-255", "weights-4096-256", "weights-131072-257", "weights-131072-258",
    "weights-4194304-256", "weights-4194304-257-checksum", "weights-4194304-258",
    "literal-4096-one_extra", "literal-131072-unbalanced", "literal-131072-one_padding",
    "literal-4194304-one_extra-checksum", "literal-4194304-unbalanced", "literal-4194304-one_padding",
}
DEC = "ruzstd::decoding::frame_decoder::impl-FrameDecoder::"


def targets(app):
    names = subprocess.check_output(["nm", app], text=True)
    direct = DEC + "decode_all"
    body = subprocess.check_output(["objdump", "-d", "--no-show-raw-insn", "--disassemble=" + direct, app],
                                   text=True)
    # Both ruzstd entry points reset a FrameDecoder. Identify the other
    # monomorphization using the actual call from decode_all.
    resets = set(re.findall(re.escape(DEC) + r"reset#[a-f0-9]+", names))
    fixed, = [name for name in resets if "<" + name + ">" in body]
    stream, = resets - {fixed}
    if "zstd_sys::" in names or " T progress::replay\n" not in names or " T flow::path\n" not in names:
        raise ValueError("review strict Zstd path")
    prefix = "ruzstd::decoding::streaming_decoder::impl-Read-for-StreamingDecoder-READ-DEC::read#"
    read, = re.findall(re.escape(prefix) + "[a-f0-9]+", names)
    return {
        "path": ("flow::path", []),
        "read": (read, ["$rdx"]),
        "direct": (direct, ["$rdx", "$r8"]),
        "stream": (stream, ["*(long*)(*(long*)$rsi+8)"]),
        "check": ("progress::replay", []),
    }


def machine(app):
    ruzstd_strict.machine(app)
    targets(app)


def commands(case, observation):
    n = len(case.wire)
    route = native.native(case.size, n) if observation.route >= 2 else 0
    native_calls = zstd_native_trace.calls(observation.calls, route, case.size, n)
    calls = ["path"]
    if observation.fixed:
        calls.append(f"direct {n} {case.size}")
    start = 0
    i = 0
    for (code, pos, _, _), (end, _) in zip(observation.rows, observation.cuts, strict=True):
        if code != replay.SKIP:
            calls.append(f"stream {n - start}")
        calls.extend(f"read {want}" for want, _, _ in observation.reads[i:end])
        i = end
        start = pos
    if observation.terminal is not None:
        calls.append("check")
    return native_calls, calls


def trace(work, guest, app, gdb, case, observation, strict):
    native_hits, _ = observe(work, guest, gdb, case.request(), zstd_native_trace.targets(), pool_case=case)
    hits, answer = observe(work, app, gdb, observation.request, strict)
    expected = commands(case, observation)
    if (native_hits, hits) != expected or answer != observation.expected:
        raise ValueError((case.name, native_hits, hits, expected, answer == observation.expected))
    print(case.name, native_hits, hits, flush=True)
