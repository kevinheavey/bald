"""Observe all native Zstd attempts without changing the public release calls."""
from pathlib import Path

from codec_proof import extract
from section_source import once
from shard_release import section
from zlib_split_source import decoder

CASE = Path(__file__).with_name("zstd_native")


def sources():
    text = decoder()
    return tuple(extract(text, name).removeprefix("pub ") for name in ("native_zstd", "streaming_zstd"))


def observe(source):
    """Add the streaming and bulk attempts as distinct sibling queries."""
    bulk, stream = sources()
    if source.count(bulk) != 1 or source.count(stream) != 1:
        raise ValueError("review native Zstd sources")
    stream = once(stream, "fn streaming_zstd(", "fn observed_stream(log: &mut Vec<u8>, ")
    stream = once(stream, "let written = out.len();", """let written = out.len();
        let mut request = 0;""")
    stream = once(stream, "out.try_reserve_exact((len - written).min(written.max(128 << 10)))",
                  """request = (len - written).min(written.max(128 << 10));
            out.try_reserve_exact(request)""")
    stream = once(stream, "let remaining = decoder.decompress_stream(", "let result = decoder.decompress_stream(")
    stream = once(stream, "written), &mut input).ok()?;", """written), &mut input);
        log_native(log, true, request, start, input.pos, written, result, &out);
        let remaining = result.ok()?;""")
    bulk = once(bulk, "fn native_zstd(", "fn observed_native(log: &mut Vec<u8>, ")
    bulk = once(bulk, "streaming_zstd(len, stream)", "observed_stream(log, len, stream)")
    call = "zstd_safe::decompress(&mut out, stream)"
    bulk = once(bulk, "(" + call + ".ok()?", """let result = zstd_safe::decompress(&mut out, stream);
    log_native(log, false, len, 0, 0, 0, result, &out);
    (result.ok()?""")
    k = "        15 => optional(streaming_zstd(size as usize, wire)),"
    source = once(source, k, k + """
        34 | 35 => {
            let mut log = Vec::new();
            let result = if c.op == 34 {
                observed_native(&mut log, size, wire)
            } else {
                observed_stream(&mut log, size as usize, wire)
            };
            let mut reply = optional(result);
            reply.bytes = log;
            reply
        }""")
    return "\n".join([source, (CASE / "observe.rs").read_text(), stream, bulk])


def library():
    native, stream = sources()
    gate = section(native, "if len < 4096", "    let mut out =")
    gate = once(gate, "stream.len()", "n")
    gate = once(gate, "return None;", "return 0;")
    gate = once(gate, "streaming_zstd(len, stream) } else { None", "2 } else { 0")
    log_max = section(stream, "DParameter::WindowLogMax(", ")").split("(")[-1]
    original = section(decoder(), "pub fn inflate(ch_type:", "\n}")
    direct = section(original, "(4 << 20..=", "\n            {")
    direct = once(direct, "stream.len()", "n")
    reserve = section(stream, "if written == out.capacity()", "            if out.capacity() > len")
    reserve = once(reserve, "out.capacity()", "capacity")
    reserve = once(reserve, "out.try_reserve_exact(", "return written + ")
    reserve = once(reserve, ").ok()?;", ";")
    reserve = reserve.replace("\n            ", "\n        ").rstrip() + "\n    }"
    stop = section(stream, "if remaining == 0", "\n    }")
    stop = once(stop, "stream.len()", "n")
    stop = stop.replace("input.pos", "pos").replace("out.len()", "made")
    stop = once(stop, "return (made == len).then_some(out);", "return if made == len { 0 } else { 2 };")
    stop = once(stop, "return None;", "return 4;")
    code = (CASE / "flow/lib.rt.in").read_text()
    size = section(extract(decoder(), "check_size"), "size >", " {")
    code = once(code, "@SIZE@", size)
    for name, value in [("WINDOW", log_max), ("BULK", gate.rstrip()), ("DIRECT", direct),
                        ("RESERVE", reserve), ("TERMINAL", stop.replace("\n        ", "\n    "))]:
        code = once(code, "@" + name + "@", value)
    return code


def stage(root):
    import inflate_check

    target = inflate_check.library(root, CASE / "flow", library(), edition=2024)
    inflate_check.client(root, "stream", CASE / "client.rs", ("flow",))
    return target
