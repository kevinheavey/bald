"""Extract the zlib member gates and the cursor updates from Bald."""
from pathlib import Path

from codec_proof import extract
import inflate_check
from section_source import once
from shard_release import section
from zlib_split_source import decoder

CASE = Path(__file__).with_name("zlib_members")


def library():
    text = decoder()
    minimum, = (s for s in text.splitlines() if s.startswith("const FAST_ZLIB_MIN:"))
    limit = section(extract(text, "check_zlib_size"), "size >", " {\n        return Err")
    limit = once(limit, "stream.len()", "compressed")
    native = extract(text, "native_zlib").split(" {\n")[1].split("\n}")[0].strip()
    native = once(native, "libdeflater::Decompressor::new().zlib_decompress(stream, out).ok()", "written")
    if native.count("out.len()") != 2:
        raise ValueError("review native decoder acceptance")
    native = native.replace("out.len()", "room")
    fast = section(extract(text, "fast_zlib_member"), "(status ==", "\n}")
    fast = once(fast, "status == zlib_rs::Status::StreamEnd", "z.0 == END")
    fast = once(fast, "decoder.total_in() as usize", "z.1")
    fast = once(fast, "decoder.total_in()", "z.1")
    fast = once(fast, "decoder.total_out() as usize", "z.2")
    mini = section(extract(text, "zlib_member"), "if status !=", "\n    Ok(")
    mini = once(mini, "TINFLStatus::Done", "DONE")
    mini = once(mini, 'Err(literal("invalid or truncated zlib stream"))', "(2, 0, 0)")
    code = (CASE / "members/lib.rt.in").read_text()
    for key, val in [("MIN_DECL", "pub " + minimum), ("SIZE_CHECK", "!(" + limit + ")"),
                     ("NATIVE", native), ("FAST_DECISION", fast), ("MINIZ", mini)]:
        code = once(code, key, val)
    loop = extract(text, "inflate_zlib")
    update = section(loop, "        written +=", "\n    if written !=")
    return once(code, "CURSORS", once(update, "written == out.len()", "written == size"))


def stage(root):
    return inflate_check.library(root, CASE / "members", library(), edition=2024)


def observe(source):
    """Leave the original functions in place and add one sibling query."""
    text = decoder()

    def checked(name):
        f = extract(text, name).removeprefix("pub ")
        if source.count(f) != 1:
            raise ValueError(("review the decoder", name))
        return f

    # Cross-check both the manually logged native result and the status
    # constants by running the original entry point on every sample.
    checked("native_zlib")
    fast = once(checked("fast_zlib_member"), "fn fast_zlib_member(", "fn observe_fast(log: &mut Vec<u8>, ")
    fast = once(fast, ".ok()?;", """;
    record_fast(log, stream, out, &decoder, status);
    let status = status.ok()?;""")
    fallback = once(checked("zlib_member"), "fn zlib_member(", "fn observe_member(log: &mut Vec<u8>, ")
    fallback = once(fallback, "fast_zlib_member(stream, out)", "observe_fast(log, stream, out)")
    fallback = once(fallback, "    if status !=", """    let code = (status as i32 + 4) as u8;
    record_member(log, stream, out, (2, code, consumed, produced), 0, None);
    if status !=""")
    loop = once(checked("inflate_zlib"), "fn inflate_zlib(", "fn observe_inflate_zlib(log: &mut Vec<u8>, ")
    loop = once(loop, "native_zlib(stream,", "observe_native(log, stream,")
    loop = once(loop, "zlib_member(stream,", "observe_member(log, stream,")
    k = "        3 => answer(inflate_zlib(size, wire)),"
    source = once(source, k, k + "\n        32 => observed_bfd(size, wire),")
    return "\n".join([source, (CASE / "observe.rs").read_text(), fast, fallback, loop])


def driver():
    text = extract(decoder(), "zlib_member")
    init = section(text, "    let mut state =", "    if status !=")
    core = "    use miniz_oxide::inflate::core::{DecompressorOxide, decompress, inflate_flags};"
    if text.count(core) != 1:
        raise ValueError("review miniz imports")
    return once((CASE / "client.rs").read_text(), "    // FALLBACK", core + "\n" + init.rstrip())


def complete(root, labels):
    import miniz_source

    miniz_source.annotate(miniz_source.stage(root, labels))
    inflate_check.client(root, "bfd", CASE / "client.rs", ("members", "miniz_oxide"), CASE / "proofs")
    (root / "bfd/src/main.rs").write_text(driver())
