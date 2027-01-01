"""Keep the original vector-growth loop and replay the LLD choices over decoder observations."""
from pathlib import Path

import inflate_check
import miniz_source
from section_source import checked, once
from shard_release import section
import zlib_member_source as bfd

CASE = Path(__file__).with_name("zlib_lld")
WITH_ALLOC = '#[cfg(feature = "with-alloc")]'
PARTIAL = """    ensures size { (v : _) → result ≡ Ok v → length v ≤ LIMIT }
    ensures status { (e : _) → result ≡ Err e → e.status ≡ types.inflate-TINFLStatus.Done → ⊥ }
    ensures error { (e : _) → result ≡ Err e → specs.Growth (length input.now) LIMIT (length e.output) }"""


def bounded(src):
    # Keep the release feature gates in the .rs parent. The .rt child
    # contains only code selected by with-alloc. Every caller, including
    # the original unit tests, now reaches the annotated functions.
    mod = src / "inflate/mod.rs"
    code = checked(mod, "dc93fc75a674792e9bbe52efb9695da5b642656d4311b4a8986d675f0dead2e2")
    chunks = ["""#![dialect(Rust)]
use super::{DecompressError, TINFLStatus};
use super::core::{decompress, inflate_flags, DecompressorOxide};
use crate::alloc::{boxed::Box, vec, vec::Vec};"""]
    for name in ("decompress_error", "decompress_to_vec_inner", "decompress_to_vec_zlib_with_limit"):
        public = name.endswith("with_limit")
        attr = ("#[inline]\n" if public else "") + WITH_ALLOC + "\n"
        signature = ("pub " if public else "") + "fn " + name + "("
        raw = section(code, attr + signature, "\n}") + "\n}"
        head, body = raw.removeprefix(attr).split(" {\n", 1)
        replace = WITH_ALLOC + "\n" + ("pub " if public else "") + "use bounded::" + name + ";"
        if name == "decompress_error":
            prefix = "#[total]\npub(super) "
            spec = "    ensures { result ≡ Err (record { status = status; output = output; }) }"
            replace = WITH_ALLOC + "\nmod bounded;\n" + replace
        else:
            prefix = "#[inline]\n#[partial]\n" if public else "#[partial]\npub(super) "
            spec = PARTIAL.replace("LIMIT", "max_size" if public else "max_output_size")
        chunks.append(prefix + head + "\n" + spec + "\n{\n" + body)
        code = once(code, raw, replace)
    mod.write_text(code)
    mod.with_name("bounded.rt").write_text("\n\n".join(chunks) + "\n")


def annotations(root):
    from adler_vector_source import merge

    parts = [("specs", "Lib", "Growth"), ("proofs", "Invariants", "Loop"), ("proofs", "Lib", "Bounded")]
    for folder, name, addition in parts:
        dest = folder + "/" + name + ".antt"
        (root / dest).write_text(merge((miniz_source.CASE / dest).read_text(), CASE / (addition + ".antt")))


def selection():
    original = section(bfd.decoder(), "pub fn inflate(ch_type:", "\n}") + "\n}"
    arm = section(original, "        ELFCOMPRESS_ZLIB => {", "        ELFCOMPRESS_ZSTD => {")
    return original, arm


def observe(source):
    """Add a sibling to the untouched public call and record all three paths."""
    original, arm = selection()
    if source.count(original) != 1:
        raise ValueError("review the full LLD inflate call")
    source = bfd.observe(source)
    arm = once(arm, "native_zlib(stream, &mut out)", "observe_native(log, stream, &mut out)")
    arm = once(arm, "fast_zlib_member(stream, &mut out)", "observe_fast(log, stream, &mut out)")
    arm = once(arm, "        ELFCOMPRESS_ZLIB => {", "    let bytes = {")
    call = "miniz_oxide::inflate::decompress_to_vec_zlib_with_limit(stream, size as usize)"
    arm = once(arm, call, """let result = """ + call + """;
            let (code, data) = match &result {
                Ok(bytes) => (4, bytes),
                Err(e) => ((e.status as i32 + 4) as u8, &e.output),
            };
            record_member(log, stream, data, (2, code, 0, data.len()), 0, None);
            result""")
    checks = original[original.index("    if bytes.len() as u64 != size"):]
    body = """fn observe_lld(log: &mut Vec<u8>, size: u64, stream: &[u8]) -> Result<Vec<u8>> {
    check_size(size)?;
""" + arm.rstrip() + ";\n" + checks
    key = "        2 => answer(inflate(c.codec, size, wire)),"
    source = once(source, key, key + """
        33 => {
            let mut log = Vec::new();
            let mut r = answer(observe_lld(&mut log, size, wire));
            r.bytes = log;
            r
        }""")
    return source + "\n" + body + "\n"


def library():
    original, arm = selection()
    if "    check_size(size)?;" not in original:
        raise ValueError("review outer ceiling")
    size = section(bfd.extract(bfd.decoder(), "check_size"), "    if size >", "\n        return")
    fixed = section(arm, "(FAST_ZLIB_MIN..=", "\n            {")
    fixed = once(fixed, "stream.len()", "compressed")
    counts = section(arm, "if let Some((_, written))", "\n                {")
    counts = once(counts, "fast_zlib_member(stream, &mut out)", "members::fast_zlib_member(z)")
    counts = once(counts, "\n                    &&", "\n            &&")
    call = section(arm, "miniz_oxide::", "\n                .map_err")
    # The checked program retains full error outputs alongside the
    # diagnostic. The 64-bit target makes size conversion infallible.
    code = (CASE / "dispatch/lib.rt.in").read_text()
    for key, body in [("SIZE_CHECK", size), ("GATE", fixed), ("FAST", counts), ("DECODE", call)]:
        code = once(code, "@" + key + "@", body)
    return code


def stage(root, src):
    miniz_source.annotate(src)
    bounded(src)
    annotations(src.parent)
    bfd.stage(root)
    inflate_check.library(root, CASE / "dispatch", library(), ("members", "miniz_oxide"), edition=2024)
    inflate_check.client(root, "lld", CASE / "client.rs", ("dispatch", "miniz_oxide"), CASE / "proofs")
