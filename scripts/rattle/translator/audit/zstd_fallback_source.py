"""Tie Zstd fallback observations and the strict replay to Bald's release reader."""
from pathlib import Path
import shutil
from textwrap import dedent, indent

import dwarf_source
import inflate_check
import ruzstd_strict
from section_source import once
from shard_release import section
from zlib_split_source import decoder
import zstd_native_source as native
import zstd_reader

CASE = Path(__file__).with_name("zstd_fallback")
ENTRY = "        ELFCOMPRESS_ZSTD => {"
DIRECT = "ruzstd::decoding::FrameDecoder::new().decode_all(stream, &mut out)"
START = "let dec = ruzstd::decoding::StreamingDecoder::new(&mut rest)"
LIMIT = zstd_reader.LIMIT
READ = "dec.take(" + LIMIT + ").read_to_end(&mut out)"
ERROR = '.map_err(|e| msg(format!("zstd: {e}")))?;'
SKIP = '.context("truncated zstd skippable frame")?;'


def original():
    whole = section(decoder(), "pub fn inflate(ch_type:", "\n}") + "\n}"
    arm = section(whole, ENTRY, "        other => return Err")
    if not all(arm.count(k) == 1 for k in (DIRECT, START + ERROR, READ + ERROR, SKIP)):
        raise ValueError("review release Zstd call sequence")
    return whole, arm


def progress():
    _, arm = original()
    literal = section(arm, "if let Some(header) = rest.get(..8)", "\n                    rest =")
    literal = literal.replace("\n            ", "\n")
    for offset in (0, 4):
        literal = once(literal, f"Le::get_at::<u32>(header, {offset})", f"field(header, {offset})")
    # u64 size is at most 2^32 here. The same little-endian header
    # test, 32-bit length and one spare output byte are used unchanged.
    cap = section(arm, "dec.take(", ").read_to_end")[9:]
    cap = once(cap, "out.len()", "written")
    code = (CASE / "progress/lib.rt.in").read_text()
    code = once(code, "@HEADER@", literal)
    return once(code, "@LIMIT@", cap) + policies()[0]


def policies():
    """Use the same three request functions in the strict executable."""
    code = zstd_reader.TEMPLATE.read_text()
    body, marker, raw = code.partition("// 0 use spare capacity")
    if not marker:
        raise ValueError("review Zstd request policy")
    specifications = {
        "space": """    ensures probe { result ≡ 1 ↔ (spare < 32 × initial ≡ true) }
    ensures reserve { result ≡ 2 ↔ (spare < 32 × initial ≡ false) }
    ensures ready { result ≡ 0 ↔ 32 ≤ spare }""",
        "room": """    ensures policy { result ≡ specs.buffer spare kept maximum }
    ensures fits { kept ≤ spare → result ≤ spare }
    ensures progress { 32 ≤ spare → 32 ≤ maximum → 32 ≤ result }""",
        "ceiling": """    ensures policy { result ≡ specs.grow maximum got }
    ensures increasing { maximum ≤ result }""",
    }
    helpers = marker + raw
    for name, spec in specifications.items():
        symbol = "__codec_" + name
        body = once(body, symbol + "(", "progress::" + name + "(")
        declaration = section(helpers, "fn " + symbol + "(", " {")
        public = declaration.replace("fn " + symbol, "#[total]\npub fn " + name)
        helpers = once(helpers, declaration + " {", public + "\n" + spec + "\n{")
    return helpers, body


def validator():
    source = dwarf_source.sources()["compression/codec"]
    header = "fn zstd(mut stream: &[u8], mut data: &mut [u8]) -> bool {"
    if source.count(header) != 1:
        raise ValueError("review validator")
    return source[source.index(header):]


def observed_arm():
    _, arm = original()
    arm = once(arm, "if " + DIRECT + ".ok() == Some(len) {", """let attempt = """ + DIRECT + """;
                match &attempt {
                    Ok(n) => log.fixed(Some(*n), "", &out),
                    Err(e) => log.fixed(None, &e.to_string(), &out),
                }
                if attempt.ok() == Some(len) {""")
    arm = once(arm, SKIP, SKIP + """
                    log.record(5, stream.len() - rest.len(), 8 + length, &out);""")
    arm = once(arm, START + ERROR, """let limit = """ + LIMIT + """;
                let dec = match ruzstd::decoding::StreamingDecoder::new(&mut rest) {
                    Ok(d) => d,
                    Err(e) => {
                        log.record(3, stream.len() - rest.len(), limit as usize, &out);
                        return Err(msg(format!("zstd: {e}")));
                    }
                };""")
    arm = once(arm, READ + ERROR, """let dec = Watched { decoder: dec, reads: &mut log.reads };
                let result = dec.take(limit).read_to_end(&mut out);
                log.record(if result.is_ok() { 6 } else { 4 }, stream.len() - rest.len(), limit as usize, &out);
                result""" + ERROR)
    return arm


def observe(source):
    """Append a sibling to the unchanged public call. Exercise both."""
    whole, _ = original()
    if source.count(whole) != 1:
        raise ValueError("review public reader")
    source = native.observe(source)
    arm = once(observed_arm(), ENTRY, "    let bytes = {")
    arm = once(arm, "native_zstd(size, stream)", "observed_native(calls, size, stream)")
    result = whole[whole.index("    if bytes.len() as u64 != size"):]
    body = """fn observed_zstd(calls: &mut Vec<u8>, log: &mut Journal, size: u64, stream: &[u8]) -> Result<Vec<u8>> {
    check_size(size)?;
""" + arm.rstrip() + ";\n" + result
    key = "        2 => answer(inflate(c.codec, size, wire)),"
    source = once(source, key, key + """
        37 => {
            assert!(size <= 8 << 20);
            let mut dst = vec![0; size as usize];
            let valid = zstd(wire, &mut dst);
            ok(dst, u64::from(valid), 0)
        }
        36 => {
            let mut log = Journal::new();
            let mut calls = Vec::new();
            let mut r = answer(observed_zstd(&mut calls, &mut log, size, wire));
            let mut data = Vec::new();
            blob(&mut data, &calls);
            log.save(&mut data);
            r.bytes = data;
            r
        }""")
    return "\n".join([source, (CASE / "observe.rs").read_text(), body, validator()])


def client():
    # The strict executable takes the native trace as data. Call the
    # SAME frame and stream decoders, including the exact direct target,
    # the non-sticky read error and the one-byte overrun test.
    observed = observed_arm()
    fixed = section(observed, "                let mut out = vec!", "\n            }")
    fixed = once(fixed, "if attempt.ok() == Some(len)", "if flow::exact(len, attempt.ok())")
    fixed = indent(dedent(fixed), " " * 12)
    start = section(observed, "                let dec = match", "\n            }")
    start = once(start, 'result.map_err(|e| msg(format!("zstd: {e}")))?;',
                 'result.map_err(|e| (2, format!("zstd: {e}")))?;')
    start = once(start, 'return Err(msg(format!("zstd: {e}")));',
                 'return Err((2, format!("zstd: {e}")));')
    start = zstd_reader.use(start, "limit")
    code = (CASE / "client.rs").read_text()
    code = once(code, "@FIXED@", fixed)
    return "\n".join([once(code, "@STREAM@", start), (CASE / "observe.rs").read_text(),
                      validator(), policies()[1]]).encode()


def stage(root, labels):
    inflate_check.library(root, native.CASE / "flow", native.library(), edition=2024)
    inflate_check.library(root, CASE / "progress", progress(), edition=2024)
    ruzstd_strict.stage(root, labels, client())
    shutil.copytree(CASE / "proofs", root / "frames/proofs")
    path = root / "frames/BUILD.bazel"
    deps = inflate_check.dependencies(root, ["ruzstd", "flow", "progress"])
    path.write_text(once(path.read_text(), f'["//library/std", "//{root.name}/ruzstd"]', deps))


def bind(validator_labels, release_labels):
    """Keep both feature sets and verify their common decoder and XXH64 implementation."""
    from verified import package, tree_hash

    def library(key):
        return [package(labels[key], key) for labels in (validator_labels, release_labels)]

    validator_dec, app_dec = library("ruzstd")
    validation, app = library("twox_hash")
    target = once((validator_dec / "BUILD.bazel").read_text(),
                  validator_labels["twox_hash"], release_labels["twox_hash"])
    if (tree_hash(validator_dec / "src") != tree_hash(app_dec / "src")
            or target != (app_dec / "BUILD.bazel").read_text()
            or 'crate_features = ["default","hash","std"]' not in target
            or (app / "src/xxhash64.rs").read_bytes() != (validation / "src/xxhash64.rs").read_bytes()
            or 'crate_features = ["xxhash64"]' not in (validation / "BUILD.bazel").read_text()
            or 'crate_features = ["alloc","std","xxhash3_128","xxhash3_64","xxhash64"]'
            not in (app / "BUILD.bazel").read_text()):
        raise ValueError("review validator and application Zstd closures")
