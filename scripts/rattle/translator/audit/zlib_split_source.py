"""Connect observed memmem offsets to the checked Bald partition and piece proofs."""
from pathlib import Path

from codec_proof import annotate, extract
import inflate_check
import miniz_source
from section_source import checked, once
from shard_release import FILES, REPO, section

CASE = Path(__file__).with_name("zlib_split")
FIND = "marker.find(&raw[..raw.len().min(2 * SHARD)])"
START = "    let size = shard_output_size(size, stream.len(), 4)?;"
COUNT = "    let count = size.div_ceil(SHARD);"


def decoder():
    return checked(REPO / "crates/bald-input-decompress/src/lib.rs", FILES["input-decompress"])


def library():
    # Keep the release gate with the caller's worker count as an input,
    # using the same contract as in the Zstd frame partition proof.
    text = decoder()
    gate = extract(text, "shard_output_size")
    gate = once(gate, "min_workers: usize)", "min_workers: usize, workers: usize)")
    gate = once(gate, "rayon::current_num_threads()", "workers")
    shard, = (line for line in text.splitlines() if line.startswith("const SHARD:"))
    body = extract(text, "sharded_zlib")
    prefix = section(body, START, COUNT)
    prefix = once(prefix, "stream.len(), 4)", "stream.len(), 4, workers)")
    prefix = once(prefix, "mut raw", "raw")

    # The checked library consumes positions obtained in observe(). It
    # revalidates every one against the very same bounded input slice.
    part = section(body, COUNT, "    let mut out =")
    finder = section(part, "    let marker = ", "    for _ in 1..count")
    part = once(part, finder, "")
    part = once(part, FIND, "claimed(&raw[..raw.len().min(2 * SHARD)], marker, pieces.len())")
    unit = (CASE / "zparts/lib.rt.in").read_text()
    for key, code in [("SHARD_DECL", shard), ("GATE", annotate(gate)), ("PREFIX", prefix), ("PARTITION", part)]:
        unit = once(unit, key, code.rstrip())
    return unit


def observe(source):
    """Add a sibling query. Leave the original call and sharded_zlib intact.
    A short list means the finder returned None. An absent list means
    the gate or wrapper check declined before starting the search.
    """
    original = extract(decoder(), "sharded_zlib").removeprefix("pub ")
    if source.count(original) != 1:
        raise ValueError("check the pool marker search")
    part = section(original, START, "    if raw.len() > 2 * SHARD")
    part = once(part, "(mut raw, trailer)", "(mut raw, _trailer)")
    part = once(part, f"let index = {FIND}? + 4;", f"""let Some(pos) = {FIND} else {{ break }};
        let index = pos + 4;""")
    part = once(part, "(piece, tail)", "(_piece, tail)")
    part = once(part, "pieces.push(piece);", "pieces.extend_from_slice(&(pos as u32).to_le_bytes());")
    query = "fn observe(size: u64, stream: &[u8]) -> Option<Vec<u8>> {\n" + part + "    Some(pieces)\n}\n"
    branch = "        6 => optional(sharded_zlib(par, size, wire)),"
    return once(source, branch, branch + "\n        31 => optional(observe(size, wire)),") + "\n" + query


def stage(root, labels, code, checksum):
    src = miniz_source.stage(root, labels)
    miniz_source.annotate(src)
    miniz_source.proof_library(root, code, checksum)
    inflate_check.library(root, CASE / "zparts", library(), edition=2024)
    member = (CASE / "member/lib.rt").read_text()
    inflate_check.library(root, CASE / "member", member, ("zparts", "combine"), edition=2024, specs=False)
    inflate_check.client(root, "driver", CASE / "client.rs", ("zparts", "member"), CASE / "proofs")
