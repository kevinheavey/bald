"""Exercise selected Zstd block decoding, including failure state and reuse."""
import argparse
from collections import Counter
from pathlib import Path

from codec_verdict import compare
from miniz_trace import observe
from ruzstd_bits_frames import listing
import ruzstd_block_cases as cases
import ruzstd_block_source as source
import ruzstd_block_read_source as reader
import ruzstd_block_read_mutations as transfer
from ruzstd_execution import compare_observer, EXECUTE, REPEAT
import ruzstd_frames as frames


MUTATIONS = [
    ("BlockType::Compressed => block_size,\n            BlockType::RLE => 1,",
     "BlockType::Compressed => block_size,\n            BlockType::RLE => block_size,", "goal returns-clause-ready,"),
    ("BlockType::Compressed => 0, //unknown", "BlockType::Compressed => block_size, //unknown",
     "goal returns-clause-ready,"),
    ("if val > MAX_BLOCK_SIZE {", "if val >= MAX_BLOCK_SIZE {", "goal returns,"),
    ("self.header_buffer[0] & 0x1 == 1", "self.header_buffer[0] & 0x1 == 0",
     "BlockDecoder-is_last-ensures-as-written {𝓁} record"),
    ("u32::from(self.header_buffer[2]) << 13", "u32::from(self.header_buffer[2]) << 12",
     "BlockDecoder-block_content_size_unchecked-ensures-as-written {𝓁} record"),
    ("self.internal_state = DecoderState::ReadyToDecodeNextBody;",
     "self.internal_state = DecoderState::ReadyToDecodeNextHeader;", "goal returns-clause-ready,"),
    ("if raw.len() < upper_limit_for_literals {", "if raw.len() <= upper_limit_for_literals {", "wrong_size n w"),
    ("expected_len: upper_limit_for_literals,", "expected_len: raw.len(),",
     "MalformedSectionHeader k.len-then-len-upper_limit_for_literals.result"),
    ("bits_remaining: raw.len() as isize * 8,", "bits_remaining: raw.len() as isize * 7,",
     "where it asks for `BlockStopped s target e`"),
    ("workspace.sequences.clear();", "workspace.sequences.clear();\n            workspace.offset_hist[0] = 0;",
     "k.args.workspace.new.offset_hist ≡ k.args.workspace.old.offset_hist"),
]


def exercise(programs):
    samples = list(cases.cases())
    request = b"".join(t.request() for t in samples)
    compare(programs, "block_decoder", request, lambda data: cases.validate(samples, data), len(samples))


def trace(work, app, gdb):
    # Force a fresh set of RLE tables and a reuse within each session.
    # The middle block with extra bits must fail before execution.
    samples = [t for t in cases.examples() if t.name in {"extra_after_zero", "cut_literals", "empty_first", "zero"}]
    points = {
        "session": ("ruzstd::decoding::block_decoder::inspect_blocks", []),
        "literals": ("ruzstd::decoding::literals_section_decoder::decode_literals", []),
        "sequences": ("ruzstd::decoding::sequence_section_decoder::decode_sequences", []),
        "execute": (EXECUTE, []),
        "repeat": (REPEAT, []),
    }
    # In the checked client loaded inlines the literal and execution
    # helpers. Observe the actual ring write before the repeat there.
    loaded = "ruzstd::decoding::block_decoder::impl-BlockDecoder::loaded"
    indexed = f"<{loaded}>:" in listing(app, loaded)
    if indexed:
        del points["literals"], points["execute"]
        points["loaded"] = loaded, []
        points["extend"] = "ruzstd::decoding::ringbuffer::impl-RingBuffer::extend", []
    log, reply = observe(work, app, gdb, b"".join(t.request() for t in samples), points)
    cases.validate(samples, reply)
    begin = "loaded" if indexed else "literals"
    decoded = [begin, "sequences"]
    match = decoded + ["extend" if indexed else "execute", "repeat"]
    zero = decoded if indexed else decoded + ["execute"]
    expected = (["session", *zero] + ["session", *match]
                + ["session", *match, begin, *match]
                + ["session", *decoded, *match, *match])
    if log != expected:
        raise ValueError(("block trace", log))
    print("observed block decoder calls", dict(Counter(log)), flush=True)


def run(report, gdb):
    path = "ruzstd/src/decoding/block_decoder.rt"
    inputs = [source.CASE, *(p for p in frames.proof_inputs() if p != source.CASE)]
    compare_observer(report, gdb, name="blocks", inputs=inputs,
                     install=frames.install, observe=reader.observe, exercise=exercise, trace=trace,
                     changes=[(path, *item) for item in MUTATIONS] + list(transfer.changes()))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("probe", type=Path, help="bald-validate-compression release probe")
    parser.add_argument("--gdb")
    args = parser.parse_args()
    run(args.probe.resolve(strict=True), args.gdb)
