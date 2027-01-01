"""Isolate the decoded-block body after successful input transfer."""
from pathlib import Path

import ruzstd_fse_source as fse
import ruzstd_execution_source as execution
import ruzstd_huffman_source as huffman
import ruzstd_sequences_source as sequences
from section_source import checked, once

CASE = Path(__file__).with_name("ruzstd_block")
MODULE = CASE / "ruzstd"
DECODER = "11bee5bf275b5cb4bb760ead7aa398e62236441c03b8d3c7077401ea38debd76"


def split(code):
    head = "        source.read_exact(workspace.block_content_buffer.as_mut_slice())?;\n"
    raw = "        let raw = workspace.block_content_buffer.as_slice();\n"
    bridge = """        Self::loaded(header, workspace)
    }

    fn loaded(
        header: &BlockHeader,
        workspace: &mut DecoderScratch,
    ) -> Result<(), DecompressBlockError> {
"""
    data = once(code, head + raw, head + bridge + raw)
    read = "        r.read_exact(&mut self.header_buffer[0..3])?;\n"
    header = """        self.parsed()
    }

    fn parsed(&mut self) -> Result<(BlockHeader, u8), BlockHeaderReadError> {
"""
    return once(data, read, read + header)


def install(library):
    errors = library / "src/decoding/errors.rt"
    text = errors.read_text()
    for name in ("BlockTypeError", "BlockSizeError"):
        head = f"impl From<{name}> for BlockHeaderReadError {{\n"
        claim = ("    ghost from_gives = { λ value result. "
                 f"result ≡ types.decoding-errors-BlockHeaderReadError.{name} value }};\n    #[total]\n")
        text = once(text, head, head + claim)
    for name in ("DecompressLiteralsError", "LiteralsSectionParseError", "SequencesHeaderParseError",
                 "DecodeSequenceError", "ExecuteSequencesError"):
        head = f"impl From<{name}> for DecompressBlockError {{\n"
        claim = ("    ghost from_gives = { λ value result. "
                 f"result ≡ types.decoding-errors-DecompressBlockError.{name} value }};\n    #[total]\n")
        text = once(text, head, head + claim)
    errors.write_text(text)
    path = errors.with_name("block_decoder.rs")
    body = fse.annotate(split(checked(path, DECODER)), MODULE)
    path.with_suffix(".rt").write_text(body)
    path.unlink()
    for name in ("specs/Lib.antt", "proofs/Lib.antt"):
        fse.reverse.append(library / name, (MODULE / name).read_text())


def sequence_snapshot():
    """Share the exact table and sequence encoding with the focused reader."""
    text = (sequences.CASE / "client.rs").read_text()

    def body(first, last):
        start, end = "fn " + first + "(", "fn " + last + "("
        if text.count(start) != 1 or text.count(end) != 1 or text.index(start) >= text.index(end):
            raise ValueError(("review the sequence observer", first, last))
        return text[text.index(start):text.index(end)]

    return body("number", "text") + body("entry", "mode") + body("state", "main")


def observe(src, *, indexed=False, verified=False):
    suffix = ".rt" if verified else ".rs"
    folder = src / "decoding"
    ring = execution.CASE / "checked.rs" if indexed else execution.history.CASE / "raw.rs"
    for path, extra in [
            (src / "lib.rs", "pub use crate::decoding::block_decoder::inspect_blocks;\n"),
            (folder / ("ringbuffer" + suffix), ring.read_text()),
            (folder / ("decode_buffer" + suffix), (CASE / "history.rs").read_text()),
            (src / "huff0" / ("huff0_decoder" + suffix), (huffman.CASE / "observe.rs").read_text()),
            (folder / ("block_decoder" + suffix), sequence_snapshot() + (CASE / "observe.rs").read_text())]:
        with path.open("a") as out:
            out.write("\n" + extra)
