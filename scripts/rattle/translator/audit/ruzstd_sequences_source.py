"""Selected sequence headers and decoders with the actual FSE scratch space."""
from pathlib import Path

import ruzstd_fse_source as fse
import ruzstd_huffman_source as huffman
import ruzstd_literals_source as literals
from section_source import checked, once

CASE = Path(__file__).with_name("ruzstd_sequences")
MODULE = CASE / "ruzstd"
HEADER = "src/blocks/sequence_section.rs"
DIGEST = "6fb3df3d55b28b24ac615292c1c7fb059934f79fdd694c2ddc46f8b81035e877"
DECODE = "src/decoding/sequence_section_decoder.rs"
CODE = "eda98427659c0a001b5b0b98202f1bf0fdca9f4bf415f2efec3f6537de3a4ded"


def main(folder, *, release=False):
    base = huffman.main(folder, release=release).split("\npub mod huff0 {")[0]
    raw = once(base, "    pub mod errors;", """    pub mod errors;
    pub mod scratch;
    pub mod sequence_section_decoder;""")
    return raw + "\npub mod blocks {\n    pub mod sequence_section;\n}\n"


def plain(folder):
    source = fse.plain(folder)
    raw = checked(folder / fse.ERRORS, fse.ERROR_DIGEST)
    start = "#[derive(Debug)]\n#[non_exhaustive]\npub enum "
    source[fse.ERRORS] += raw[raw.index(start + "DecodeSequenceError"):raw.index(start + "LiteralsSectionParseError")]
    source[fse.ERRORS] += raw[raw.index(start + "SequencesHeaderParseError"):raw.index(start + "FSETableError")]
    scratch = checked(folder / literals.SCRATCH, literals.INTERNAL)
    source[literals.SCRATCH] = """use crate::fse::FSETable;
use crate::blocks::sequence_section::{MAX_LITERAL_LENGTH_CODE, MAX_MATCH_LENGTH_CODE, MAX_OFFSET_CODE};
""" + scratch[scratch.index("pub struct FSEScratch"):]
    source[HEADER] = checked(folder / HEADER, DIGEST)
    source[DECODE] = checked(folder / DECODE, CODE)
    return source


def install(library):
    path = library / HEADER
    code = fse.annotate(checked(path, DIGEST), MODULE)
    path.with_suffix(".rt").write_text(code)
    path.unlink()
    for name in ("specs/Lib.antt", "proofs/Lib.antt"):
        text = (MODULE / name).read_text()
        if text:
            fse.reverse.append(library / name, text)


def stage(root, folder):
    fse.focus(root, main(folder, release=True), plain(folder), CASE / "client.rs", guards=4)
    install(root / "ruzstd")
