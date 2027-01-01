"""Header parsing contracts and selected entropy clients."""
from pathlib import Path

import ruzstd_fse_source as fse
import ruzstd_huffman_source as huffman
from section_source import checked, once

CASE = Path(__file__).with_name("ruzstd_literals")
MODULE = CASE / "ruzstd"
HEADER = "src/blocks/literals_section.rs"
DIGEST = "b8f9d75bb9778a3addc268be5ee7ccec551d65b4e54ffbbc555351f576ad41f8"


def errors(raw):
    start = "#[derive(Debug)]\n#[non_exhaustive]\npub enum LiteralsSectionParseError"
    end = "impl core::fmt::Display for LiteralsSectionType"
    return raw[raw.index(start):raw.index(end)]


def install(library):
    e = (library / fse.ERRORS).with_suffix(".rt")
    head = "impl From<GetBitsError> for LiteralsSectionParseError {\n"
    method = "    fn from(val: GetBitsError) -> Self {"
    claim = ("    ghost from_gives = { λ value result. "
             "result ≡ types.decoding-errors-LiteralsSectionParseError.GetBitsError value };\n    #[total]\n")
    e.write_text(once(e.read_text(), head + method, head + claim + method))
    path = library / HEADER
    code = fse.annotate(checked(path, DIGEST), MODULE)
    path.with_suffix(".rt").write_text(code)
    path.unlink()
    for name in ("specs/Lib.antt", "proofs/Lib.antt"):
        fse.reverse.append(library / name, (MODULE / name).read_text())


SCRATCH = "src/decoding/scratch.rs"
INTERNAL = "692fd8287d77e9ab315076053756f0a7f684ac3eec7105448a09e1ac14e8a5e3"
DECODE = "src/decoding/literals_section_decoder.rs"
CODE = "cd7eec6e23ad8b2037774eaa9a4840ca02f52605eb85a439fb0f67568590722e"


def main(folder, *, release=False):
    raw = huffman.main(folder, release=release)
    raw = once(raw, "    pub mod errors;", """    pub mod errors;
    pub mod scratch;
    pub mod literals_section_decoder;""")
    return raw + "\npub mod blocks {\n    pub mod literals_section;\n}\n"


def plain(folder):
    source = huffman.plain(folder)
    raw = checked(folder / fse.ERRORS, fse.ERROR_DIGEST)
    start = "#[derive(Debug)]\n#[non_exhaustive]\npub enum "
    source[fse.ERRORS] += raw[raw.index(start + "HuffmanDecoderError"):]
    source[fse.ERRORS] += raw[raw.index(start + "DecompressLiteralsError"):raw.index(start + "ExecuteSequencesError")]
    source[fse.ERRORS] += errors(raw)
    scratch = checked(folder / SCRATCH, INTERNAL)
    source[SCRATCH] = ("use crate::huff0::HuffmanTable;\n"
                       + scratch[scratch.index("pub struct HuffmanScratch"):scratch.index("pub struct FSEScratch")])
    source[HEADER] = checked(folder / HEADER, DIGEST)
    source[DECODE] = checked(folder / DECODE, CODE)
    return source


def stage(root, folder):
    fse.focus(root, main(folder, release=True), plain(folder), CASE / "client.rs", guards=6)
    huffman.install(root / "ruzstd", observe=True)
    install(root / "ruzstd")
