"""Specialize ruzstd's indexed ring reads to the concrete byte-slice source."""
from pathlib import Path

import ruzstd_block_source as block
import ruzstd_fse_source as fse
from section_source import checked, once
from shard_release import section

CASE = Path(__file__).with_name("ruzstd_block_read")
MODULE = CASE / "ruzstd"


def specialize(text, *, verified, wrapper=False):
    plain = section(text, "    pub fn extend_from_reader<R: Read>(", "\n    }\n") + "\n    }"
    direct = once(plain, "extend_from_reader<R: Read>", "extend_from_slice_reader")
    if wrapper:
        direct = once(direct, "self.buffer.extend_from_reader(", "self.buffer.extend_from_slice_reader(")
    direct = once(direct, "read: R," if wrapper else "mut read: R,", "read: &mut &[u8],")
    first = "    pub fn extend_and_fill("
    name = section(text, first, "\n    }\n") + "\n    }"
    body = name + "\n\n" + direct
    if verified:
        body = fse.annotate(body, MODULE / "buffer" if wrapper else MODULE).removeprefix(fse.TARGET)
    return once(text, name, body)


def install(library):
    extend(library)
    ring = library / "src/decoding/ringbuffer.rt"
    for path in (ring, ring.with_name("decode_buffer.rt")):
        text = specialize(path.read_text(), verified=True, wrapper=path != ring)
        path.write_text(once(text, "#![dialect(Rust)]",
                             "#![dialect(Rust)]\nghost { from native.List use take, drop, replicate };"))
    for name in ("specs/Lib.antt", "proofs/Lib.antt"):
        fse.reverse.append(library / name, (MODULE / name).read_text())


def piece(text, name):
    return section(text, name, "\n    }\n") + "\n    }"


def slice_methods(code, verified):
    head = piece(code, "    pub fn read_block_header(")
    head = once(head, "read_block_header", "header_from_slice")
    head = once(head, "mut r: impl Read", "r: &mut &[u8]")
    compressed = piece(code, "    fn decompress_block(")
    compressed = once(compressed, "fn decompress_block(", "fn decompress_slice(")
    compressed = once(compressed, "mut source: impl Read", "source: &mut &[u8]")
    body = head + "\n\n" + compressed + "\n\n" + content_method(code)
    if verified:
        body = fse.annotate(body, MODULE / "blocks").removeprefix(fse.TARGET)
    return code + "\n\nimpl BlockDecoder {\n" + body + "\n}\n"


def extend(library):
    path = library / "src/decoding/block_decoder.rt"
    errors = path.with_name("errors.rt")
    text = errors.read_text()
    for arg, result, variant in [
            ("Error", "BlockHeaderReadError", "ReadError"),
            ("Error", "DecompressBlockError", "BlockContentReadError"),
            ("DecompressBlockError", "DecodeBlockContentError", "DecompressBlockError")]:
        head = f"impl From<{arg}> for {result} {{\n"
        claim = ("    ghost from_gives = { λ value result. "
                 f"result ≡ types.decoding-errors-{result}.{variant} value }};\n    #[total]\n")
        text = once(text, head, head + claim)
    errors.write_text(text)
    path.write_text(once(slice_methods(path.read_text(), True), "use crate::io::Read;",
                         "ghost { from native.List use take, drop, replicate };\nuse crate::io::Read;"))


def content_method(code):
    body = piece(code, "    pub fn decode_block_content(")
    body = once(body, "decode_block_content(", "content_from_slice(")
    body = once(body, "mut source: impl Read", "source: &mut &[u8]")
    body = once(body, "self.decompress_block(", "self.decompress_slice(")
    rle = section(body, "                source.read_exact(", "                workspace")
    body = once(body, rle, """                if let Err(err) = source.read_exact(&mut buf[..]) {
                    return Err(DecodeBlockContentError::ReadError { step: block_type, source: err });
                }
""")
    start = body.index("            BlockType::Raw => {")
    raw = section(body[start:], "                workspace", "                self.internal_state")
    return once(body, raw, """                if let Err(err) = workspace.buffer.extend_from_slice_reader(source, header.decompressed_size as usize) {
                    return Err(DecodeBlockContentError::ReadError { step: block_type, source: err });
                }

""")


def observe(src, *, indexed=False, verified=False):
    folder = src / "decoding"
    decoder = folder / ("block_decoder.rt" if verified else "block_decoder.rs")
    if indexed and not verified:
        for name in ("ringbuffer", "decode_buffer"):
            path = folder / (name + ".rs")
            path.write_text(specialize(path.read_text(), verified=False, wrapper=name == "decode_buffer"))
        decoder.write_text(slice_methods(block.split(checked(decoder, block.DECODER)), False))
    block.observe(src, indexed=indexed, verified=verified)
    if indexed:
        text = once(decoder.read_text(), "decoder.read_block_header(", "decoder.header_from_slice(")
        decoder.write_text(once(text, "decoder.decode_block_content(", "decoder.content_from_slice("))
