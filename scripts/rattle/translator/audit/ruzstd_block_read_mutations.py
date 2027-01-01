"""Changes that must break the Zstd block transfer contracts."""
from section_source import once

RING = "ringbuffer.rt"
BUFFER = "decode_buffer.rt"
BLOCK = "block_decoder.rt"
HEADER = ("r.read_exact(&mut self.header_buffer[0..3])?;\n"
          "        self.parsed()\n    }\n\n    fn decompress_slice(")
SHORT = ("read.read_exact(s2)?;\n        }\n        self.tail = (self.tail + fill_length) % self.cap;\n"
         "        Ok(())\n    }\n\n    pub fn extend_from_reader")
READ = (".resize(header.content_size as usize, 0);\n\n"
        "        source.read_exact(workspace.block_content_buffer.as_mut_slice())?;\n"
        "        Self::loaded(header, workspace)\n    }\n\n    pub fn content_from_slice(")
STEP = "\n                    return Err(DecodeBlockContentError::ReadError { step: block_type, source: err });"
RAW = ("if let Err(err) = workspace.buffer.extend_from_slice_reader("
       "source, header.decompressed_size as usize) {" + STEP)
RLE = "if let Err(err) = source.read_exact(&mut buf[..]) {" + STEP
FINISH = ("self.decompress_slice(header, workspace, source)?;\n\n"
          "                self.internal_state = DecoderState::ReadyToDecodeNextHeader;\n"
          "                Ok(u64::from(header.content_size))")
ADDED = "where it asks for `get_or k.args.self.new.buf (cond (is_le"


def changes():
    for file, text, old, new, reason in [
        (RING, "self.buf[ptr2..ptr2 + fill2].fill(fill_with);", "fill(fill_with)", "fill(0)", ADDED),
        (RING, SHORT, "read.read_exact(s2)?;", "read.read_exact(&mut s2[..0])?;",
         ("where it asks for `k.args.read.new.now ≡ drop k.args.fill_length k.args.read.old.now`",
          ADDED, "goal returns-clause-short,")),
        (RING, SHORT, "self.tail = (self.tail + fill_length) % self.cap;", "self.tail = 0;",
         "grind lengths, (grind lengths, grind lengths, λ i ok. grind (lengths, elements)"),
        (BUFFER, "self.buffer.extend_and_fill(fill_with, fill_length);", ";", ";\n        self.total_output_counter = 0;",
         "goal returns-clause-fixed,"),
        (BUFFER, "self.buffer.extend_from_slice_reader(read, fill_length)", "read, fill_length", "read, 0",
         "goal returns-clause-added,"),
        (BLOCK, HEADER, "0..3", "0..2", "goal returns-clause-consumed,"),
        (BLOCK, READ, "header.content_size as usize", "0",
         ("let filled : k.args.header.now.content_size ≤ length k.args.source.old.now = grind lengths in",
          "let bytes : take n k.args.source.old.now ≡ k.borrow-as_mut_slice.new = grind lengths in",
          "goal returns-clause-consumed,")),
        (BLOCK, RAW, "step: block_type", "step: BlockType::RLE", "goal returns-in-Err-2-clause-raw,"),
        (BLOCK, RLE, "step: block_type", "step: BlockType::Raw", "goal returns-in-Err-clause-rle,"),
        (BLOCK, RAW, "header.decompressed_size", "header.content_size", "goal returns-clause-raw,"),
        (BLOCK, RLE, "&mut buf[..]", "&mut buf[..0]", "goal returns-clause-rle,"),
        (BLOCK, FINISH, "ReadyToDecodeNextHeader", "ReadyToDecodeNextBody", "goal returns-clause-transition,"),
        (BLOCK, FINISH, "header.content_size", "header.decompressed_size", "goal returns-clause-compressed,"),
    ]:
        yield "ruzstd/src/decoding/" + file, text, once(text, old, new), reason
