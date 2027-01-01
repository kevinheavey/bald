// Run the original reader and decoder once per supplied input slice.
// The same scratch allocation and decoder survive across block boundaries.
use alloc::vec::Vec;
use super::scratch::FSEScratch;
use crate::blocks::sequence_section::Sequence;
use crate::fse::{Entry, FSETable};

fn bytes(out: &mut Vec<u8>, data: &[u8]) {
    number(out, data.len());
    out.extend_from_slice(data);
}

pub fn inspect_blocks(cap: usize, head: usize, chunks: Vec<&[u8]>, out: &mut Vec<u8>) {
    use alloc::string::{String, ToString};
    let mut decoder = new();
    let mut scratch = DecoderScratch::new(131072);
    scratch.buffer.prepare_blocks(cap, head);
    for chunk in chunks {
        let mut source = chunk;
        let parsed = decoder.read_block_header(&mut source);
        number(out, chunk.len() - source.len());
        let (count, display, debug) = match parsed {
            Ok((header, n)) => {
                out.push(n);
                out.push(header.last_block as u8);
                out.push(match header.block_type {
                    BlockType::Raw => 0,
                    BlockType::RLE => 1,
                    BlockType::Compressed => 2,
                    BlockType::Reserved => 3,
                });
                number(out, header.content_size as usize);
                number(out, header.decompressed_size as usize);
                match decoder.decode_block_content(&header, &mut scratch, &mut source) {
                    Ok(n) => (n as usize, String::new(), String::new()),
                    Err(e) => (0, e.to_string(), alloc::format!("{e:?}")),
                }
            }
            Err(e) => {
                out.push(0);
                (0, e.to_string(), alloc::format!("{e:?}"))
            }
        };
        number(out, count);
        bytes(out, source);
        bytes(out, debug.as_bytes());
        bytes(out, display.as_bytes());
        out.extend_from_slice(&decoder.header_buffer);
        out.push(match decoder.internal_state {
            DecoderState::ReadyToDecodeNextHeader => 0,
            DecoderState::ReadyToDecodeNextBody => 1,
            DecoderState::Failed => 2,
        });
        bytes(out, &scratch.block_content_buffer);
        bytes(out, &scratch.literals_buffer);
        crate::huff0::snapshot(&scratch.huf.table, out);
        state(out, &scratch.fse, &scratch.sequences);
        for offset in scratch.offset_hist {
            number(out, offset as usize);
        }
        scratch.buffer.after_block(cap, out);
    }
}
