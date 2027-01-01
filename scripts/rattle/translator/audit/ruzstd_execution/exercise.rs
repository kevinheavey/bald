// A private observer on the original module. Invoke the real executor
// once per block and keep all observable state even after a failure.
pub fn run_sections(
    bytes: Vec<u8>,
    head: usize,
    tail: usize,
    dict: Vec<u8>,
    count: u64,
    window: usize,
    offsets: [u32; 3],
    blocks: Vec<(Vec<u8>, Vec<(u32, u32, u32)>)>,
    answers: &mut Vec<u8>,
) {
    use super::scratch::DecoderScratch;
    use super::sequence_execution::execute_sequences;
    use crate::blocks::sequence_section::Sequence;
    use alloc::string::{String, ToString};
    let cap = bytes.len();
    let mut scratch = DecoderScratch::new(window);
    scratch.offset_hist = offsets;
    scratch.buffer.buffer = RingBuffer::from_fixture(bytes, head, tail);
    scratch.buffer.dict_content = dict;
    scratch.buffer.total_output_counter = count;
    for (literals, sequences) in blocks {
        scratch.literals_buffer = literals;
        scratch.sequences.clear();
        for (ll, ml, of) in sequences {
            scratch.sequences.push(Sequence { ll, ml, of });
        }
        let result = execute_sequences(&mut scratch);
        let (message, debug) = match result {
            Ok(()) => (String::new(), String::new()),
            Err(e) => (e.to_string(), alloc::format!("{e:?}")),
        };
        for text in [message, debug] {
            answers.extend_from_slice(&(text.len() as u32).to_le_bytes());
            answers.extend_from_slice(text.as_bytes());
        }
        for code in scratch.offset_hist {
            answers.extend_from_slice(&code.to_le_bytes());
        }
        let buffer = &scratch.buffer;
        let (tail, raw) = buffer.buffer.snapshot(cap);
        answers.extend_from_slice(&buffer.total_output_counter.to_le_bytes());
        answers.extend_from_slice(&(tail as u32).to_le_bytes());
        answers.extend_from_slice(&(buffer.len() as u32).to_le_bytes());
        answers.extend_from_slice(&buffer.hash.finish().to_le_bytes());
        answers.extend_from_slice(raw);
    }
}
