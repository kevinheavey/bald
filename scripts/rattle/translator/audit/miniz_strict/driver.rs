// Record the status, consumed and written counts and block-boundary state.
// Keep the same output history for the version that recreates the decoder.
fn trace(data: &[u8], size: usize, wrapped: bool, restore: bool, answers: &mut Vec<u8>) {
    use miniz_oxide::inflate::TINFLStatus;
    use miniz_oxide::inflate::core::{DecompressorOxide, decompress, inflate_flags};
    let mut dec = DecompressorOxide::default();
    let mut output = vec![0xa7; size + 2];
    let mut log = Vec::new();
    let mut read = 0;
    let mut written = 0;
    let mut flags =
        inflate_flags::TINFL_FLAG_STOP_ON_BLOCK_BOUNDARY | inflate_flags::TINFL_FLAG_USING_NON_WRAPPING_OUTPUT_BUF;
    if wrapped {
        flags |= inflate_flags::TINFL_FLAG_PARSE_ZLIB_HEADER;
    }
    loop {
        let (status, used, produced) = decompress(&mut dec, &data[read..], &mut output[1..size + 1], written, flags);
        read += used;
        written += produced;
        assert!(read <= data.len() && written <= size);
        log.push(status as u8);
        log.extend_from_slice(&(used as u32).to_le_bytes());
        log.extend_from_slice(&(produced as u32).to_le_bytes());
        if status != TINFLStatus::BlockBoundary {
            break;
        }
        let state = dec.block_boundary_state().unwrap();
        log.push(state.num_bits);
        log.push(state.bit_buf);
        log.extend_from_slice(&state.z_header0.to_le_bytes());
        log.extend_from_slice(&state.z_header1.to_le_bytes());
        log.extend_from_slice(&state.check_adler32.to_le_bytes());
        if used == 0 || read == data.len() {
            break;
        }
        if restore {
            dec = DecompressorOxide::from_block_boundary_state(&state);
        }
    }
    record(answers, 0, &log);
    answers.extend_from_slice(&output);
}

fn joined<'a>(mut data: &'a [u8], size: usize, answers: &mut Vec<u8>) {
    let mut pieces: Vec<&'a [u8]> = Vec::new();
    while data.len() > 4 {
        let n = u32::from_le_bytes(data[..4].try_into().unwrap()) as usize;
        pieces.push(&data[4..4 + n]);
        data = &data[4 + n..];
    }
    let trailer: &[u8; 4] = data.try_into().unwrap();
    match collected(pieces, vec![0; size], trailer) {
        Some(bytes) => record(answers, 0, &bytes),
        None => record(answers, 1, &[]),
    }
}
