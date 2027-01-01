// Keep decoder counters separate from the progress reported by each call.
// An incomplete checksum-only retry in this version reports four bytes
// without changing the input counter. The next input is supplied explicitly.
fn inspect(decoder: &FrameDecoder, output: &mut Vec<u8>) {
    output.push(decoder.is_finished() as u8);
    for n in [
        decoder.bytes_read_from_source(),
        decoder.blocks_decoded() as u64,
        decoder.can_collect() as u64,
        decoder.content_size(),
    ] {
        output.extend_from_slice(&n.to_le_bytes());
    }
    for checksum in [decoder.get_checksum_from_data(), decoder.get_calculated_checksum()] {
        output.push(checksum.is_some() as u8);
        output.extend_from_slice(&checksum.unwrap_or(0).to_le_bytes());
    }
}

fn checked(storage: &[u8], end: usize) {
    assert_eq!(storage[0], 0xa7);
    assert!(storage[1 + end..].iter().all(|b| *b == 0xa7));
}

fn steps(output: &mut Vec<u8>, count: usize, mut input: &[u8]) {
    let mut decoder = FrameDecoder::new();
    for _ in 0..count {
        let sent = u32::from_le_bytes(input[..4].try_into().unwrap()) as usize;
        let room = u32::from_le_bytes(input[4..8].try_into().unwrap()) as usize;
        let offered = &input[8..8 + sent];
        input = &input[8 + sent..];
        let mut storage = vec![0xa7; room + 2];
        let (consumed, written) = decoder.decode_from_to(offered, &mut storage[1..1 + room]).unwrap();
        assert!(written <= room);
        checked(&storage, written);
        output.extend_from_slice(&(consumed as u64).to_le_bytes());
        output.extend_from_slice(&(written as u64).to_le_bytes());
        inspect(&decoder, output);
        output.extend_from_slice(&storage[1..1 + written]);
    }
    assert!(input.is_empty());
}

fn complete(output: &mut Vec<u8>, size: usize, input: &[u8], validate: bool) {
    let mut storage = vec![0xa7; size + 2];
    let bytes = &mut storage[1..1 + size];
    if validate {
        let result = zstd(input, bytes);
        output.push(result as u8);
    } else {
        let mut decoder = FrameDecoder::new();
        match decoder.decode_all(input, bytes) {
            Ok(n) => record(output, 0, &(n as u64).to_le_bytes()),
            Err(error) => record(output, 1, error.to_string().as_bytes()),
        }
        inspect(&decoder, output);
    }
    checked(&storage, size);
    output.extend_from_slice(&storage);
}
