#[inline(never)]
pub fn inspect_frame_header(packet: &[u8], out: &mut alloc::vec::Vec<u8>) {
    use ReadFrameHeaderError as err;
    let mut r = packet;
    let reply = read_frame_header(&mut r);
    let mut row = [0u64; 18];
    row[1] = (packet.len() - r.len()) as u64;
    assert_eq!(r, &packet[row[1] as usize..]);
    match reply {
        Ok((h, read)) => {
            row[2] = read as u64;
            let d = &h.descriptor;
            row[3] = d.0 as u64;
            row[4] = h.window_descriptor as u64;
            row[5] = h.dictionary_id().is_some() as u64;
            row[6] = h.dictionary_id().unwrap_or(0) as u64;
            row[7] = h.frame_content_size();
            match h.window_size() {
                Ok(value) => row[9] = value,
                Err(FrameHeaderError::WindowTooBig { got }) => {
                    row[8] = 1;
                    row[9] = got;
                }
                _ => panic!("unexpected window error"),
            }
            row[10] = d.frame_content_size_flag() as u64;
            row[11] = d.reserved_flag() as u64;
            row[12] = d.single_segment_flag() as u64;
            row[13] = d.content_checksum_flag() as u64;
            row[14] = d.dict_id_flag() as u64;
            row[15] = d.frame_content_size_bytes().unwrap() as u64;
            row[16] = d.dictionary_id_bytes().unwrap() as u64;
        }
        Err(err::BadMagicNumber(magic)) => {
            row[0] = 1;
            row[3] = magic as u64;
        }
        Err(err::SkipFrame { magic_number, length }) => {
            row[0] = 2;
            row[3] = magic_number as u64;
            row[4] = length as u64;
        }
        Err(error) => {
            let (step, cause) = match error {
                err::MagicNumberReadError(e) => (3, e),
                err::FrameDescriptorReadError(e) => (4, e),
                err::WindowDescriptorReadError(e) => (5, e),
                err::DictionaryIdReadError(e) => (6, e),
                err::FrameContentSizeReadError(e) => (7, e),
                _ => panic!("unexpected descriptor error"),
            };
            row[0] = step;
            row[17] = (cause.kind() == std::io::ErrorKind::UnexpectedEof) as u64;
        }
    }
    for word in row {
        out.extend_from_slice(&word.to_le_bytes());
    }
}
