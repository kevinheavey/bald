pub(crate) fn trailer_snapshot(stream: &InflateStream, log: &mut Vec<u8>) {
    let s = &stream.state;
    let code = match s.mode {
        Mode::TypeDo => 0,
        Mode::Table => 1,
        Mode::LenLens => 2,
        Mode::CodeLens => 3,
        Mode::Len_ => 4,
        Mode::Bad => 5,
        Mode::Done => 6,
        Mode::Type => 7,
        Mode::Len => 8,
        Mode::Dist => 9,
        _ => 255,
    };
    log.extend_from_slice(&[
        code,
        s.bit_reader.bits_in_buffer(),
        s.len_table.bits as u8,
        s.dist_table.bits as u8,
        s.len_table.codes as u8,
        s.dist_table.codes as u8,
    ]);
    log.extend_from_slice(&s.bit_reader.hold().to_le_bytes());
    log.extend_from_slice(&stream.data_type.to_le_bytes());
    log.extend_from_slice(&stream.avail_in.to_le_bytes());
    log.extend_from_slice(&stream.avail_out.to_le_bytes());
    for n in [s.ncode, s.nlen, s.ndist, s.have, codes_used(stream)] {
        log.extend_from_slice(&(n as u16).to_le_bytes());
    }
    for codes in [&s.lens[..], &s.work[..]] {
        for value in codes {
            log.extend_from_slice(&value.to_le_bytes());
        }
    }
    if matches!(s.mode, Mode::Len_) {
        for table in [&s.codes_codes[..], &s.len_codes[..], &s.dist_codes[..]] {
            for cell in table {
                log.push(cell.op);
                log.push(cell.bits);
                log.extend_from_slice(&cell.val.to_le_bytes());
            }
        }
    }
}
