pub(crate) fn trailer_snapshot(stream: &InflateStream, log: &mut Vec<u8>) {
    let s = &stream.state;
    let code = match s.mode {
        Mode::Check => 0,
        Mode::Done => 1,
        Mode::Bad => 2,
        Mode::Length => 3,
        Mode::Type => 4,
        Mode::TypeDo => 5,
        _ => 99,
    };
    log.extend_from_slice(&[
        code,
        s.bit_reader.bits_in_buffer(),
        s.wrap,
        (s.gzip_flags != 0) as u8,
        u8::from(!stream.msg.is_null()),
    ]);
    log.extend_from_slice(&s.bit_reader.hold().to_le_bytes());
    log.extend_from_slice(&(stream.total_in as u64).to_le_bytes());
    log.extend_from_slice(&(stream.total_out as u64).to_le_bytes());
    log.extend_from_slice(&(s.total as u64).to_le_bytes());
    for value in [
        stream.avail_in,
        stream.avail_out,
        s.in_available as u32,
        s.out_available as u32,
        stream.adler as u32,
        s.checksum,
        stream.data_type as u32,
        s.window.size() as u32,
        s.window.have() as u32,
        s.window.next() as u32,
    ] {
        log.extend_from_slice(&value.to_le_bytes());
    }
    log.extend_from_slice(s.window.as_slice());
}
