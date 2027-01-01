// Private probe appended to an otherwise untouched inflate.rs. Keep the
// original raw pointer reader, the CPU dispatch and all match operations.
fn install(s: &mut State, l: &[u16], d: &[u16]) {
    if l.is_empty() {
        assert!(d.is_empty());
        s.len_table = Table { codes: Codes::Fixed, bits: 9 };
        s.dist_table = Table { codes: Codes::Fixed, bits: 5 };
        return;
    }
    let InflateTable::Success { root, .. } = inflate_table(CodeType::Lens, l, &mut s.len_codes, 10, &mut s.work) else {
        panic!("invalid lengths");
    };
    s.len_table = Table { codes: Codes::Len, bits: root };
    let InflateTable::Success { root, .. } = inflate_table(CodeType::Dists, d, &mut s.dist_codes, 9, &mut s.work)
    else {
        panic!("invalid distances");
    };
    s.dist_table = Table { codes: Codes::Dist, bits: root };
}

pub fn payload(l: &[u16], d: &[u16], mut src: &[u8], out: &mut Vec<u8>) {
    while !src.is_empty() {
        let job = next_job(&mut src);
        let end = 1 + job.prefix.len() + job.room;
        let mut bytes = vec![0x9d; end + 1];
        let mut area = job.window.to_vec();
        let mut s = State::new(job.input, Writer::new(&mut bytes[1..end]));
        install(&mut s, l, d);
        if job.size > 0 {
            s.window = window::payload_window(&mut area, job.size, job.next, job.have);
        }
        s.mode = Mode::Len;
        s.writer.extend(job.prefix);
        s.bit_reader.prime(job.initial, job.hold);
        let rc = if job.room == 0 {
            match s.len_and_friends() {
                ControlFlow::Break(ReturnCode::Ok) => 1,
                ControlFlow::Break(ReturnCode::DataError) => 2,
                ControlFlow::Continue(()) => 0,
                _ => panic!("unexpected status"),
            }
        } else {
            // SAFETY: 15 bytes in, 260 out, fewer than 8 buffered bits.
            // One iteration writes at least one byte or changes the mode.
            assert!(job.input.len() >= 15 && job.room >= 260 && job.initial < 8);
            unsafe { inflate_fast_help(&mut s, 0) };
            0
        };
        let mode = match s.mode {
            Mode::Len => 0,
            Mode::Type => 1,
            Mode::Bad => 2,
            Mode::Lit => 3,
            Mode::LenExt => 4,
            Mode::Dist => 5,
            Mode::DistExt => 6,
            Mode::Match => 7,
            _ => panic!("unexpected mode"),
        };
        let error = match s.error_message {
            None => 0,
            Some("invalid literal/length code\0") => 1,
            Some("invalid distance code\0") => 2,
            Some("invalid distance too far back\0") => 3,
            _ => panic!("unexpected error"),
        };
        let t =
            Status { mode, rc, error, length: s.length, offset: s.offset, was: s.was, extra: s.extra, back: s.back };
        let filled = s.writer.len();
        record_job(out, &job, &s.bit_reader, &t);
        assert_eq!(area.as_slice(), job.window);
        assert_eq!(bytes[0], 0x9d);
        assert_eq!(bytes[end], 0x9d);
        record_writer(out, &job, filled, &bytes[1..end]);
    }
}
