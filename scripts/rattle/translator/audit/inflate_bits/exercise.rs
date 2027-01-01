// Only in the private fixtures. Check the preconditions again before raw operations.
pub fn exercise(
    bytes: &[u8],
    start: usize,
    first: usize,
    widths: &[u8],
    steps: &[(u8, usize, u64)],
    answers: &mut Vec<u8>,
) {
    use std::io::Read;
    let mut visible = &bytes[start..start + first];
    let mut r = BitReader::new(visible);
    let mut checked = 0;
    while checked < widths.len() {
        assert!(widths[checked] <= 56);
        checked += 1;
    }
    for &(op, arg, value) in steps {
        let b = r.bits_in_buffer() as usize;
        let left = r.bytes_remaining();
        let position = visible.len() - left;
        let n = arg as u8;
        let code = match op {
            0 => {
                assert!(arg < 64 && b < 64 && b + arg <= 64 && r.hold() < 1u64 << b);
                r.prime(n, value);
                Ok(0)
            }
            1 => {
                assert!(arg <= 64);
                r.need_bits(arg).map(|()| 0)
            }
            2 => {
                assert!(b < 64);
                r.pull_byte().map(|byte| byte as u64)
            }
            3 => {
                assert!(left >= 8 && b < 64);
                unsafe { r.refill() };
                Ok(0)
            }
            4 => {
                assert!(arg < 64);
                Ok(r.bits(arg))
            }
            5 => {
                assert!(arg < 64 && arg <= b);
                r.drop_bits(n);
                Ok(0)
            }
            6 => {
                assert!(position >= b / 8);
                r.return_unused_bytes();
                Ok(0)
            }
            7 => {
                r.next_byte_boundary();
                Ok(0)
            }
            8 => {
                r.init_bits();
                Ok(0)
            }
            9 => {
                assert!(b < 40);
                let (buf, len) = r.start_sync_search();
                answers.extend_from_slice(&buf);
                Ok(len as u64)
            }
            10 => {
                assert!(arg <= u32::MAX as usize);
                r.advance(arg);
                Ok(0)
            }
            11 => {
                visible = &bytes[arg..arg + value as usize];
                unsafe { r.update_slice(visible.as_ptr(), visible.len()) };
                Ok(0)
            }
            12 => {
                assert_eq!(b, 0);
                let mut buf = vec![0xd7; arg];
                let got = r.read(&mut buf).unwrap();
                answers.extend_from_slice(&buf);
                Ok(got as u64)
            }
            13 => {
                assert!(left >= 8 && arg <= 56 && b < 8 && r.hold() < 1u64 << b);
                Ok(unsafe { r.fast(n) })
            }
            14 => {
                assert!(arg <= 56 && b < 8 && r.hold() < 1u64 << b);
                r.slow(n)
            }
            15 => {
                assert!(left >= 15 && b < 8 && r.hold() < 1u64 << b);
                let mut out = vec![0xcdcdcdcdcdcdcdcd; widths.len()];
                let i = unsafe { r.codes(widths, &mut out) };
                for v in out {
                    answers.extend_from_slice(&v.to_le_bytes());
                }
                Ok(i as u64)
            }
            _ => unreachable!(),
        };
        let (status, answer) = match code {
            Ok(x) => (0, x),
            Err(ReturnCode::Ok) => (1, 0),
            Err(_) => panic!("unexpected status"),
        };
        let remaining = r.bytes_remaining();
        let used = visible.len() - remaining;
        assert_eq!(r.as_slice(), &visible[used..]);
        assert_eq!(r.as_ptr(), visible[used..].as_ptr());
        assert_eq!(r.as_mut_ptr(), visible[used..].as_ptr() as *mut u8);
        answers.push(status);
        answers.extend_from_slice(&answer.to_le_bytes());
        answers.push(r.bits_in_buffer());
        answers.extend_from_slice(&r.hold().to_le_bytes());
        answers.extend_from_slice(&(used as u32).to_le_bytes());
        answers.extend_from_slice(&(remaining as u32).to_le_bytes());
        answers.extend_from_slice(&(r.bytes_remaining_including_buffer() as u32).to_le_bytes());
    }
}
