//! Isolated selected scalar validation and recovery, using the standard
//! validator as an independent oracle for both fields on every error.
use octets::{find_valid_up_to, slow};

fn check(bytes: &[u8], show: bool) {
    match std::str::from_utf8(bytes) {
        Ok(_) => {
            assert!(slow(bytes).is_ok());
            if show {
                println!("ok {}", bytes.len());
            }
        }
        Err(expected) => {
            let start = expected.valid_up_to();
            let size = expected.error_len();
            let actual = slow(bytes).unwrap_err();
            assert_eq!(actual.valid_up_to(), start);
            assert_eq!(actual.error_len(), size);
            // For an illegal leader the rejecting transition consumes
            // that byte. Otherwise it detects the following bad byte,
            // or reaches EOF inside an unfinished code point.
            let at = match size {
                None => bytes.len(),
                Some(n) if bytes[start] >= 0xC2 && bytes[start] <= 0xF4 => start + n,
                Some(_) => start,
            };
            let recovered = find_valid_up_to(bytes, at);
            assert_eq!(recovered.valid_up_to(), start);
            assert_eq!(recovered.error_len(), size);
            assert!(std::str::from_utf8(&bytes[..start]).is_ok());
            if show {
                println!("err {start} {}", size.unwrap_or(0));
            }
        }
    }
}

fn main() {
    let mut complete = 0;
    let mut prefixes = 0;
    for cp in 0..0x110000u32 {
        if let Some(c) = char::from_u32(cp) {
            let mut data = [0u8; 4];
            let bytes = c.encode_utf8(&mut data).as_bytes();
            check(bytes, false);
            complete += 1;
            for n in 1..bytes.len() {
                check(&bytes[..n], false);
                prefixes += 1;
            }
        }
    }
    println!("complete {complete} prefixes {prefixes}");
    check(&[], true);
    for a in 0..256u32 {
        let high = a as u8;
        check(&[high], true);
        for b in 0..256u32 {
            let low = b as u8;
            check(&[high, low], true);
            check(&[b'A', 0xF0, 0x9F, 0xA6, 0x80, high, low, b'!'], false);
        }
        for lead in [0xE0, 0xED] {
            check(&[0, lead, high, 0x80], true);
            check(&[0xD0, 0x80, lead, high, 0x7F], true);
        }
        for lead in [0xF0, 0xF4, 0xF5] {
            check(&[0xE2, 0x82, 0xAC, lead, high, 0xBF, 0xBF], true);
            check(&[lead, high, 0xBF, 0xFF], true);
        }
    }
    let mut buf = [b'.'; 129];
    for i in 0..buf.len() {
        buf[i] = 0xFF;
        check(&buf, true);
        buf[i] = b'.';
    }
}
