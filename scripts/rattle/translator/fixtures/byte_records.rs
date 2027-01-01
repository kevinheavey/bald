//! Short reads split CRLF and arbitrary byte terminators. Check the
//! unread suffix after a callback stops or returns an error.
use bstr::io::BufReadExt;
use std::io::{self, BufRead, ErrorKind, Read};

struct Input<'a> {
    bytes: &'a [u8],
    width: usize,
    used: usize,
    error: Option<usize>,
}

impl Read for Input<'_> {
    fn read(&mut self, out: &mut [u8]) -> io::Result<usize> {
        let bytes = self.fill_buf()?;
        let count = bytes.len().min(out.len());
        out[..count].copy_from_slice(&bytes[..count]);
        self.consume(count);
        Ok(count)
    }
}

impl BufRead for Input<'_> {
    fn fill_buf(&mut self) -> io::Result<&[u8]> {
        if self.error == Some(self.used) {
            return Err(io::Error::from(ErrorKind::InvalidData));
        }
        let end = self.error.unwrap_or(self.bytes.len()).min(self.used + self.width);
        Ok(&self.bytes[self.used..end])
    }

    fn consume(&mut self, n: usize) {
        self.used += n;
        assert!(self.used <= self.bytes.len());
    }
}

fn run(bytes: &[u8], width: usize, sep: u8) {
    let source = || Input { bytes, width, used: 0, error: None };
    let lines = source().byte_lines().collect::<io::Result<Vec<_>>>().unwrap();
    let records = source().byte_records(sep).collect::<io::Result<Vec<_>>>().unwrap();
    let mut i = 0;
    source()
        .for_byte_line(|line| {
            assert_eq!(line, lines[i]);
            i += 1;
            Ok(true)
        })
        .unwrap();
    assert_eq!(i, lines.len());
    let mut i = 0;
    source()
        .for_byte_record(sep, |r| {
            assert_eq!(r, records[i]);
            i += 1;
            Ok(true)
        })
        .unwrap();
    assert_eq!(i, records.len());
    let mut text = Vec::new();
    source()
        .for_byte_line_with_terminator(|r| {
            text.extend_from_slice(r);
            Ok(true)
        })
        .unwrap();
    assert_eq!(text, bytes);
    let mut offset = 0;
    let mut direct = bytes;
    direct
        .for_byte_record_with_terminator(sep, |part| {
            if part.last() == Some(&sep) {
                assert_eq!(bytes[offset..].as_ptr(), part.as_ptr());
            }
            offset += part.len();
            Ok(true)
        })
        .unwrap();
    assert_eq!(offset, bytes.len());
    assert!(direct.is_empty());
    for reject in [false, true] {
        let mut stream = source();
        let mut prefix = Vec::new();
        let mut seen = 0;
        let status = stream.for_byte_record_with_terminator(sep, |part| {
            seen += 1;
            prefix.extend_from_slice(part);
            if seen == 2 && reject { Err(io::Error::from(ErrorKind::InvalidInput)) } else { Ok(seen < 2) }
        });
        assert_eq!(&bytes[..stream.used], prefix.as_slice());
        assert_eq!(status.is_err(), reject && seen == 2);
        let kind = status.err().map(|e| e.kind());
        println!("{width} {sep} {lines:?} {records:?} {seen} {kind:?} {:?}", &bytes[stream.used..]);
    }
}

fn errors(input: &[u8]) {
    for at in 0..=input.len() {
        for width in [1, 2, 7, 16] {
            let mut reader = Input { bytes: input, width, used: 0, error: Some(at) };
            let mut complete = Vec::new();
            let err = reader
                .for_byte_line_with_terminator(|part| {
                    complete.extend_from_slice(part);
                    Ok(true)
                })
                .unwrap_err();
            assert_eq!(err.kind(), ErrorKind::InvalidData);
            assert_eq!(reader.used, at);
            assert_eq!(complete.len(), input[..at].iter().rposition(|&b| b == b'\n').map_or(0, |n| n + 1));
            println!("read {at} {width} {:?} {complete:?}", err.kind());
        }
    }
}

fn main() {
    for input in [b"".as_slice(), b"\r\n\n", b"\0\0\0", b"\xff\0x\r", b"raw\nwith\r\ntail"] {
        for width in [1, 2, 3, 32] {
            run(input, width, b'\n');
        }
    }
    for b in 0..=255u8 {
        run(&[b, 0, b'\r', b'\n', b'\n', 255, b, b'\r'], usize::from(b % 9) + 1, b);
    }
    errors(b"\xff\nabc\r\n\nxyz");
}
