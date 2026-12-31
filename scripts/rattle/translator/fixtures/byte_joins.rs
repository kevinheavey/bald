//! Exercise the real shlex quote path without handing any input to a shell.
use shlex::{QuoteError, bytes};

fn show(index: usize, words: &[&[u8]]) {
    let result = bytes::try_join(words.iter().copied());
    let unrestricted = bytes::Quoter::new().allow_nul(true).join(words.iter().copied()).unwrap();
    let restricted = match result {
        Ok(output) => {
            assert_eq!(output, unrestricted);
            true
        }
        Err(QuoteError::Nul) => false,
        Err(_) => panic!("unexpected quotation error"),
    };
    let parsed = bytes::split(&unrestricted).unwrap();
    assert_eq!(parsed.len(), words.len());
    for i in 0..words.len() {
        assert_eq!(&parsed[i][..], words[i]);
    }
    println!("{} {} {:?}", index, restricted, unrestricted);
}

fn main() {
    show(0, &[]);
    show(1, &[b""]);
    show(2, &[b"plain", b"", b"word\r\nword", b"'", b"\\\"", b"", b"~", b"$$$$"]);
    let text = ["café", "🦀", "a b", "a'b\"\\", "-", "\n"];
    let output = shlex::try_join(text.iter().copied()).unwrap();
    let parsed = shlex::split(&output).unwrap();
    assert_eq!(parsed.len(), text.len());
    for i in 0..text.len() {
        assert_eq!(parsed[i].as_str(), text[i]);
    }
    show(3, &[b"ok", output.as_bytes(), b"\0"]);
    for pair in 0..65536usize {
        let raw = [(pair >> 8) as u8, pair as u8];
        show(pair + 4, &[b"first", &raw, b"", b"last"]);
    }
}
