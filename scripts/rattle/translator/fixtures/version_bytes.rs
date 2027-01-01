//! Exhaust the byte pairs that affect run ends, double colons and literal
//! export names. Include the empty suffix and positions on both sides of
//! the 16, 32 and 64 byte boundaries in the longer cases.
use lex_bytes::export_list::{expect, name_byte, skip, space};
use lex_bytes::{
    GNU_PATTERN_SPECIAL, IMPLICIT_SPECIAL, LLD_PATTERN_SPECIAL, SPECIAL, TAG_SPECIAL, gnu_colons, plain_run_end,
};

fn check(input: &[u8], at: usize) -> [usize; 7] {
    let mut result = [0; 7];
    for (idx, table) in
        [&SPECIAL, &GNU_PATTERN_SPECIAL, &LLD_PATTERN_SPECIAL, &TAG_SPECIAL, &IMPLICIT_SPECIAL].into_iter().enumerate()
    {
        let end = plain_run_end(input, at, table);
        assert!(at <= end && end <= input.len());
        assert!(input[at..end].iter().all(|&b| !table[b as usize]));
        if end < input.len() {
            assert!(table[input[end] as usize]);
        }
        result[idx] = end;
    }
    let pos = skip(input, at);
    assert!(input[at..pos].iter().all(|&b| space(b)));
    assert!(pos == input.len() || !space(input[pos]));
    for token in [b"".as_slice(), b"::", b"global:", b"local:", b";", b"\xff"] {
        let end = pos + token.len();
        assert_eq!(expect(input, at, token), (input.get(pos..end) == Some(token)).then_some(end));
    }
    result[5] = pos;
    result[6] = gnu_colons(&input[at..]) as usize;
    result
}

fn main() {
    for x in 0..=255u8 {
        assert_eq!(space(x), matches!(x, b'\n' | b'\t' | b'\r' | b' '));
        if name_byte(x) {
            assert!(x < 128 && !GNU_PATTERN_SPECIAL[x as usize]);
            assert!(!br#""*?\]"#.contains(&x));
        }
        let mut pairs = Vec::new();
        for y in 0..=255u8 {
            let input = [x, y];
            assert_eq!(gnu_colons(&input), (x == b':') == (y == b':'));
            pairs.push(check(&input, 0));
        }
        println!("{x} {} {} {pairs:?}", name_byte(x), space(x));
    }
    for size in [0, 1, 15, 16, 17, 31, 32, 33, 63, 64, 65, 255, 256, 257, 4096] {
        let mut input = vec![b'a'; size];
        let mut records = vec![check(&input, size), check(&input, 0)];
        for word in
            [b"::".as_slice(), b":::", b"::::", b":a:", b"::a:::b", b"\t \rglobal:", b"\nlocal:", b" ;", b"\xff"]
        {
            input.truncate(size);
            input.extend_from_slice(word);
            records.push(check(&input, 0));
            for at in size..=input.len() {
                records.push(check(&input, at));
            }
        }
        println!("{size} {records:?}");
    }
}
