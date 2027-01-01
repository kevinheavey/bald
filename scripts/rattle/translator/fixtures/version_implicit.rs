//! Record every decision of the GNU assumed-script byte validator. The
//! full dependency graph and the isolated module run this same client.
use bald_version_script_lex::implicit::valid_gnu_version_bytes as accepts;

fn short_inputs() {
    let alphabet = b"\0\xff \nA1{}/*#:\\\"];";
    assert_eq!(alphabet.len(), 16);
    let mut input = [0u8; 5];
    let mut outcomes = [0u32; 32];
    let mut count = 0;
    let mut width = 1;
    for len in 0..=input.len() {
        for mut ordinal in 0..width {
            for byte in &mut input[..len] {
                *byte = alphabet[ordinal % alphabet.len()];
                ordinal /= alphabet.len();
            }
            if accepts(&input[..len]) {
                outcomes[(count / 32) % 32] |= 1 << (count % 32);
            }
            count += 1;
            if count % 1024 == 0 {
                println!("{count} {outcomes:?}");
                outcomes.fill(0);
            }
        }
        width *= alphabet.len();
    }
    assert_eq!(count, 1_118_481);
    println!("{count} {outcomes:?}");
}

fn main() {
    // Lexical acceptance does not imply balanced braces or a valid parse.
    assert!(accepts(b"} A1 { global: n::s::*; local: [!a-z]?; };"));
    assert!(accepts(b"/*\0\x80*/{ \"\0\xff\"; #\x81\n }"));
    assert!(accepts(b"{{ a::1; }"));
    assert!(!accepts(b"1"));
    assert!(!accepts(b"\"tag\""));
    assert!(!accepts(b"tag/*/"));
    assert!(!accepts(b"{\"unterminated"));
    assert!(!accepts(b"{A:\xff;}"));
    short_inputs();
    for b in 0..=255u8 {
        let modes = [
            accepts(&[b]),
            accepts(&[b'A', b]),
            accepts(&[b'{', b, b'}']),
            accepts(&[b'{', b'A', b, b'}']),
            accepts(&[b'{', b'A', b':', b':', b, b'}']),
            accepts(&[b'{', b'"', b, b'"', b'}']),
            accepts(&[b'/', b'*', b, b'*', b'/']),
            accepts(&[b'#', b, b'\n']),
            accepts(&[b'{', b'\\', b, b';', b'}']),
            accepts(&[b'{', b'[', b, b']', b';', b'}']),
        ];
        println!("{b} {modes:?}");
    }
}
