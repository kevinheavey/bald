//! GNU `-export:` directives with syntax errors keep what precedes the error.
use bald_binary_read::endian::{ByteOrder, Le};
use bald_coff::CoffObject;
use bald_pe_definition::{invalid_export_ordinal, parse_module_definition};
use bald_pe_export_request::ExportRequest;
use bald_pe_gnu_directives::exports;

fn exported(value: &[u8]) -> Option<Vec<ExportRequest>> {
    let data = [b"-export:".as_slice(), value].concat();
    let mut bytes = vec![0; 60];
    Le::put_at::<u16>(&mut bytes, 0, 0x8664u16);
    Le::put_at(&mut bytes, 2, 1u16);
    Le::put_at(&mut bytes, 8, 60 + data.len() as u32);
    bytes[20..28].copy_from_slice(b".drectve");
    Le::put_at(&mut bytes, 36, data.len() as u32);
    Le::put_at(&mut bytes, 40, 60u32);
    Le::put_at::<u32>(&mut bytes, 56, 0x00100a00u32);
    bytes.extend_from_slice(&data);
    bytes.extend_from_slice(&4u32.to_le_bytes());
    exports(&CoffObject::parse("test.obj", &bytes).unwrap()).ok()
}

/// The exports of the longest part of `value`, cut before a separator, that
/// parses.
fn longest(value: &[u8]) -> Option<Vec<ExportRequest>> {
    let value = value.trim_ascii();
    let cut = |&at: &usize| value[at].is_ascii_whitespace() || matches!(value[at], b',' | b'@' | b'=');
    for end in std::iter::once(value.len()).chain((0..value.len()).rev().filter(cut)) {
        match parse_module_definition("test.obj", &[b"EXPORTS\n", &value[..end], b"\n"].concat(), true) {
            Ok(definition) => return Some(definition.exports),
            Err(error) if invalid_export_ordinal(&error) => return None,
            Err(_) => {}
        }
    }
    Some(Vec::new())
}

#[test]
fn recovery_keeps_the_longest_part_that_parses() {
    const PARTS: [&[u8]; 28] = [
        b" ",
        b" ",
        b" ",
        b"\t",
        b"=",
        b"=",
        b"==",
        b",",
        b",",
        b"@",
        b"@3",
        b"@70000",
        b"@1@2",
        b"foo",
        b"bar",
        b"a",
        b"DATA",
        b"NONAME",
        b"\"",
        b"'",
        b"\"x y\"",
        b".",
        b";",
        b"\xff+",
        b"x.y",
        b" . ",
        b". ",
        b"'x'.'y z'",
    ];
    let mut state = 7u64;
    let mut random = |below: usize| {
        state = state.wrapping_mul(0x5851_f42d_4c95_7f2d).wrapping_add(0x1405_7b7e_f767_814f);
        (state >> 33) as usize % below
    };
    for _ in 0..40_000 {
        let mut value = [b"foo".as_slice(), b"VERSION", b"'q'", b""][random(12).saturating_sub(8)].to_vec();
        for _ in 0..random(12) {
            value.extend_from_slice(PARTS[random(PARTS.len())]);
        }
        let (actual, expected) = (exported(&value), longest(&value));
        assert_eq!(format!("{actual:?}"), format!("{expected:?}"), "{}", value.escape_ascii());
    }
}

#[test]
fn an_error_before_many_tokens_is_not_met_once_for_each() {
    for (error, tail) in
        [("= =", "a "), ("= =", "= "), ("= =", ", "), ("= =", "' "), ("= , x.y", "a "), ("= , x .y", "'a'.b ")]
    {
        let value = format!("foo {error} {}", tail.repeat(100_000));
        let requests = exported(value.as_bytes()).unwrap();
        assert_eq!(requests.len(), 1);
        assert_eq!(requests[0].table_name(), b"foo".as_slice());
    }
}
