use super::{CALLBACKS, OrderedDefinitions, Row, TLS, decode_rows, encode_row};
use bald_cache_codec::Cursor;

// Keep both nested loop counts concrete. Check the actual encoded
// count and the space remaining at each read before substituting it.
#[allow(dead_code, reason = "called through kani::stub")]
fn fixture_count<'a: 'a, const WIDTH: usize>(c: &mut Cursor<'a>) -> Option<usize> {
    let expected = match WIDTH {
        48 => 1,
        20 => 2,
        _ => panic!("unexpected collection in row fixture"),
    };
    assert_eq!(c.num(), Some(expected));
    assert!(expected <= c.remaining_len() / WIDTH);
    Some(expected)
}

// One wire row, with a one-byte owner key and two definition records.
// Construct the raw list directly so duplicate and reversed keys also
// reach the reader, without normalization by PendingRow::finish.
#[kani::proof]
#[kani::unwind(5)]
#[kani::stub(bald_cache_codec::Cursor::count, fixture_count)]
fn row_geometry_and_definition_order_are_checked_before_replay() {
    let tls: bool = kani::any();
    let want_tls: bool = kani::any();
    let a: (u128, u32) = kani::any();
    let b: (u128, u32) = kani::any();
    let row = Row {
        owner: kani::any(),
        ordinal: kani::any(),
        output: kani::any(),
        alignment: kani::any(),
        offset: kani::any(),
        len: kani::any(),
        key: vec![kani::any()],
        name: (if tls { *b".tls" } else { *b"x$ab" }).to_vec(),
        definitions: OrderedDefinitions(vec![a, b]),
    };
    let mut bytes = Vec::with_capacity(109);
    bytes.extend_from_slice(&1u64.to_le_bytes());
    encode_row(&row, &mut bytes);
    assert_eq!(bytes.len(), 109);
    let decoded = decode_rows(&bytes, if want_tls { TLS } else { CALLBACKS });
    let align = row.alignment;
    let valid = want_tls == tls
        && row.owner != u32::MAX
        && row.output <= i32::MAX as u32
        && align > 0
        && align <= 8192
        && align & (align - 1) == 0
        && u128::from(row.offset) + u128::from(row.len) <= u128::from(u64::MAX)
        && a.0 < b.0;
    assert_eq!(decoded.is_some(), valid);
    if let Some(rows) = decoded {
        assert_eq!(rows.len(), 1);
        let out = &rows[0];
        assert_eq!(
            (out.owner, out.ordinal, out.output, out.alignment),
            (row.owner, row.ordinal, row.output, row.alignment)
        );
        assert_eq!((out.offset, out.len), (row.offset, row.len));
        assert_eq!(out.key, row.key);
        assert_eq!(out.name, row.name);
        assert_eq!(out.definitions.len(), 2);
        assert_eq!(out.definitions[0], a);
        assert_eq!(out.definitions[1], b);
    }
    kani::cover!(valid && tls && align == 8192, "a TLS row with maximum alignment round trips");
    kani::cover!(
        valid && !tls && row.offset + row.len == u64::MAX,
        "a callback row at the last representable end round trips"
    );
}

// Exercise the real reader for both record widths and every slice length
// up to the fixture size. Use wide arithmetic for the required wire size.
#[kani::proof]
fn row_and_definition_counts_fit_the_remaining_bytes() {
    let count: u64 = kani::any();
    let len = kani::any_where(|&n: &usize| n <= 109);
    let width = if kani::any() { 48 } else { 20 };
    let mut bytes = [0u8; 109];
    bytes[..8].copy_from_slice(&count.to_le_bytes());
    let mut cursor = Cursor::new(&bytes[..len]);
    let got = if width == 48 { cursor.count::<48>() } else { cursor.count::<20>() };
    let fits = 8 + u128::from(count) * width as u128 <= len as u128;
    assert_eq!(got, fits.then_some(count as usize));
    if fits {
        assert_eq!(cursor.remaining_len(), len - 8);
    }
    kani::cover!(len < 8 && got.is_none(), "truncated count");
    kani::cover!(width == 20 && len == 48 && got == Some(2), "two definitions fit exactly");
    kani::cover!(width == 48 && len == 55 && count == 1 && got.is_none(), "one byte short of a row");
}
