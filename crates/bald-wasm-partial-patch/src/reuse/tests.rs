use super::{Reloc, decode, encode};

#[test]
fn all_tags_round_trip_at_the_end_of_the_body() {
    let body = b"0123456789";
    // Independently specify the field widths for kinds 0 through 27.
    let widths = [5, 5, 4, 5, 5, 4, 5, 5, 4, 4, 5, 5, 5, 4, 10, 10, 8, 10, 10, 8, 5, 5, 8, 4, 10, 10, 4, 8];
    let mut rows: Vec<_> = widths
        .into_iter()
        .enumerate()
        .map(|(kind, width)| Reloc {
            kind: kind as u8,
            offset: body.len() - width,
            index: u32::MAX - kind as u32,
            addend: if kind % 2 == 0 { i64::MIN } else { i64::MAX },
        })
        .collect();
    let bytes = encode(body, &rows);
    assert_eq!(bytes.len(), 16 + body.len() + 21 * widths.len());
    let (decoded, actual) = decode(&bytes).unwrap();
    assert_eq!(decoded, body);
    assert_eq!(actual.len(), rows.len());
    let fields = |r: &Reloc| (r.kind, r.offset, r.index, r.addend);
    for (wanted, found) in rows.iter().zip(&actual) {
        assert_eq!(fields(wanted), fields(found));
    }
    for i in 0..rows.len() {
        rows[i].offset += 1;
        assert!(decode(&encode(body, &rows)).is_none());
        rows[i].offset -= 1;
    }
    rows[27].kind = 28;
    assert!(decode(&encode(body, &rows)).is_none());
    rows[27].kind = 27;
    rows[27].offset = usize::MAX;
    assert!(decode(&encode(body, &rows)).is_none());
}

#[test]
fn exact_lengths_and_counts_are_required() {
    let mut bytes = encode(&[0; 10], &[Reloc { kind: 0, offset: 5, index: 123, addend: -3 }]);
    assert_eq!(bytes.len(), 47);
    for count in [0, 1, 2, u64::MAX] {
        bytes[18..26].copy_from_slice(&count.to_le_bytes());
        for end in 0..=bytes.len() {
            assert_eq!(decode(&bytes[..end]).is_some(), matches!((end, count), (26, 0) | (47, 1)));
        }
    }
    bytes[..8].copy_from_slice(&u64::MAX.to_le_bytes());
    assert!(decode(&bytes).is_none());
}
