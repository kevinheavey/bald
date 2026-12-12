use super::Reloc;
#[kani::proof]
#[kani::unwind(3)]
fn patch_body_and_row() {
    let body: [u8; 10] = kani::any();
    let r = Reloc { kind: kani::any(), offset: kani::any(), index: kani::any(), addend: kani::any() };
    let width = match r.kind {
        2 | 5 | 8 | 9 | 13 | 23 | 26 => 4,
        16 | 19 | 22 | 27 => 8,
        14 | 15 | 17 | 18 | 24 | 25 => 10,
        _ => 5,
    };
    let valid = r.kind <= 27 && r.offset <= 10 - width;
    let bytes = super::encode(&body, std::slice::from_ref(&r));
    assert_eq!(bytes.len(), 47);
    let decoded = super::decode(&bytes);
    assert_eq!(decoded.is_some(), valid);
    if let Some((data, rows)) = decoded {
        assert_eq!(rows.len(), 1);
        assert_eq!(data.len(), 10);
        let i: usize = kani::any();
        kani::assume(i < 10);
        assert_eq!(data[i], body[i]);
        let row = &rows[0];
        assert_eq!((row.kind, row.offset, row.index, row.addend), (r.kind, r.offset, r.index, r.addend));
        kani::cover!(r.offset + width == 10, "last field ends at body end");
    }
}
#[kani::proof]
#[kani::unwind(3)]
fn incomplete_or_miscounted_rows() {
    let mut bytes = [0; 47];
    bytes[0] = 10;
    let end: usize = kani::any();
    kani::assume(end <= 47);
    bytes[18] = kani::any();
    let result = super::decode(&bytes[..end]);
    assert_eq!(result.is_some(), (end == 26 && bytes[18] == 0) || (end == 47 && bytes[18] == 1));
    kani::cover!(end == 46 && bytes[18] == 1, "truncated final byte");
}
