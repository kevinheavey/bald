#[kani::proof]
#[kani::unwind(3)]
fn stable_contributions_preserve_payload() {
    let keys: [(u16, u32, u16); 4] = [kani::any(), kani::any(), kani::any(), kani::any()];
    kani::assume(keys[0] <= keys[1] && keys[2] <= keys[3]);
    let make = |i: usize| {
        let mut row = [i as u8; 28];
        row[..2].copy_from_slice(&keys[i].0.to_le_bytes());
        row[4..8].copy_from_slice(&keys[i].1.to_le_bytes());
        row[16..18].copy_from_slice(&keys[i].2.to_le_bytes());
        row
    };
    let rows = [make(0), make(1), make(2), make(3)];
    let mut position = 0;
    super::merge_rows(&[&rows[0], &rows[1]], &rows[2..], |entry| {
        let i = usize::from(entry[27]);
        assert!(std::ptr::eq(entry, &rows[i]));
        let before = |j: usize| usize::from((keys[j], j) < (keys[i], i));
        let rank = before(0) + before(1) + before(2) + before(3);
        assert_eq!(position, rank);
        position += 1;
    });
    assert_eq!(position, 4);
    kani::cover!(keys[1] == keys[2], "kept wins tie");
}
#[kani::proof]
#[kani::unwind(3)]
fn rewrite_keeps_header_and_moves_middle_record() {
    let [a, b, c, x, y, z]: [u8; 6] = kani::any();
    let original = super::types::Records { bytes: vec![42, a, b, c, x], offsets: vec![1, 2, 3] };
    let first = [y, z];
    let last = [a];
    let mut offsets = [0u32; 3];
    let mut data = [0u8; 5];
    let (mut n, mut pos) = (0, 0);
    super::rewrite(&original, [(0, &first[..]), (2, &last[..])], |bytes, kept| {
        if let Some((old, at)) = kept {
            for o in super::rebased(old, at, pos) {
                offsets[n] = o;
                n += 1;
            }
        } else {
            offsets[n] = pos as u32;
            n += 1;
        }
        data[pos..pos + bytes.len()].copy_from_slice(bytes);
        pos += bytes.len();
        Ok(())
    })
    .unwrap();
    assert_eq!((n, pos), (3, 5));
    assert_eq!((offsets[0], offsets[1], offsets[2]), (1, 3, 4));
    assert_eq!((data[0], data[1], data[2], data[3], data[4]), (42, y, z, b, a));
    kani::cover!(first == [c, x] && a != b, "swap records of unequal lengths");
}
#[kani::proof]
#[kani::unwind(4)]
fn collisions_only_count_unchanged_records() {
    let [x, y, z]: [u8; 3] = kani::any();
    let i = usize::from(kani::any::<u8>() % 3);
    let record = [i as u8];
    let conflict = super::collides_with(&record, i != 1, |r| r == [x] || r == [y, z]);
    assert_eq!(conflict, i == 1 && x == 1);
    kani::cover!(!conflict && x == i as u8, "overwritten value may be reused");
}
