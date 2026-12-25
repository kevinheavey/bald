use bald_input_cache_check::{BlobCheck, blob_check, names_check, table_check};

#[test]
fn table_checks_are_ordered_rotations_of_the_parts() {
    for key_len in [0, 1, 31, 8208, 16416] {
        let keys: Vec<u8> = (0..key_len).map(|i| (i * 37) as u8).collect();
        let common = blob_check(&keys);
        for rotation in 0..5 {
            let tables: Vec<Vec<u8>> = (0..5)
                .map(|i| (0..[0, 1, 33, 64, 256][(i + rotation) % 5]).map(|j| (i * 13 + j * 7) as u8).collect())
                .collect();
            let [a, b, c, d, e]: [&[u8]; 5] = std::array::from_fn(|i| tables[i].as_slice());
            // An independent copy of the wire formula, including empty tables.
            let chain = |start: u32, parts: &[&[u8]]| {
                parts.iter().fold(start, |check, part| check.rotate_left(5) ^ blob_check(part))
            };
            let names = names_check([a, b, c]);
            assert_eq!(names, chain(0, &[a, b, c]));
            assert_eq!(table_check(names, common, [d, e]), chain(names ^ common, &[d, e]));
        }
    }
}

#[test]
fn a_region_checked_in_pieces_has_its_own_check() {
    let bytes: Vec<u8> = (0..5000u32).map(|i| ((i * 37) >> 3) as u8).collect();
    for len in [0, 1, 16, 240, 241, 1024, 5000] {
        for piece in [1, 7, 256, 5000] {
            let mut check = BlobCheck::default();
            bytes[..len].chunks(piece).for_each(|piece| check.write(piece));
            assert_eq!(check.finish(), blob_check(&bytes[..len]));
        }
    }
}
