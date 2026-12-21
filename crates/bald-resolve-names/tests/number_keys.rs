use bald_resolve_names::{KEY_WORD, global_of_known_key, key_words, number_keys, number_range, rebase_keys};

#[test]
fn consecutive_ranges_continue_after_empty_and_sparse_words() {
    for byte in 0..8 {
        for pattern in 0..=255u64 {
            let mut seen = [[[0u8; 8]; 8]; 4];
            seen[0].fill([1; 8]);
            seen[2][byte] = std::array::from_fn(|i| ((pattern >> i) & 1) as u8);
            seen[3][7][7] = 1;
            let mut bases = [u32::MAX; 4];
            let mut bits = [u64::MAX; 4];
            let first = number_keys(&seen[..2], &mut bases[..2], &mut bits[..2], 5);
            let end = number_range(&seen, 2, &mut bases[2..], &mut bits[2..], first);
            rebase_keys(&mut bases, 17);
            assert_eq!(bits, [u64::MAX, 0, pattern << (byte * 8), 1 << 63]);
            let mut next = 17 + 5;
            for (word, marks) in seen.iter().enumerate() {
                assert_eq!(bases[word], next);
                for (bit, &present) in marks.iter().flatten().enumerate() {
                    if present != 0 {
                        let key = word * KEY_WORD + bit + 1;
                        assert_eq!(global_of_known_key(&bases, &bits, key), next);
                        next += 1;
                    }
                }
            }
            assert_eq!(next, 17 + end);
        }
    }
}

#[test]
fn an_empty_range_leaves_the_count_unchanged() {
    assert_eq!(number_keys(&[], &mut [], &mut [], u32::MAX), u32::MAX);
    assert_eq!(number_range(&[[[1; 8]; 8]], 1, &mut [], &mut [], u32::MAX), u32::MAX);
    rebase_keys(&mut [], u32::MAX);
}

#[test]
fn words_borrow_the_original_bytes_in_order() {
    let bytes: Vec<_> = (0..=255u8).collect();
    for len in 0..=bytes.len() {
        let words = key_words(&bytes[..len]);
        assert_eq!(words.len(), len / KEY_WORD);
        assert_eq!(words.as_ptr().cast::<u8>(), bytes.as_ptr());
        assert_eq!(words.as_flattened().as_flattened(), &bytes[..len / KEY_WORD * KEY_WORD]);
    }
}
