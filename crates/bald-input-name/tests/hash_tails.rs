use bald_input_name::{NH_KEY_WORDS, NameHashContext, c_str_hash2, name_bytes_hash, name_confirm};

#[test]
fn confirmation_matches_unchanged_producer_with_carries_nuls_and_unaligned_tails() {
    for seed in [0u64, u64::MAX, 0xd6e8feb86659fd93] {
        let words: [u64; NH_KEY_WORDS] =
            std::array::from_fn(|i| seed.wrapping_add((i as u64).wrapping_mul(0x9e3779b97f4a7c15)));
        let context = NameHashContext::default();
        assert!(context.install(&words));
        let keys = context.keys();
        for padding in 0..16 {
            for len in (0..66).chain([127, 128, 129, 255, 256, 257, 8191, 8192, 8193]) {
                let mut bytes = vec![0xff; padding + len];
                bytes.push(0);
                bytes.extend_from_slice(&[0xab; 16]);
                bytes.push(0);
                for value in 0..=255 {
                    if len != 0 {
                        bytes[padding + len / 2] = value;
                    }
                    let tail = &bytes[padding..];
                    let length = tail.iter().position(|&b| b == 0).unwrap();
                    let (name, route, confirm) = c_str_hash2(keys, &bytes, padding as u32);
                    assert_eq!(name, &tail[..length]);
                    assert_eq!(route, name_bytes_hash(name));
                    assert_eq!(confirm, name_confirm(keys, name), "len={len}, pad={padding}");
                }
            }
        }
    }
}

#[test]
fn hash_producers_agree_at_word_and_slice_boundaries() {
    for seed in [0, 1, 0x9e37_79b9_7f4a_7c15, u64::MAX] {
        let words: [u64; NH_KEY_WORDS] =
            std::array::from_fn(|i| seed.wrapping_add((i as u64).wrapping_mul(0xd6e8_feb8_6659_fd93)));
        let context = NameHashContext::default();
        assert!(context.install(&words));
        let keys = context.keys();
        for len in 0..=40 {
            let name: Vec<u8> = (0..len).map(|i| ((i * 73 + len * 11) % 255 + 1) as u8).collect();
            let expected = (name.as_slice(), name_bytes_hash(&name), name_confirm(keys, &name));
            for offset in 0..16 {
                let mut table = vec![0x55; offset];
                table.extend_from_slice(&name);
                // Synthetic slices need not have a terminating NUL. No
                // short load may depend on memory beyond the slice.
                assert_eq!(c_str_hash2(keys, &table, offset as u32), expected);
                table.push(0);
                let nul_end = table.len();
                table.extend(std::iter::repeat_n(0xa5, 16));
                for end in nul_end..=table.len() {
                    assert_eq!(c_str_hash2(keys, &table[..end], offset as u32), expected);
                }
            }
        }
        for len in [63, 64, 65, 8_191, 8_192, 8_193, 16_384, 16_385] {
            let mut name = vec![b'x'; len];
            name[len / 2] = 0xfe;
            let mut table = name.clone();
            table.push(0);
            assert_eq!(
                c_str_hash2(keys, &table, 0),
                (name.as_slice(), name_bytes_hash(&name), name_confirm(keys, &name)),
            );
        }
        let empty = (b"".as_slice(), name_bytes_hash(b""), name_confirm(keys, b""));
        for offset in [0, 1, u32::MAX] {
            assert_eq!(c_str_hash2(keys, &[], offset), empty);
        }
        assert_eq!(c_str_hash2(keys, b"abc", 3), empty);
        assert_eq!(c_str_hash2(keys, b"abc", u32::MAX), empty);
    }
}
