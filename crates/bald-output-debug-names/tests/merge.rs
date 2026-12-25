use bald_binary_read::endian::Endian;
use bald_output_debug_names::merge;

/// The DWARF 5 name hash: DJB over ASCII-lowercased bytes.
fn djb(bytes: &[u8]) -> u32 {
    bytes.iter().fold(5381u32, |hash, byte| hash.wrapping_mul(33).wrapping_add(u32::from(byte.to_ascii_lowercase())))
}

fn unit(endian: Endian, cu: u32) -> Vec<u8> {
    let abbreviation = [1, 0x34, 3, 0x13, 4, 0x19, 0, 0, 0];
    let mut bytes = vec![0; 4];
    bytes.extend_from_slice(&endian.bytes16(5));
    bytes.extend_from_slice(&[0, 0]);
    // One CU, bucket, name and entry; no type units or augmentation.
    for value in [1, 0, 0, 1, 1, abbreviation.len() as u32, 0, cu, 1, 0x7c9b_0c46, 1, 0] {
        bytes.extend_from_slice(&endian.bytes32(value));
    }
    bytes.extend_from_slice(&abbreviation);
    bytes.push(1);
    bytes.extend_from_slice(&endian.bytes32(17));
    bytes.push(0);
    bytes.resize(bytes.len().next_multiple_of(4), 0);
    let length = bytes.len() as u32 - 4;
    bytes[..4].copy_from_slice(&endian.bytes32(length));
    bytes
}

#[test]
fn coalesces_names_and_rebases_implicit_compilation_unit_indexes() {
    for endian in [Endian::Little, Endian::Big] {
        let names = [unit(endian, 12), unit(endian, 24)].concat();
        let merged = merge(&names, b"\0name\0", endian).unwrap();
        assert_eq!(endian.read32(&merged, 8), Some(2));
        assert_eq!(endian.read32(&merged, 24), Some(1));
        assert_eq!(endian.read32(&merged, 36), Some(12));
        assert_eq!(endian.read32(&merged, 40), Some(24));
        assert_eq!(merge(&merged, b"\0name\0", endian).unwrap(), merged);
    }
}

#[test]
fn rejects_truncation_bad_counts_and_unsupported_units() {
    for endian in [Endian::Little, Endian::Big] {
        let original = unit(endian, 12);
        for length in 1..original.len() {
            assert!(merge(&original[..length], b"\0name\0", endian).is_err(), "{endian:?}: {length}");
        }
        for (at, value) in [(0, u32::MAX), (8, u32::MAX), (12, 1), (24, u32::MAX), (28, u32::MAX)] {
            let mut bad = original.clone();
            bad[at..at + 4].copy_from_slice(&endian.bytes32(value));
            assert!(merge(&bad, b"\0name\0", endian).is_err(), "{endian:?}: {at}");
        }
        assert!(merge(&original, b"\0unterminated", endian).is_err());
    }
}

#[test]
fn name_scanning_and_hashing_cover_every_length() {
    for endian in [Endian::Little, Endian::Big] {
        let mut strings = vec![0];
        let mut names = Vec::new();
        for length in 0..512 {
            let offset = strings.len() as u32;
            for i in 0..length {
                strings.push(match (length + i) % 4 {
                    0 => b'A' + (i % 26) as u8,
                    1 => b'z' - (i % 26) as u8,
                    2 => b'0' + (i % 10) as u8,
                    _ => b'_',
                });
            }
            if length != 0 && length % 13 == 0 {
                strings.push(0xff);
            }
            strings.push(0);
            let mut input = unit(endian, length as u32 * 17);
            input[48..52].copy_from_slice(&endian.bytes32(offset));
            names.extend(input);
        }
        let merged = merge(&names, &strings, endian).unwrap();
        let word = |at: usize| endian.read32(&merged, at).unwrap();
        assert_eq!([word(8), word(20), word(24)], [512, 512, 512]);
        let hashes = 36 + 4 * 512 + 4 * 512;
        let offsets = hashes + 4 * 512;
        for row in 0..512 {
            let string = word(offsets + 4 * row) as usize;
            let name = &strings[string..string + strings[string..].iter().position(|&b| b == 0).unwrap()];
            // Non-ASCII names keep the producer's hash.
            let expected = if name.is_ascii() { djb(name) } else { 0x7c9b_0c46 };
            assert_eq!(word(hashes + 4 * row), expected);
        }
        assert_eq!(merge(&merged, &strings, endian).unwrap(), merged);
    }
}

#[test]
fn borrowed_word_tables_read_unaligned_offsets_and_truncations() {
    for endian in [Endian::Little, Endian::Big] {
        for augmentation in [0, 1, 3] {
            for strings in [b"\0name\0".as_slice(), b"\0\xc3\x84\0"] {
                let mut bytes = unit(endian, 12);
                bytes.splice(36..36, vec![b'X'; augmentation]);
                bytes[32..36].copy_from_slice(&endian.bytes32(augmentation as u32));
                let length = bytes.len() as u32 - 4;
                bytes[..4].copy_from_slice(&endian.bytes32(length));
                let expected = merge(&bytes, strings, endian).unwrap();
                let mut unaligned = vec![0x55];
                unaligned.extend_from_slice(&bytes);
                assert_eq!(merge(&unaligned[1..], strings, endian).unwrap(), expected);
                // Update the outer length so each prefix reaches table parsing
                // rather than failing only the outer section-size check.
                for end in 4..bytes.len() {
                    let mut truncated = bytes[..end].to_vec();
                    truncated[..4].copy_from_slice(&endian.bytes32(end as u32 - 4));
                    // Only the trailing alignment padding may be cut off.
                    match merge(&truncated, strings, endian) {
                        Ok(actual) => {
                            assert_eq!(actual, expected, "{endian:?}: {end}");
                            assert!(bytes[end..].iter().all(|&b| b == 0), "{endian:?}: {end}");
                        }
                        Err(_) => assert!(end < bytes.len()),
                    }
                }
                let bucket = 40 + augmentation;
                bytes[bucket..bucket + 4].copy_from_slice(&endian.bytes32(2));
                assert_eq!(
                    merge(&bytes, strings, endian).unwrap_err().to_string(),
                    "invalid .debug_names bucket index"
                );
            }
        }
    }
}

#[test]
fn accepts_type_unit_tables_and_preserves_compile_unit_entries() {
    for endian in [Endian::Little, Endian::Big] {
        let original = unit(endian, 12);
        let mut input = original.clone();
        input[12..16].copy_from_slice(&endian.bytes32(1));
        input[16..20].copy_from_slice(&endian.bytes32(1));
        input.splice(40..40, [0u8; 12]);
        let length = input.len() as u32 - 4;
        input[..4].copy_from_slice(&endian.bytes32(length));
        assert_eq!(merge(&input, b"\0name\0", endian).unwrap(), merge(&original, b"\0name\0", endian).unwrap());
    }
}

/// One unit whose `names` all have the same list of `entries` entries.
fn shared_list(names: u32, entries: usize) -> (Vec<u8>, Vec<u8>) {
    let abbreviation = [1, 0x2e, 3, 0x0b, 0, 0, 0];
    let mut bytes = vec![0; 4];
    let words = |bytes: &mut Vec<u8>, words: &[u32]| {
        for word in words {
            bytes.extend_from_slice(&word.to_le_bytes());
        }
    };
    let mut strings = Vec::new();
    let mut offsets = Vec::new();
    for name in 0..names {
        offsets.push(strings.len() as u32);
        strings.extend_from_slice(format!("n{name}\0").as_bytes());
    }
    // One CU, no hash table.
    words(&mut bytes, &[5, 1, 0, 0, 0, names, abbreviation.len() as u32, 0, 0]);
    words(&mut bytes, &offsets);
    words(&mut bytes, &vec![0; names as usize]);
    bytes.extend_from_slice(&abbreviation);
    bytes.extend([1, 5].repeat(entries));
    bytes.push(0);
    let length = bytes.len() as u32 - 4;
    bytes[..4].copy_from_slice(&length.to_le_bytes());
    (bytes, strings)
}

#[test]
fn names_that_share_a_long_entry_list_are_refused() {
    let (names, strings) = shared_list(20, 100);
    let merged = merge(&names, &strings, Endian::Little).unwrap();
    assert!(merged.len() > 20 * 100 * 3);
    // These would take 40 GB.
    let (names, strings) = shared_list(40_000, 40_000);
    let error = merge(&names, &strings, Endian::Little).unwrap_err();
    assert!(error.to_string().contains("overlap"), "{error}");
}
