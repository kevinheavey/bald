use bald_elf_replace_eh::{empty, header, moved, parse};

/// Two signed or unsigned 16-bit FDEs sharing a zR CIE. The second PC
/// precedes the first after adding each displacement to its own field.
fn records(encoding: u8, raw: [u16; 2]) -> [u8; 52] {
    let mut bytes = [0; 52];
    bytes[..20].copy_from_slice(&[16, 0, 0, 0, 0, 0, 0, 0, 1, b'z', b'R', 0, 1, 0x78, 16, 1, encoding, 0, 0, 0]);
    for (i, location) in raw.into_iter().enumerate() {
        let at = 20 + 16 * i;
        bytes[at] = 12;
        bytes[at + 4] = (at + 4) as u8;
        bytes[at + 8..at + 10].copy_from_slice(&location.to_le_bytes());
        bytes[at + 10] = 8;
    }
    bytes
}

#[test]
fn a_rebuilt_index_follows_sixteen_bit_records_through_movement_and_retirement() {
    let (frame, index) = (0x20000, 0x20100);
    for (encoding, raw, displacements) in [(0x1a, [80, 0xffc0], [80, -64]), (0x12, [0xfff0, 100], [65520, 100])] {
        let bytes = records(encoding, raw);
        let frames = parse(&bytes).unwrap();
        let pc = [28 + displacements[0] - 256, 44 + displacements[1] - 256];
        let mut expected = vec![1, 0x1b, 3, 0x3b];
        for word in [-260i32, 2, pc[1], 36 - 256, pc[0], 20 - 256] {
            expected.extend_from_slice(&word.to_le_bytes());
        }
        assert_eq!(bald_test_support_par::par(|par| header(par, &bytes, &frames, frame, index)).unwrap(), expected);
        let mut output = moved(&bytes, &frames, frame, frame + 16).unwrap();
        empty(&mut output, &frames.fdes[1]).unwrap();
        expected.truncate(4);
        for word in [-244i32, 1, pc[0], 20 + 16 - 256] {
            expected.extend_from_slice(&word.to_le_bytes());
        }
        assert_eq!(
            bald_test_support_par::par(|par| header(par, &output, &frames, frame + 16, index)).unwrap(),
            expected
        );
    }
}

#[test]
fn an_unreadable_live_record_cannot_disappear_or_publish_an_unresolved_pc() {
    let bytes = records(0x1a, [8, 16]);
    let frames = parse(&bytes).unwrap();
    assert!(bald_test_support_par::par(|par| header(par, &bytes[..47], &frames, 0x20000, 0x20100)).is_none());
    // The four-byte payload itself is readable. The data-relative and
    // indirect encodings require a base or a dereference beyond the FDE.
    for encoding in [0x3b, 0x9b] {
        let mut bytes = records(encoding, [0; 2])[..20].to_vec();
        bytes.extend_from_slice(&[16, 0, 0, 0, 24, 0, 0, 0, 32, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0]);
        let frames = parse(&bytes).unwrap();
        assert!(bald_test_support_par::par(|par| header(par, &bytes, &frames, 0x20000, 0x20100)).is_none());
    }
}

#[test]
fn rebuilt_parallel_table_matches_function_buckets_with_shared_pcs() {
    const FRAME: u64 = 0x41_0000;
    const HEADER: u64 = FRAME + 0x8_0000;
    let mut bytes = records(0x1b, [0; 2])[..20].to_vec();
    let mut buckets = vec![Vec::new(); 257];
    for i in 0..8192 {
        let at = bytes.len();
        let bucket = i * 113 % buckets.len();
        let delta = (16 * bucket) as i32 - (at + 8) as i32;
        let live = i % 5 != 0;
        bytes.extend_from_slice(&16u32.to_le_bytes());
        bytes.extend_from_slice(&((at + 4) as u32).to_le_bytes());
        bytes.extend_from_slice(&delta.to_le_bytes());
        bytes.extend_from_slice(&(if live { 16u32 } else { 0 }).to_le_bytes());
        bytes.extend_from_slice(&[0; 4]);
        if live {
            buckets[bucket].push(FRAME + at as u64);
        }
    }
    let frames = parse(&bytes).unwrap();
    let pool = rayon::ThreadPoolBuilder::new().num_threads(4).build().unwrap();
    let output = bald_test_support_par::install(&pool, |par| header(par, &bytes, &frames, FRAME, HEADER)).unwrap();
    let word = |at| i32::from_le_bytes(output[at..at + 4].try_into().unwrap()) as i64;
    assert_eq!(output[..4], [1, 0x1b, 3, 0x3b]);
    assert_eq!((HEADER + 4).wrapping_add_signed(word(4)), FRAME);
    let mut n = 0;
    for (bucket, fdes) in buckets.iter().enumerate() {
        for &fde in fdes {
            assert_eq!(HEADER.wrapping_add_signed(word(12 + 8 * n)), FRAME + 16 * bucket as u64);
            assert_eq!(HEADER.wrapping_add_signed(word(16 + 8 * n)), fde);
            n += 1;
        }
    }
    assert_eq!(word(8) as usize, n);
    assert_eq!(output.len(), 12 + 8 * n);
}
