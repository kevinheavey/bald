#[kani::proof]
fn growth_preserves_start_kind_and_overflow_index_or_declines() {
    let (start, added): (u16, u16) = kani::any();
    let shifted = super::shifted_start(start, added);
    match start {
        0xffff | 0..=0x7fff => assert_eq!(shifted, Some(start)),
        _ => {
            let target = u32::from(start & 0x7fff) + u32::from(added);
            assert_eq!(shifted.is_some(), target < 0x7fff);
            if let Some(new) = shifted {
                assert!((0x8000..0xffff).contains(&new));
                assert_eq!(u32::from(new & 0x7fff), target);
            }
            kani::cover!(target == 0x7fff, "the shifted index would encode an empty page");
        }
    }
}

// Keep loop counts and positions concrete through Vec operations. Check
// the actual little-endian bytes at every substituted read.
#[allow(dead_code, reason = "called through kani::stub")]
fn header(bytes: &[u8], at: usize) -> Option<u32> {
    let value = match at {
        4 | 48 => 32,
        8 => 104,
        12 => 108,
        32 => 2,
        36 => 16,
        40 => 48,
        _ => panic!("unexpected directory field"),
    };
    assert_eq!(u32::from_le_bytes(bytes[at..at + 4].try_into().unwrap()), value);
    Some(value)
}

#[allow(dead_code, reason = "called through kani::stub")]
fn page(bytes: &[u8], at: usize) -> Option<u16> {
    let value = match at {
        68 => 1,
        70 => 0x8001,
        _ => panic!("unexpected page field"),
    };
    assert_eq!(u16::from_le_bytes(bytes[at..at + 2].try_into().unwrap()), value);
    Some(value)
}

// Two segment records followed by import and symbol data. Growing the
// first page array from one entry to four inserts six bytes and adds two
// padding bytes, moving the next directory and the payload by eight bytes.
#[kani::proof]
#[kani::unwind(34)]
#[kani::stub(bald_binary_read::read_u32_le, header)]
#[kani::stub(bald_binary_read::read_u16_le, page)]
fn growth_moves_the_directory_and_payload_without_changing_chains() {
    let mut image = [0u8; 112];
    image[4] = 32; // starts
    image[8] = 104; // imports
    image[12] = 108; // symbols
    image[32] = 2;
    image[36] = 16;
    image[40] = 48;
    image[48] = 32;
    image[80] = 24;
    for at in [48, 80] {
        image[at + 4..at + 6].copy_from_slice(&4096u16.to_le_bytes());
        image[at + 6] = 12;
        image[at + 8..at + 16].copy_from_slice(&kani::any::<u64>().to_le_bytes());
        image[at + 20] = 1;
    }
    image[70..72].copy_from_slice(&0x8001u16.to_le_bytes());
    image[72..74].copy_from_slice(&(kani::any::<u16>() & 0x7fff).to_le_bytes());
    image[74..78].copy_from_slice(&(kani::any::<u32>() & 0x7fff7fff).to_le_bytes());
    image[78..80].copy_from_slice(&(kani::any::<u16>() | 0x8000).to_le_bytes());
    image[102..104].copy_from_slice(&(kani::any::<u16>() & 0x7fff).to_le_bytes());
    image[104..].copy_from_slice(&kani::any::<[u8; 8]>());
    let mut blob = image.to_vec();
    super::grow(&mut blob, 0, 4, 0, 4096, true).unwrap();
    assert_eq!(blob.len(), 120);

    // Check every byte, including unchanged header fields and padding.
    let i = kani::any_where(|&i: &usize| i < 120);
    let expected = match i {
        8 => 112,
        12 => 116,
        40 => 56,
        48 => 38,
        68 => 4,
        70 => 4, // tagged index 0x8004
        72..=77 => 0xff,
        78..=85 => image[i - 6],
        86..=87 => 0,
        88.. => image[i - 8],
        _ => image[i],
    };
    assert_eq!(blob[i], expected);
    kani::cover!(i >= 112 && blob[i] != 0, "a nonzero payload byte moves with its directory");
}
