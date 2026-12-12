#[kani::proof]
#[kani::unwind(4)]
fn descriptor_fields_round_trip() {
    // Small deltas fit a single ULEB byte, leaving the cursor full width.
    let previous: u64 = kani::any();
    kani::assume(previous % 16 == 0);
    let gap = u64::from(kani::any::<u8>());
    let size = u64::from(kani::any::<u8>());
    let address = previous.wrapping_add(gap);
    let mut last = previous;
    let mut bytes = Vec::with_capacity(2);
    let ok = super::encode_descriptor(address, size, &mut last, &mut bytes).is_ok();
    let valid = address > 16
        && address % 16 == 0
        && size > 0
        && size % 16 == 0
        && address >= previous
        && u128::from(address) + u128::from(size) <= u128::from(u64::MAX);
    assert_eq!(ok, valid);
    if ok {
        let header = bytes[0];
        assert!(header < 128);
        let start = previous + u64::from(header >> 3) * 16;
        let inline = header & 7;
        let count = if inline != 0 {
            assert_eq!(bytes.len(), 1);
            u64::from(inline)
        } else {
            assert_eq!(bytes.len(), 2);
            u64::from(bytes[1]) + 1
        };
        assert_eq!((start, count * 16, last), (address, size, address + size));
        kani::cover!(size == 128 && gap == 0, "first extended length");
        kani::cover!(size == 112, "largest inline length");
    } else {
        assert_eq!(last, previous);
    }
}
#[allow(dead_code, reason = "called through kani::stub")]
fn sort_three<T: Ord>(values: &mut [T]) {
    assert_eq!(values.len(), 3);
    for (i, j) in [(0, 1), (1, 2), (0, 1)] {
        if values[i] > values[j] {
            values.swap(i, j);
        }
    }
}
// Every ordinary entry here uses exactly one byte. The descriptor
// proof checks the encoder separately, including the extended format.
#[allow(dead_code, reason = "called through kani::stub")]
fn small_descriptor(address: u64, size: u64, last: &mut u64, bytes: &mut Vec<u8>) -> Result<(), &'static str> {
    if address < *last {
        return Err("overlap");
    }
    assert!(address % 16 == 0 && address > 16 && size % 16 == 0 && size > 0 && size < 128);
    let code = (address - *last) / 2 + size / 16;
    assert!(code < 128);
    bytes.push(code as u8);
    *last = address + size;
    Ok(())
}
#[kani::proof]
#[kani::unwind(4)]
#[kani::stub(super::encode_descriptor, small_descriptor)]
#[kani::stub(<[(u64,u64)]>::sort_unstable,sort_three)]
fn restart_discards_partial_fast_path() {
    let n = 1 + u64::from(kani::any::<u8>() % 7);
    let a = (48, 16 * n);
    let b = (48 + 16 * n, 16 * n);
    let third = match kani::any::<u8>() {
        0 => a,
        1 => b,
        2 => (32, 16),
        3 => (b.0 + b.1, 16 * n),
        _ => (a.0, if n == 1 { 32 } else { 16 }),
    };
    let result = super::encode_descriptors([a, b, third].into_iter(), 3);
    if third.0 == a.0 && third.1 != a.1 {
        assert!(result.is_err());
        return;
    }
    let output = result.unwrap();
    let n = n as u8;
    let expected = if third.0 == 32 { [17, n, n] } else { [24 + n, n, n] };
    let len = if third == a || third == b { 2 } else { 3 };
    assert_eq!(output.len(), len);
    let i: usize = kani::any();
    kani::assume(i < len);
    assert_eq!(output[i], expected[i]);
    kani::cover!(third.0 == 32 && n == 7, "restart after adjacent fast path");
    kani::cover!(len == 2, "drop alias");
}

// Both the delta header and extended count fit in nine base-128 digits
// even at the address limit. Decode mathematically, checking minimal width.
fn wide_uleb(bytes: &[u8], cursor: &mut usize) -> u128 {
    let mut decoded = 0;
    for digit in 0..9 {
        let byte = bytes[*cursor];
        *cursor += 1;
        decoded += u128::from(byte & 127) << (7 * digit);
        if byte < 128 {
            assert!(digit == 0 || byte != 0);
            return decoded;
        }
    }
    panic!("unterminated descriptor field")
}

// The harness reserves the maximum encoded size up front. Check that
// every push uses that allocation, excluding allocator growth paths.
#[allow(dead_code, reason = "called through kani::stub")]
fn reserved_push<T, A: std::alloc::Allocator>(bytes: &mut Vec<T, A>, byte: T) {
    assert!(bytes.push_within_capacity(byte).is_ok());
}

#[kani::proof]
#[kani::unwind(10)]
#[kani::stub(std::vec::Vec::push, reserved_push)]
fn all_descriptor_widths_match_wide_endpoints() {
    let (previous, address, size): (u64, u64, u64) = kani::any();
    kani::assume(previous % 16 == 0);
    let end = u128::from(address) + u128::from(size);
    let valid =
        address >= 32 && address >= previous && size != 0 && (address | size) & 15 == 0 && end <= u128::from(u64::MAX);
    let mut last = previous;
    let mut bytes = Vec::with_capacity(18);
    let ok = super::encode_descriptor(address, size, &mut last, &mut bytes).is_ok();
    assert!(ok == valid);
    if !ok {
        assert!(last == previous);
        kani::cover!(address == previous && size == 16 && end == 1u128 << 64, "end overflow by one");
        kani::cover!(address == previous && size == 0, "empty allocation");
        return;
    }
    let mut cursor = 0;
    let header = wide_uleb(&bytes, &mut cursor);
    let start = u128::from(previous) + (header / 8) * 16;
    let granules = match header % 8 {
        0 => {
            assert!(size >= 128);
            wide_uleb(&bytes, &mut cursor) + 1
        }
        inline => inline,
    };
    assert!(start == u128::from(address));
    assert!(granules * 16 == u128::from(size));
    assert!(end == u128::from(last) && cursor == bytes.len());
    kani::cover!(cursor == 18, "both fields occupy nine bytes");
    kani::cover!(cursor == 2 && size == 16, "two-byte gap with inline count");
    kani::cover!(cursor == 3 && header == 0, "one-byte gap and two-byte count");
}

#[allow(dead_code, reason = "called through kani::stub")]
fn sort_four<T: Ord>(values: &mut [T]) {
    assert!(values.len() == 4);
    let mut order = |i, j| {
        if values[i] > values[j] {
            values.swap(i, j);
        }
    };
    order(0, 1);
    order(2, 3);
    order(0, 2);
    order(1, 3);
    order(1, 2);
}

#[kani::proof]
#[kani::unwind(5)]
#[kani::stub(std::vec::Vec::push, reserved_push)]
#[kani::stub(<[(u64,u64)]>::sort_unstable,sort_four)]
fn late_restart_with_extended_fields_matches_fresh_bytes() {
    // Both original descriptors have two-byte headers and two-byte
    // lengths. The alias forces a restart after eight bytes of output.
    let [ga, sa, gb, sb]: [u8; 4] = kani::any();
    // Sorting in an earlier range shortens the first header by one
    // byte. Even with that extra range the stream fits the reservation.
    let a = (256 + u64::from(ga % 3) * 16, (129 + u64::from(sa)) * 16);
    let b = (a.0 + a.1 + 256 + u64::from(gb) * 16, (129 + u64::from(sb)) * 16);
    let tail = match kani::any::<u8>() {
        0 => (32, 16),
        1 => b,
        2 => (a.0, a.1 + 16),
        _ => (b.0 + 16, 16),
    };
    let output = super::encode_descriptors([a, b, a, tail].into_iter(), 4);
    let valid = tail.0 == 32 || tail == b;
    assert!(output.is_ok() == valid);
    kani::cover!(tail.0 == b.0 + 16, "distinct partial overlap after alias");
    kani::cover!(tail.0 == a.0, "different size at same address");
    let Ok(bytes) = output else { return };
    let earlier = tail.0 == 32;
    assert!(bytes.len() == 8);
    let check = |at: usize, number: u64| {
        assert!(bytes[at] == 128 + (number % 128) as u8);
        assert!(bytes[at + 1] == (number / 128) as u8);
    };
    if earlier {
        assert!(bytes[0] == 17 && bytes[1] == ((a.0 - 48) / 2) as u8);
    } else {
        check(0, a.0 / 2);
    }
    check(2, a.1 / 16 - 1);
    check(4, (b.0 - (a.0 + a.1)) / 2);
    check(6, b.1 / 16 - 1);
    kani::cover!(earlier, "restart changes the first gap");
    kani::cover!(!earlier, "only the two unique ranges remain");
}
