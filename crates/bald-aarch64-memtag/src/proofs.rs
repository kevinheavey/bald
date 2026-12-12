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
