use super::{FRAMING, Section, code_room, code_span};
fn read(field: &[u8]) -> usize {
    let mut v = 0;
    for i in 0..5 {
        assert_eq!(field[i] >= 128, i < 4);
        v |= usize::from(field[i] & 127) << (i * 7);
    }
    v
}
fn check<const DATA: bool>() {
    let mut bytes: [u8; 6] = kani::any();
    if DATA && bytes[0] >= 128 {
        bytes[1] &= 127;
    }
    let start = if DATA { if bytes[0] >= 128 { 2 } else { 1 } } else { 0 };
    let size = usize::from(kani::any::<u8>() % 5);
    let s = Section { id: if DATA { 11 } else { 10 }, start: 0, payload: 0, end: start + size };
    let mut out = Vec::with_capacity(15);
    super::push_padded::<DATA>(&mut out, &bytes, s).unwrap();
    assert_eq!(out[0], s.id);
    assert_eq!(read(&out[1..]) + 6, out.len());
    if DATA {
        let count = usize::from(bytes[0] & 127) + if start == 2 { usize::from(bytes[1]) * 128 } else { 0 };
        assert_eq!(read(&out[6..]), count);
    }
    kani::cover!(size == 4 && (!DATA || start == 2), "maximum payload and framing");
    assert_eq!(&out[if DATA { 11 } else { 6 }..], &bytes[start..start + size]);
}
#[kani::proof]
#[kani::unwind(6)]
fn padded_data() {
    check::<true>();
}
#[kani::proof]
#[kani::unwind(6)]
fn padded_code() {
    check::<false>();
}

#[kani::proof]
#[kani::unwind(6)]
fn step_is_minimal_and_monotone() {
    let [a, b] = kani::any::<[u32; 2]>().map(|x| x as usize);
    kani::assume(a <= b);
    let wanted = |x: usize| x * 5 / 4 + 65536;
    let goal = wanted(a);
    let power = 1usize << goal.ilog2();
    let step = power / 4;
    let expected = goal.div_ceil(step) * step;
    assert_eq!(a + FRAMING + code_room(a), expected);
    let next = code_span(b);
    assert!(next >= expected);
    assert_eq!(next == expected, wanted(b) <= expected);
    kani::cover!(goal.is_power_of_two() && a != 0, "exact power");
}

// Read at most ten digits. Locate the terminator first and reconstruct
// the number from the most significant digit down in a wider type.
fn length(bytes: &[u8]) -> (usize, Option<u128>) {
    let mut used = 0;
    while used < bytes.len() && used < 10 {
        used += 1;
        if bytes[used - 1] < 128 {
            let mut value = 0u128;
            for i in (0..used).rev() {
                value = value * 128 + u128::from(bytes[i] % 128);
            }
            return (used, Some(value));
        }
    }
    (used, None)
}

// The ten-byte window includes every possible ULEB64 field, including
// noncanonical padding, overflow and unterminated encodings.
#[kani::proof]
#[kani::unwind(11)]
fn name_length_preserves_all_significant_bits_and_cursor() {
    let input: [u8; 10] = kani::any();
    let available = kani::any_where(|n: &usize| *n <= input.len());
    let bytes = &input[..available];
    let (used, value) = length(bytes);
    let expected = value.and_then(|n| u64::try_from(n).ok());
    let mut at = 0;
    let actual = super::uleb(bytes, &mut at);
    assert_eq!(actual, expected);
    assert_eq!(at, used);
    kani::cover!(value == Some(1u128 << 64), "overflow by one");
    kani::cover!(actual == Some(u64::MAX), "maximum length");
    kani::cover!(used == 10 && actual == Some(0), "ten-byte padding");
    kani::cover!(used == 10 && value.is_none(), "tenth byte still continues");
    kani::cover!(used == 9 && value.is_none(), "truncated before the last digit");
}

#[kani::proof]
#[kani::unwind(11)]
fn custom_name_cannot_borrow_length_or_data_from_the_next_section() {
    let image: [u8; 14] = kani::any();
    let (payload, end): (usize, usize) = kani::any();
    let section = Section { id: 0, start: 0, payload, end };
    let result = super::custom_name(&image, section);
    if end > image.len() || payload > end {
        assert!(result.is_none());
        return;
    }

    let (used, value) = length(&image[payload..end]);
    let start = payload + used;
    let fits = value.is_some_and(|size| size <= (end - start) as u128);
    assert_eq!(result.is_some(), fits);
    if let Some((name, after)) = result {
        let size = value.unwrap();
        assert_eq!(name.len() as u128, size);
        assert_eq!(after as u128, start as u128 + size);
        assert!(std::ptr::eq(name, &image[start..after]));
        kani::cover!(
            used == 10 && payload > 0 && !name.is_empty() && after == end && end < image.len(),
            "padded name fits exactly"
        );
        kani::cover!(name.is_empty() && after < end, "empty name followed by data");
    }
    kani::cover!(start == end && end < image.len() && value == Some(1), "name would enter next section");
    kani::cover!(
        payload < end && end < image.len() && value.is_none() && image[end] == 0 && image[payload] == 128 && used == 1,
        "next section would terminate length"
    );
    kani::cover!(value == Some(1u128 << 64), "tenth digit would wrap the name length to zero");
}

// The range calculation uses no element values. A zero-sized element
// lets the production code take the same subslice for any image size.
#[kani::proof]
#[kani::unwind(3)]
fn every_declared_length_fits_exactly_the_remaining_payload() {
    let (base, capacity, used, size): (usize, usize, usize, u64) = kani::any();
    kani::assume(base <= isize::MAX as usize && capacity <= isize::MAX as usize - base);
    kani::assume(used >= 1 && used <= 10 && used <= capacity);
    let payload = &[(); isize::MAX as usize][..capacity];
    let result = super::take_name(payload, base, used, size);
    let fits = u128::from(size) <= (capacity - used) as u128;
    assert_eq!(result.is_some(), fits);
    if let Some((name, next)) = result {
        assert_eq!(name.len() as u128, u128::from(size));
        assert_eq!(next as u128, base as u128 + used as u128 + u128::from(size));
        kani::cover!(
            used == 10 && base != 0 && size > u64::from(u32::MAX) && next == isize::MAX as usize,
            "last byte of a large image"
        );
    }
    kani::cover!(!fits && used == 10 && size == u64::MAX, "offset overflows");
    kani::cover!(!fits && used == 10 && size == (capacity - used) as u64 + 1, "one byte beyond payload");
}

// The option predicate has already selected a stack-first image with room.
// In this case the reserved end is aligned and determines the heap base.
#[kani::proof]
#[kani::unwind(6)]
fn added_segment_stays_below_the_published_data_end() {
    let (start, end, size): (u64, u64, u64) = kani::any();
    kani::assume(start <= end);
    let Some(mut extent) = super::DataExtent::for_image(start, end, kani::any()) else { return };
    let heap = extent.reserved();
    let published = super::published_data_end(end, heap, true);
    assert!(super::published_data_end(end, heap, false) == end);
    assert!(extent.occupied() == end);

    let power: u32 = kani::any();
    kani::assume(power <= 32);
    let align = 1u128 << power;
    let base = (u128::from(end) + align - 1) & !(align - 1);
    let next = base + u128::from(size);
    let placed = extent.reserve_aligned(power, size);
    assert!(placed.is_some() == (next <= u128::from(heap)));
    if let Some(address) = placed {
        assert!(u128::from(address) == base && u128::from(extent.occupied()) == next);
        assert!(extent.occupied() <= published);
        kani::cover!(size > 0 && address > end, "alignment gap and additional data");
        kani::cover!(size > 0 && next == u128::from(heap), "patch fills the reservation");
        kani::cover!(address > u64::from(u32::MAX) && size > 0, "memory64 growth");
    } else {
        assert!(extent.occupied() == end);
        kani::cover!(next == u128::from(heap) + 1, "one byte beyond the reservation");
    }
    assert!(published == heap && extent.reserved() == heap);
}
